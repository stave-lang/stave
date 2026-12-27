import A64Leaf.SymIrOps

set_option autoImplicit false

namespace A64Leaf

private theorem bmod_id (n : Nat) (y : Int) (hpos : 0 < n)
    (hlo : -(2 ^ (n - 1) : Int) ≤ y) (hhi : y < (2 ^ (n - 1) : Int)) :
    y.bmod (2 ^ n) = y := by
  unfold Int.bmod
  have hpow : (2 : Nat) ^ n = 2 * 2 ^ (n - 1) := by
    conv => lhs; rw [show n = (n - 1) + 1 by omega]
    exact Nat.pow_succ'
  have hp_i : ((2 ^ n : Nat) : Int) = 2 * (2 : Int) ^ (n - 1) := by exact_mod_cast hpow
  have hhalf_i : (((2 ^ n : Nat) : Int) + 1) / 2 = (2 : Int) ^ (n - 1) := by
    have hpos_p : (0 : Int) < (2 : Int) ^ (n - 1) := by exact_mod_cast Nat.two_pow_pos (n - 1)
    omega
  by_cases hy : y < 0
  · have hmod : y % ((2 ^ n : Nat) : Int) = y + ((2 ^ n : Nat) : Int) := by
      have h1 : (y + ((2 ^ n : Nat) : Int)) % ((2 ^ n : Nat) : Int) = y % ((2 ^ n : Nat) : Int) := by
        rw [Int.add_emod, Int.emod_self, Int.add_zero, Int.emod_emod]
      rw [← h1, Int.emod_eq_of_lt (by omega) (by omega)]
    dsimp only; rw [hmod, hhalf_i, ite_eq_right (by omega)]; omega
  · have hmod : y % ((2 ^ n : Nat) : Int) = y := Int.emod_eq_of_lt (by omega) (by omega)
    dsimp only; rw [hmod, hhalf_i, ite_eq_left (by omega)]

private theorem bmod_ne_self_of_out (n : Nat) (y : Int) (hpos : 0 < n)
    (hlo : -(2 ^ n : Int) ≤ y) (hhi : y < (2 ^ n : Int))
    (hout : ¬(-(2 ^ (n - 1) : Int) ≤ y ∧ y < (2 ^ (n - 1) : Int))) :
    y.bmod (2 ^ n) ≠ y := by
  have hpow : (2 : Nat) ^ n = 2 * 2 ^ (n - 1) := by
    conv => lhs; rw [show n = (n - 1) + 1 by omega]
    exact Nat.pow_succ'
  have hp_i : ((2 ^ n : Nat) : Int) = 2 * (2 : Int) ^ (n - 1) := by exact_mod_cast hpow
  have hhalf_i : (((2 ^ n : Nat) : Int) + 1) / 2 = (2 : Int) ^ (n - 1) := by
    have hpos_p : (0 : Int) < (2 : Int) ^ (n - 1) := by exact_mod_cast Nat.two_pow_pos (n - 1)
    omega
  unfold Int.bmod
  have hcast_n : ((2 ^ n : Nat) : Int) = (2 : Int) ^ n := by exact_mod_cast rfl
  by_cases hneg : y < -(2 ^ (n - 1) : Int)
  · have hmod : y % ((2 ^ n : Nat) : Int) = y + ((2 ^ n : Nat) : Int) := by
      have h1 : (y + ((2 ^ n : Nat) : Int)) % ((2 ^ n : Nat) : Int) = y % ((2 ^ n : Nat) : Int) := by
        rw [Int.add_emod, Int.emod_self, Int.add_zero, Int.emod_emod]
      rw [← h1, Int.emod_eq_of_lt (by omega) (by omega)]
    dsimp only; rw [hmod, hhalf_i, ite_eq_left (by omega)]; omega
  · have hge : (2 ^ (n - 1) : Int) ≤ y := by omega
    have hmod : y % ((2 ^ n : Nat) : Int) = y := Int.emod_eq_of_lt (by omega) (by omega)
    dsimp only; rw [hmod, hhalf_i, ite_eq_right (by omega)]; omega

private theorem sw32_ofInt (z : Int) : (BitVec.ofInt 64 z).setWidth 32 = BitVec.ofInt 32 z := by
  apply BitVec.eq_of_toNat_eq
  have := it_rep_mod_bv true 32 (by decide) z
  rw [BitVec.toNat_ofInt] at this
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  exact this

private theorem toInt32_of_fits (z : Int) (hf : (Ir.IT.mk true 32).fits z = true) :
    ((BitVec.ofInt 64 z).setWidth 32).toInt = z := by
  unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi at hf
  simp only [Bool.and_eq_true, decide_eq_true_eq, ite_true] at hf
  rw [sw32_ofInt, BitVec.toInt_ofInt]; exact bmod_id 32 z (by decide) (by omega) (by omega)

private theorem toInt64_of_fits (z : Int) (hf : (Ir.IT.mk true 64).fits z = true) :
    (BitVec.ofInt 64 z).toInt = z := by
  unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi at hf
  simp only [Bool.and_eq_true, decide_eq_true_eq, ite_true] at hf
  rw [BitVec.toInt_ofInt]; exact bmod_id 64 z (by decide) (by omega) (by omega)

private theorem toNat32_of_fits (z : Int) (hf : (Ir.IT.mk false 32).fits z = true) :
    ((BitVec.ofInt 64 z).setWidth 32).toNat = z.toNat := by
  unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi at hf
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, ite_false] at hf
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt, Int.emod_eq_of_lt hf.1 (by omega)]; omega

private theorem toNat64_of_fits (z : Int) (hf : (Ir.IT.mk false 64).fits z = true) :
    (BitVec.ofInt 64 z).toNat = z.toNat := by
  unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi at hf
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, ite_false] at hf
  rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt hf.1 (by omega)]

private theorem add_ov_signed_eq (n : Nat) (hn : n = 32 ∨ n = 64) (za zb : Int)
    (hfa : (Ir.IT.mk true n).fits za = true) (hfb : (Ir.IT.mk true n).fits zb = true) :
    ((za + zb).bmod (2 ^ n) != za + zb) = !(Ir.IT.mk true n).fits (za + zb) := by
  rcases hn with rfl | rfl
  · unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi at hfa hfb ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq, ite_true] at hfa hfb ⊢
    by_cases h : -(2 ^ 31 : Int) ≤ za + zb ∧ za + zb < 2 ^ 31
    · rw [bmod_id 32 (za + zb) (by decide) h.1 h.2]
      have h1 : decide (-(2 ^ 31 : Int) ≤ za + zb) = true := decide_eq_true h.1
      have h2 : decide (za + zb ≤ (2 : Int) ^ 31 - 1) = true := decide_eq_true (by omega)
      simp only [h1, h2, Bool.and_self, Bool.not_true, bne_self_eq_false]
    · have hne := bmod_ne_self_of_out 32 (za + zb) (by decide) (by omega) (by omega) h
      have hnf : (decide (-(2 ^ 31 : Int) ≤ za + zb) && decide (za + zb ≤ (2 : Int) ^ 31 - 1)) = false := by
        rw [Bool.and_eq_false_iff]; by_cases h1 : -(2 ^ 31 : Int) ≤ za + zb
        · exact Or.inr (decide_eq_false (by omega))
        · exact Or.inl (decide_eq_false h1)
      simp only [hnf, Bool.not_false, bne_iff_ne, ne_eq, decide_eq_true_eq]
      exact hne
  · unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi at hfa hfb ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq, ite_true] at hfa hfb ⊢
    by_cases h : -(2 ^ 63 : Int) ≤ za + zb ∧ za + zb < 2 ^ 63
    · rw [bmod_id 64 (za + zb) (by decide) h.1 h.2]
      have h1 : decide (-(2 ^ 63 : Int) ≤ za + zb) = true := decide_eq_true h.1
      have h2 : decide (za + zb ≤ (2 : Int) ^ 63 - 1) = true := decide_eq_true (by omega)
      simp only [h1, h2, Bool.and_self, Bool.not_true, bne_self_eq_false]
    · have hne := bmod_ne_self_of_out 64 (za + zb) (by decide) (by omega) (by omega) h
      have hnf : (decide (-(2 ^ 63 : Int) ≤ za + zb) && decide (za + zb ≤ (2 : Int) ^ 63 - 1)) = false := by
        rw [Bool.and_eq_false_iff]; by_cases h1 : -(2 ^ 63 : Int) ≤ za + zb
        · exact Or.inr (decide_eq_false (by omega))
        · exact Or.inl (decide_eq_false h1)
      simp only [hnf, Bool.not_false, bne_iff_ne, ne_eq, decide_eq_true_eq]
      exact hne

private theorem sub_ov_signed_eq (n : Nat) (hn : n = 32 ∨ n = 64) (za zb : Int)
    (hfa : (Ir.IT.mk true n).fits za = true) (hfb : (Ir.IT.mk true n).fits zb = true) :
    ((za - zb).bmod (2 ^ n) != za - zb) = !(Ir.IT.mk true n).fits (za - zb) := by
  rcases hn with rfl | rfl
  · unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi at hfa hfb ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq, ite_true] at hfa hfb ⊢
    by_cases h : -(2 ^ 31 : Int) ≤ za - zb ∧ za - zb < 2 ^ 31
    · rw [bmod_id 32 (za - zb) (by decide) h.1 h.2]
      have h1 : decide (-(2 ^ 31 : Int) ≤ za - zb) = true := decide_eq_true h.1
      have h2 : decide (za - zb ≤ (2 : Int) ^ 31 - 1) = true := decide_eq_true (by omega)
      simp only [h1, h2, Bool.and_self, Bool.not_true, bne_self_eq_false]
    · have hne := bmod_ne_self_of_out 32 (za - zb) (by decide) (by omega) (by omega) h
      have hnf : (decide (-(2 ^ 31 : Int) ≤ za - zb) && decide (za - zb ≤ (2 : Int) ^ 31 - 1)) = false := by
        rw [Bool.and_eq_false_iff]; by_cases h1 : -(2 ^ 31 : Int) ≤ za - zb
        · exact Or.inr (decide_eq_false (by omega))
        · exact Or.inl (decide_eq_false h1)
      simp only [hnf, Bool.not_false, bne_iff_ne, ne_eq, decide_eq_true_eq]
      exact hne
  · unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi at hfa hfb ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq, ite_true] at hfa hfb ⊢
    by_cases h : -(2 ^ 63 : Int) ≤ za - zb ∧ za - zb < 2 ^ 63
    · rw [bmod_id 64 (za - zb) (by decide) h.1 h.2]
      have h1 : decide (-(2 ^ 63 : Int) ≤ za - zb) = true := decide_eq_true h.1
      have h2 : decide (za - zb ≤ (2 : Int) ^ 63 - 1) = true := decide_eq_true (by omega)
      simp only [h1, h2, Bool.and_self, Bool.not_true, bne_self_eq_false]
    · have hne := bmod_ne_self_of_out 64 (za - zb) (by decide) (by omega) (by omega) h
      have hnf : (decide (-(2 ^ 63 : Int) ≤ za - zb) && decide (za - zb ≤ (2 : Int) ^ 63 - 1)) = false := by
        rw [Bool.and_eq_false_iff]; by_cases h1 : -(2 ^ 63 : Int) ≤ za - zb
        · exact Or.inr (decide_eq_false (by omega))
        · exact Or.inl (decide_eq_false h1)
      simp only [hnf, Bool.not_false, bne_iff_ne, ne_eq, decide_eq_true_eq]
      exact hne

private theorem ofInt_sub_eq {n : Nat} (a b : Int) :
    BitVec.ofInt n a - BitVec.ofInt n b = BitVec.ofInt n (a - b) := by
  rw [BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add, Int.sub_eq_add_neg]

private theorem add_carry_unsigned_eq (n : Nat) (hn : n = 32 ∨ n = 64) (za zb : Int)
    (hfa : (Ir.IT.mk false n).fits za = true) (hfb : (Ir.IT.mk false n).fits zb = true) :
    (((za.toNat + zb.toNat) % 2 ^ n) != za.toNat + zb.toNat) = !(Ir.IT.mk false n).fits (za + zb) := by
  unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi at hfa hfb ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, ite_false] at hfa hfb ⊢
  rcases hn with rfl | rfl
  · by_cases h : za + zb < (2 : Int) ^ 32
    · have hmod : (za.toNat + zb.toNat) % 2 ^ 32 = za.toNat + zb.toNat := Nat.mod_eq_of_lt (by omega)
      have h1 : decide (0 ≤ za + zb) = true := decide_eq_true (by omega)
      have h2 : decide (za + zb ≤ (2 : Int) ^ 32 - 1) = true := decide_eq_true (by omega)
      simp only [hmod, bne_self_eq_false, h1, h2, Bool.and_self, Bool.not_true]
    · have hne : (za.toNat + zb.toNat) % 2 ^ 32 ≠ za.toNat + zb.toNat := by omega
      have h2 : decide (za + zb ≤ (2 : Int) ^ 32 - 1) = false := decide_eq_false (by omega)
      simp only [bne_iff_ne, ne_eq, decide_eq_true_eq, h2, Bool.and_false, Bool.not_false]
      exact hne
  · by_cases h : za + zb < (2 : Int) ^ 64
    · have hmod : (za.toNat + zb.toNat) % 2 ^ 64 = za.toNat + zb.toNat := Nat.mod_eq_of_lt (by omega)
      have h1 : decide (0 ≤ za + zb) = true := decide_eq_true (by omega)
      have h2 : decide (za + zb ≤ (2 : Int) ^ 64 - 1) = true := decide_eq_true (by omega)
      simp only [hmod, bne_self_eq_false, h1, h2, Bool.and_self, Bool.not_true]
    · have hne : (za.toNat + zb.toNat) % 2 ^ 64 ≠ za.toNat + zb.toNat := by omega
      have h2 : decide (za + zb ≤ (2 : Int) ^ 64 - 1) = false := decide_eq_false (by omega)
      simp only [bne_iff_ne, ne_eq, decide_eq_true_eq, h2, Bool.and_false, Bool.not_false]
      exact hne

private theorem sub_borrow_unsigned_eq (n : Nat) (hn : n = 32 ∨ n = 64) (za zb : Int)
    (hfa : (Ir.IT.mk false n).fits za = true) (hfb : (Ir.IT.mk false n).fits zb = true) :
    (!decide (zb.toNat ≤ za.toNat)) = !(Ir.IT.mk false n).fits (za - zb) := by
  unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi at hfa hfb ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, ite_false] at hfa hfb ⊢
  rcases hn with rfl | rfl
  · congr 1; by_cases h : zb ≤ za
    · have h1 : decide (zb.toNat ≤ za.toNat) = true := decide_eq_true (by omega)
      have h2 : decide (0 ≤ za - zb) = true := decide_eq_true (by omega)
      have h3 : decide (za - zb ≤ (2 : Int) ^ 32 - 1) = true := decide_eq_true (by omega)
      simp only [h1, h2, h3, Bool.and_self]
    · have h1 : decide (zb.toNat ≤ za.toNat) = false := decide_eq_false (by omega)
      have h2 : decide (0 ≤ za - zb) = false := decide_eq_false (by omega)
      simp only [h1, h2, Bool.false_and]
  · congr 1; by_cases h : zb ≤ za
    · have h1 : decide (zb.toNat ≤ za.toNat) = true := decide_eq_true (by omega)
      have h2 : decide (0 ≤ za - zb) = true := decide_eq_true (by omega)
      have h3 : decide (za - zb ≤ (2 : Int) ^ 64 - 1) = true := decide_eq_true (by omega)
      simp only [h1, h2, h3, Bool.and_self]
    · have h1 : decide (zb.toNat ≤ za.toNat) = false := decide_eq_false (by omega)
      have h2 : decide (0 ≤ za - zb) = false := decide_eq_false (by omega)
      simp only [h1, h2, Bool.false_and]

theorem arith_add_ov_iff {T : Ir.Types} {ρ : SymEnv} {ty : Ir.Ty}
    {s : Bool} {bw : Ir.IntW} {a b : Ir.Val} {ea eb : SymExpr}
    (hk : T.key ty = .int s bw) (h3264 : bw = .w32 ∨ bw = .w64 ∨ bw = .size)
    (ha : ValRep T ty a (evalSymExpr ρ ea)) (hb : ValRep T ty b (evalSymExpr ρ eb)) :
    let wd := match bw with | .w32 => A64.Width.w | _ => A64.Width.x
    let ov := if s then SymCond.addOv wd ea eb else SymCond.addCarry wd ea eb
    evalSymCond ρ ov = !(Ir.IT.mk s bw.bits).fits (a.toInt + b.toInt) ∧
    ((Ir.IT.mk s bw.bits).fits (a.toInt + b.toInt) = true →
      ValRep T ty ((Ir.Key.int s bw).val (a.toInt + b.toInt))
        (evalSymExpr ρ (canonizeIrInt (some (T.key ty)) (.bin .add wd ea eb)))) := by
  intro wd ov
  obtain ⟨za, rfl, hfa, hea⟩ := valRep_int_unfold hk ha
  obtain ⟨zb, rfl, hfb, heb⟩ := valRep_int_unfold hk hb
  constructor
  · rcases h3264 with rfl | rfl | rfl <;> cases s
    · simp only [wd, ov, Bool.false_eq_true, ite_false, evalSymCond, evalAddCarry,
        hea, heb, Ir.Val.toInt, Ir.IntW.bits, BitVec.toNat_ofNat]
      rw [toNat32_of_fits za hfa, toNat32_of_fits zb hfb]
      exact add_carry_unsigned_eq 32 (Or.inl rfl) za zb hfa hfb
    · simp only [wd, ov, ite_true, evalSymCond, evalAddOv,
        hea, heb, Ir.Val.toInt, Ir.IntW.bits]
      rw [toInt32_of_fits za hfa, toInt32_of_fits zb hfb, sw32_ofInt za, sw32_ofInt zb,
        ← BitVec.ofInt_add, BitVec.toInt_ofInt]
      exact add_ov_signed_eq 32 (Or.inl rfl) za zb hfa hfb
    · simp only [wd, ov, Bool.false_eq_true, ite_false, evalSymCond, evalAddCarry,
        hea, heb, Ir.Val.toInt, Ir.IntW.bits, BitVec.toNat_ofNat]
      rw [toNat64_of_fits za hfa, toNat64_of_fits zb hfb]
      exact add_carry_unsigned_eq 64 (Or.inr rfl) za zb hfa hfb
    · simp only [wd, ov, ite_true, evalSymCond, evalAddOv,
        hea, heb, Ir.Val.toInt, Ir.IntW.bits]
      rw [toInt64_of_fits za hfa, toInt64_of_fits zb hfb, ← BitVec.ofInt_add, BitVec.toInt_ofInt]
      exact add_ov_signed_eq 64 (Or.inr rfl) za zb hfa hfb
    · simp only [wd, ov, Bool.false_eq_true, ite_false, evalSymCond, evalAddCarry,
        hea, heb, Ir.Val.toInt, Ir.IntW.bits, BitVec.toNat_ofNat]
      rw [toNat64_of_fits za hfa, toNat64_of_fits zb hfb]
      exact add_carry_unsigned_eq 64 (Or.inr rfl) za zb hfa hfb
    · simp only [wd, ov, ite_true, evalSymCond, evalAddOv,
        hea, heb, Ir.Val.toInt, Ir.IntW.bits]
      rw [toInt64_of_fits za hfa, toInt64_of_fits zb hfb, ← BitVec.ofInt_add, BitVec.toInt_ofInt]
      exact add_ov_signed_eq 64 (Or.inr rfl) za zb hfa hfb
  · intro hfit
    have hwrap := total_arith_bit_sound hk h3264 ha hb .addWrap .add (Or.inl ⟨rfl, rfl⟩)
    simp only [Ir.Total.run, hk, Ir.Total.int, Ir.Key.it, Ir.Val.toInt] at hwrap hfit ⊢
    rw [it_wrap_eq_of_fits (by cases bw <;> simp [Ir.IT.bits, Ir.IntW.bits]) hfit] at hwrap
    exact hwrap

theorem arith_sub_ov_iff {T : Ir.Types} {ρ : SymEnv} {ty : Ir.Ty}
    {s : Bool} {bw : Ir.IntW} {a b : Ir.Val} {ea eb : SymExpr}
    (hk : T.key ty = .int s bw) (h3264 : bw = .w32 ∨ bw = .w64 ∨ bw = .size)
    (ha : ValRep T ty a (evalSymExpr ρ ea)) (hb : ValRep T ty b (evalSymExpr ρ eb)) :
    let wd := match bw with | .w32 => A64.Width.w | _ => A64.Width.x
    let ov := if s then SymCond.subOv wd ea eb else SymCond.not (.subNoBorrow wd ea eb)
    evalSymCond ρ ov = !(Ir.IT.mk s bw.bits).fits (a.toInt - b.toInt) ∧
    ((Ir.IT.mk s bw.bits).fits (a.toInt - b.toInt) = true →
      ValRep T ty ((Ir.Key.int s bw).val (a.toInt - b.toInt))
        (evalSymExpr ρ (canonizeIrInt (some (T.key ty)) (.bin .sub wd ea eb)))) := by
  intro wd ov
  obtain ⟨za, rfl, hfa, hea⟩ := valRep_int_unfold hk ha
  obtain ⟨zb, rfl, hfb, heb⟩ := valRep_int_unfold hk hb
  constructor
  · rcases h3264 with rfl | rfl | rfl <;> cases s
    · simp only [wd, ov, Bool.false_eq_true, ite_false, evalSymCond, evalSubNoBorrow,
        hea, heb, Ir.Val.toInt, Ir.IntW.bits]
      rw [toNat32_of_fits za hfa, toNat32_of_fits zb hfb]
      exact sub_borrow_unsigned_eq 32 (Or.inl rfl) za zb hfa hfb
    · simp only [wd, ov, ite_true, evalSymCond, evalSubOv,
        hea, heb, Ir.Val.toInt, Ir.IntW.bits]
      rw [toInt32_of_fits za hfa, toInt32_of_fits zb hfb, sw32_ofInt za, sw32_ofInt zb,
        ofInt_sub_eq, BitVec.toInt_ofInt]
      exact sub_ov_signed_eq 32 (Or.inl rfl) za zb hfa hfb
    · simp only [wd, ov, Bool.false_eq_true, ite_false, evalSymCond, evalSubNoBorrow,
        hea, heb, Ir.Val.toInt, Ir.IntW.bits]
      rw [toNat64_of_fits za hfa, toNat64_of_fits zb hfb]
      exact sub_borrow_unsigned_eq 64 (Or.inr rfl) za zb hfa hfb
    · simp only [wd, ov, ite_true, evalSymCond, evalSubOv,
        hea, heb, Ir.Val.toInt, Ir.IntW.bits]
      rw [toInt64_of_fits za hfa, toInt64_of_fits zb hfb, ofInt_sub_eq, BitVec.toInt_ofInt]
      exact sub_ov_signed_eq 64 (Or.inr rfl) za zb hfa hfb
    · simp only [wd, ov, Bool.false_eq_true, ite_false, evalSymCond, evalSubNoBorrow,
        hea, heb, Ir.Val.toInt, Ir.IntW.bits]
      rw [toNat64_of_fits za hfa, toNat64_of_fits zb hfb]
      exact sub_borrow_unsigned_eq 64 (Or.inr rfl) za zb hfa hfb
    · simp only [wd, ov, ite_true, evalSymCond, evalSubOv,
        hea, heb, Ir.Val.toInt, Ir.IntW.bits]
      rw [toInt64_of_fits za hfa, toInt64_of_fits zb hfb, ofInt_sub_eq, BitVec.toInt_ofInt]
      exact sub_ov_signed_eq 64 (Or.inr rfl) za zb hfa hfb
  · intro hfit
    have hwrap := total_arith_bit_sound hk h3264 ha hb .subWrap .sub (Or.inr (Or.inl ⟨rfl, rfl⟩))
    simp only [Ir.Total.run, hk, Ir.Total.int, Ir.Key.it, Ir.Val.toInt] at hwrap hfit ⊢
    rw [it_wrap_eq_of_fits (by cases bw <;> simp [Ir.IT.bits, Ir.IntW.bits]) hfit] at hwrap
    exact hwrap

private theorem int_tdiv_fits_signed (n : Nat) (hpos : 0 < n) (a b : Int)
    (ha : (Ir.IT.mk true n).fits a = true) (hb : (Ir.IT.mk true n).fits b = true)
    (hb0 : b ≠ 0) :
    (Ir.IT.mk true n).fits (a.tdiv b) = true ↔ ¬(a = -(2 ^ (n - 1) : Int) ∧ b = -1) := by
  have hge1 : (1 : Int) ≤ 2 ^ (n - 1) := by exact_mod_cast Nat.two_pow_pos (n - 1)
  unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi at ha hb ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq, ite_true] at ha hb ⊢
  constructor
  · intro hq hbad
    rcases hbad with ⟨rfl, rfl⟩
    have : (-(2 ^ (n - 1) : Int)).tdiv (-1) = (2 ^ (n - 1) : Int) := by
      rw [Int.tdiv_neg, Int.tdiv_one, Int.neg_neg]
    rw [this] at hq; omega
  · intro hnot
    by_cases hb1 : b = -1
    · subst hb1
      have : a.tdiv (-1) = -a := by rw [Int.tdiv_neg, Int.tdiv_one]
      rw [this]; have : a ≠ -(2 ^ (n - 1) : Int) := fun h => hnot ⟨h, rfl⟩; omega
    · by_cases hbpos : 1 ≤ b
      · have hna : (a.tdiv b).natAbs ≤ a.natAbs := by rw [Int.natAbs_tdiv]; exact Nat.div_le_self _ _
        have hlo : -(2 ^ (n - 1) : Int) ≤ a.tdiv b := by omega
        have hhi : a.tdiv b ≤ (2 ^ (n - 1) : Int) - 1 := by
          by_cases ha_neg : a < 0
          · have hnp : a.tdiv b ≤ 0 := by
              have h1 : a = -((-a).natAbs : Int) := by omega
              rw [h1, Int.neg_tdiv]
              have hnn : 0 ≤ ((-a).natAbs : Int).tdiv b := Int.tdiv_nonneg (by omega) (by omega)
              omega
            omega
          · have hnn : 0 ≤ a.tdiv b := Int.tdiv_nonneg (by omega) (by omega); omega
        exact ⟨hlo, hhi⟩
      · have hbn : b ≤ -2 := by omega
        have hna : (a.tdiv b).natAbs ≤ a.natAbs / 2 := by
          rw [Int.natAbs_tdiv]; exact Nat.div_le_div_left (by omega) (by decide)
        have hpos_p : 0 < 2 ^ (n - 1) := Nat.two_pow_pos (n - 1)
        have hcast_p : ((2 ^ (n - 1) : Nat) : Int) = (2 : Int) ^ (n - 1) := by exact_mod_cast rfl
        have hbound : a.natAbs ≤ 2 ^ (n - 1) := by
          have h1 : (a.natAbs : Int) ≤ (2 ^ (n - 1) : Nat) := by omega
          exact_mod_cast h1
        have hq : (a.tdiv b).natAbs ≤ 2 ^ (n - 1) - 1 := by omega
        have hq_i : ((a.tdiv b).natAbs : Int) ≤ (2 ^ (n - 1) : Nat) - 1 := by omega
        omega

theorem arith_div_sound {T : Ir.Types} {ρ : SymEnv} {ty : Ir.Ty}
    {s : Bool} {bw : Ir.IntW} {a b : Ir.Val} {ea eb : SymExpr}
    (hk : T.key ty = .int s bw) (h3264 : bw = .w32 ∨ bw = .w64 ∨ bw = .size)
    (ha : ValRep T ty a (evalSymExpr ρ ea)) (hb : ValRep T ty b (evalSymExpr ρ eb)) :
    let wd := match bw with | .w32 => A64.Width.w | _ => A64.Width.x
    let minBv : BitVec 64 := match wd with | .w => 0x8000_0000#64 | .x => 0x8000_0000_0000_0000#64
    let negOneBv : BitVec 64 := match wd with | .w => 0xffff_ffff#64 | .x => 0xffff_ffff_ffff_ffff#64
    let divZero := SymCond.cmp .eq wd eb (.const 0#64)
    let ov := SymCond.and (SymCond.cmp .eq wd ea (.const minBv)) (SymCond.cmp .eq wd eb (.const negOneBv))
    evalSymCond ρ divZero = decide (b.toInt = 0) ∧
    (s = true → b.toInt ≠ 0 → evalSymCond ρ ov = !(Ir.IT.mk true bw.bits).fits (a.toInt.tdiv b.toInt)) ∧
    (b.toInt ≠ 0 → (Ir.IT.mk s bw.bits).fits (a.toInt.tdiv b.toInt) = true →
      ValRep T ty ((Ir.Key.int s bw).val (a.toInt.tdiv b.toInt))
        (evalSymExpr ρ (canonizeIrInt (some (T.key ty)) (.bin (if s then .sdiv else .udiv) wd ea eb)))) := by
  intro wd minBv negOneBv divZero ov
  obtain ⟨za, rfl, hfa, hea⟩ := valRep_int_unfold hk ha
  obtain ⟨zb, rfl, hfb, heb⟩ := valRep_int_unfold hk hb
  have hzero_bv : ∀ (n : Nat) (x : Int), (n = 32 ∨ n = 64) → (Ir.IT.mk s n).fits x = true →
      ((BitVec.ofInt 64 x).setWidth n == 0#n) = decide (x = 0) := by
    intro n x hn hf
    rcases hn with rfl | rfl <;> cases s
    · by_cases hx : x = 0
      · subst hx; simp
      · simp only [hx, decide_false, beq_eq_false_iff_ne]
        intro heq; have htn := congrArg BitVec.toNat heq
        rw [toNat32_of_fits x hf, BitVec.toNat_zero] at htn
        unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi at hf
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, ite_false] at hf; omega
    · by_cases hx : x = 0
      · subst hx; simp
      · simp only [hx, decide_false, beq_eq_false_iff_ne]
        intro heq; have hti := congrArg BitVec.toInt heq
        rw [toInt32_of_fits x hf] at hti
        have hz : (0#32 : BitVec 32).toInt = 0 := by decide
        omega
    · by_cases hx : x = 0
      · subst hx; simp
      · simp only [hx, decide_false, beq_eq_false_iff_ne]
        intro heq; have htn := congrArg BitVec.toNat heq
        rw [BitVec.setWidth_eq, toNat64_of_fits x hf, BitVec.toNat_zero] at htn
        unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi at hf
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, ite_false] at hf; omega
    · by_cases hx : x = 0
      · subst hx; simp
      · simp only [hx, decide_false, beq_eq_false_iff_ne]
        intro heq; have hti := congrArg BitVec.toInt heq
        rw [BitVec.setWidth_eq, toInt64_of_fits x hf] at hti
        have hz : (0#64 : BitVec 64).toInt = 0 := by decide
        omega
  refine ⟨?_, ?_, ?_⟩
  · rcases h3264 with rfl | rfl | rfl
    · simp only [wd, divZero, evalSymCond, evalSymCmp, evalSymExpr, heb, Ir.Val.toInt, Ir.IntW.bits]
      rw [show (0#64 : BitVec 64).setWidth 32 = 0#32 from by decide]
      exact hzero_bv 32 zb (Or.inl rfl) hfb
    · simp only [wd, divZero, evalSymCond, evalSymCmp, evalSymExpr, heb, Ir.Val.toInt, Ir.IntW.bits]
      rw [← BitVec.setWidth_eq (BitVec.ofInt 64 zb), ← BitVec.setWidth_eq (0#64 : BitVec 64)]
      exact hzero_bv 64 zb (Or.inr rfl) hfb
    · simp only [wd, divZero, evalSymCond, evalSymCmp, evalSymExpr, heb, Ir.Val.toInt, Ir.IntW.bits]
      rw [← BitVec.setWidth_eq (BitVec.ofInt 64 zb), ← BitVec.setWidth_eq (0#64 : BitVec 64)]
      exact hzero_bv 64 zb (Or.inr rfl) hfb
  · intro hs hb0; subst hs
    have hpos : 0 < bw.bits := by cases bw <;> simp [Ir.IntW.bits]
    have hiff := int_tdiv_fits_signed bw.bits hpos za zb hfa hfb hb0
    rcases h3264 with rfl | rfl | rfl
    · simp only [wd, minBv, negOneBv, ov, evalSymCond, evalSymCmp, evalSymExpr, hea, heb, Ir.Val.toInt, Ir.IntW.bits] at hiff ⊢
      have ha_eq : ((BitVec.ofInt 64 za).setWidth 32 == (0x8000_0000#64 : BitVec 64).setWidth 32) = decide (za = -(2 ^ 31 : Int)) := by
        by_cases h : za = -(2 ^ 31 : Int)
        · subst h; decide
        · simp only [h, decide_false, beq_eq_false_iff_ne]
          intro heq; have := congrArg BitVec.toInt heq
          rw [toInt32_of_fits za hfa] at this
          have hmin : ((0x8000_0000#64 : BitVec 64).setWidth 32).toInt = -(2 ^ 31 : Int) := by decide
          omega
      have hb_eq : ((BitVec.ofInt 64 zb).setWidth 32 == (0xffff_ffff#64 : BitVec 64).setWidth 32) = decide (zb = -1) := by
        by_cases h : zb = -1
        · subst h; decide
        · simp only [h, decide_false, beq_eq_false_iff_ne]
          intro heq; have := congrArg BitVec.toInt heq
          rw [toInt32_of_fits zb hfb] at this
          have hneg : ((0xffff_ffff#64 : BitVec 64).setWidth 32).toInt = -1 := by decide
          omega
      rw [ha_eq, hb_eq]
      by_cases hn : za = -(2 ^ 31 : Int) ∧ zb = -1
      · have hbf : (Ir.IT.mk true 32).fits (za.tdiv zb) = false := by
          cases hf : (Ir.IT.mk true 32).fits (za.tdiv zb)
          · rfl
          · exact absurd hn (hiff.mp hf)
        rw [hbf, hn.1, hn.2]; decide
      · have hbt : (Ir.IT.mk true 32).fits (za.tdiv zb) = true := hiff.mpr hn
        rw [hbt]
        by_cases h1 : za = -(2 ^ 31 : Int)
        · have h2 : zb ≠ -1 := fun hc => hn ⟨h1, hc⟩
          rw [h1, decide_eq_false h2]; decide
        · rw [decide_eq_false h1]; simp
    · simp only [wd, minBv, negOneBv, ov, evalSymCond, evalSymCmp, evalSymExpr, hea, heb, Ir.Val.toInt, Ir.IntW.bits] at hiff ⊢
      have ha_eq : (BitVec.ofInt 64 za == 0x8000_0000_0000_0000#64) = decide (za = -(2 ^ 63 : Int)) := by
        by_cases h : za = -(2 ^ 63 : Int)
        · subst h; decide
        · simp only [h, decide_false, beq_eq_false_iff_ne]
          intro heq; have := congrArg BitVec.toInt heq
          rw [toInt64_of_fits za hfa] at this
          have hmin : (0x8000_0000_0000_0000#64 : BitVec 64).toInt = -(2 ^ 63 : Int) := by decide
          omega
      have hb_eq : (BitVec.ofInt 64 zb == 0xffff_ffff_ffff_ffff#64) = decide (zb = -1) := by
        by_cases h : zb = -1
        · subst h; decide
        · simp only [h, decide_false, beq_eq_false_iff_ne]
          intro heq; have := congrArg BitVec.toInt heq
          rw [toInt64_of_fits zb hfb] at this
          have hneg : (0xffff_ffff_ffff_ffff#64 : BitVec 64).toInt = -1 := by decide
          omega
      rw [ha_eq, hb_eq]
      by_cases hn : za = -(2 ^ 63 : Int) ∧ zb = -1
      · have hbf : (Ir.IT.mk true 64).fits (za.tdiv zb) = false := by
          cases hf : (Ir.IT.mk true 64).fits (za.tdiv zb)
          · rfl
          · exact absurd hn (hiff.mp hf)
        rw [hbf, hn.1, hn.2]; decide
      · have hbt : (Ir.IT.mk true 64).fits (za.tdiv zb) = true := hiff.mpr hn
        rw [hbt]
        by_cases h1 : za = -(2 ^ 63 : Int)
        · have h2 : zb ≠ -1 := fun hc => hn ⟨h1, hc⟩
          rw [h1, decide_eq_false h2]; decide
        · rw [decide_eq_false h1]; simp
    · simp only [wd, minBv, negOneBv, ov, evalSymCond, evalSymCmp, evalSymExpr, hea, heb, Ir.Val.toInt, Ir.IntW.bits] at hiff ⊢
      have ha_eq : (BitVec.ofInt 64 za == 0x8000_0000_0000_0000#64) = decide (za = -(2 ^ 63 : Int)) := by
        by_cases h : za = -(2 ^ 63 : Int)
        · subst h; decide
        · simp only [h, decide_false, beq_eq_false_iff_ne]
          intro heq; have := congrArg BitVec.toInt heq
          rw [toInt64_of_fits za hfa] at this
          have hmin : (0x8000_0000_0000_0000#64 : BitVec 64).toInt = -(2 ^ 63 : Int) := by decide
          omega
      have hb_eq : (BitVec.ofInt 64 zb == 0xffff_ffff_ffff_ffff#64) = decide (zb = -1) := by
        by_cases h : zb = -1
        · subst h; decide
        · simp only [h, decide_false, beq_eq_false_iff_ne]
          intro heq; have := congrArg BitVec.toInt heq
          rw [toInt64_of_fits zb hfb] at this
          have hneg : (0xffff_ffff_ffff_ffff#64 : BitVec 64).toInt = -1 := by decide
          omega
      rw [ha_eq, hb_eq]
      by_cases hn : za = -(2 ^ 63 : Int) ∧ zb = -1
      · have hbf : (Ir.IT.mk true 64).fits (za.tdiv zb) = false := by
          cases hf : (Ir.IT.mk true 64).fits (za.tdiv zb)
          · rfl
          · exact absurd hn (hiff.mp hf)
        rw [hbf, hn.1, hn.2]; decide
      · have hbt : (Ir.IT.mk true 64).fits (za.tdiv zb) = true := hiff.mpr hn
        rw [hbt]
        by_cases h1 : za = -(2 ^ 63 : Int)
        · have h2 : zb ≠ -1 := fun hc => hn ⟨h1, hc⟩
          rw [h1, decide_eq_false h2]; decide
        · rw [decide_eq_false h1]; simp
  · intro hb0 hf_q
    rw [hk]
    apply canonizeIrInt_fits_sound hk hf_q
    have hzb_ne_nat : ∀ (n : Nat), (Ir.IT.mk false n).fits zb = true → zb.toNat ≠ 0 := by
      intro n hf heq
      unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi at hf
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, ite_false] at hf
      have hz0 : zb = 0 := by omega
      exact hb0 hz0
    have hdiv_n_eq : ∀ (n : Nat), (Ir.IT.mk false n).fits za = true → (Ir.IT.mk false n).fits zb = true →
        za.toNat / zb.toNat = (za.tdiv zb).toNat := by
      intro n h1 h2
      unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi at h1 h2
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, ite_false] at h1 h2
      have hza : za = (za.toNat : Int) := (Int.toNat_of_nonneg h1.1).symm
      have hzb : zb = (zb.toNat : Int) := (Int.toNat_of_nonneg h2.1).symm
      have : za.tdiv zb = ((za.toNat / zb.toNat : Nat) : Int) := by
        rw [hza, hzb]; rfl
      rw [this, Int.toNat_natCast]
    have hrt32 : ∀ x : BitVec 32, (x.setWidth 64).setWidth 32 = x := fun x => by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]
    have hdiv_nn : ∀ (n : Nat), (Ir.IT.mk false n).fits za = true → (Ir.IT.mk false n).fits zb = true →
        0 ≤ za.tdiv zb := by
      intro n h1 h2
      unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi at h1 h2
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, ite_false] at h1 h2
      exact Int.tdiv_nonneg h1.1 h2.1
    rcases h3264 with rfl | rfl | rfl <;> cases s
    · simp only [wd, Bool.false_eq_true, ite_false, evalSymExpr, evalSymBin, A64.State.maskWidth, hea, heb, Ir.Val.toInt, Ir.IntW.bits]
      have hzb_eq : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofInt 64 zb))).toNat = zb.toNat := by
        rw [BitVec.toNat_setWidth, toNat32_of_fits zb hfb]
        have hlt : zb.toNat < 2 ^ 64 := by
          have hf' := hfb; unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi at hf'
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, ite_false] at hf'
          have hhi : zb ≤ 2 ^ 32 - 1 := hf'.2
          have hlo : 0 ≤ zb := hf'.1
          omega
        exact Nat.mod_eq_of_lt hlt
      have hza_eq : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofInt 64 za))).toNat = za.toNat := by
        rw [BitVec.toNat_setWidth, toNat32_of_fits za hfa]
        have hlt : za.toNat < 2 ^ 64 := by
          have hf' := hfa; unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi at hf'
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, ite_false] at hf'
          have hhi : za ≤ 2 ^ 32 - 1 := hf'.2
          have hlo : 0 ≤ za := hf'.1
          omega
        exact Nat.mod_eq_of_lt hlt
      rw [hzb_eq, hza_eq,
          ite_eq_right (by rw [beq_false_of_ne (hzb_ne_nat 32 hfb)]; decide),
          hdiv_n_eq 32 hfa hfb]
      have hnn := hdiv_nn 32 hfa hfb
      have hf_q' := hf_q; unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi at hf_q'
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, ite_false] at hf_q'
      have hhi_q : za.tdiv zb ≤ 2 ^ 32 - 1 := hf_q'.2
      have hq32 : (za.tdiv zb).toNat < 2 ^ 32 := by omega
      have hq64 : (za.tdiv zb).toNat < 2 ^ 64 := by omega
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq32, Nat.mod_eq_of_lt hq64]
      unfold Ir.IT.rep; rw [Int.emod_eq_of_lt hnn (by omega : za.tdiv zb < ((2 ^ 32 : Nat) : Int))]
    · simp only [wd, ite_true, evalSymExpr, evalSymBin, A64.State.maskWidth, hea, heb, Ir.Val.toInt, Ir.IntW.bits]
      rw [sw32_ofInt za, sw32_ofInt zb, hrt32, hrt32,
          show (BitVec.ofInt 32 zb).toInt = zb by rw [← sw32_ofInt zb]; exact toInt32_of_fits zb hfb,
          show (BitVec.ofInt 32 za).toInt = za by rw [← sw32_ofInt za]; exact toInt32_of_fits za hfa,
          ite_eq_right (by rw [beq_false_of_ne (show zb ≠ 0 from hb0)]; decide)]
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
      have hp32 : (0 : Int) < ((2 ^ 32 : Nat) : Int) := by decide
      have hlt32 : ((za.tdiv zb) % ((2 ^ 32 : Nat) : Int)).toNat < 2 ^ 32 := by
        have hm := Int.emod_lt_of_pos (za.tdiv zb) hp32
        have hnn := Int.emod_nonneg (za.tdiv zb) (Int.ne_of_gt hp32)
        have : (((za.tdiv zb) % ((2 ^ 32 : Nat) : Int)).toNat : Int) < ((2 ^ 32 : Nat) : Int) := by
          rw [Int.toNat_of_nonneg hnn]; exact hm
        exact_mod_cast this
      rw [Nat.mod_eq_of_lt (show _ < 2 ^ 64 by omega), Nat.mod_eq_of_lt hlt32]; rfl
    · simp only [wd, Bool.false_eq_true, ite_false, evalSymExpr, evalSymBin, A64.State.maskWidth, hea, heb, Ir.Val.toInt, Ir.IntW.bits]
      rw [toNat64_of_fits zb hfb, toNat64_of_fits za hfa,
          ite_eq_right (by rw [beq_false_of_ne (hzb_ne_nat 64 hfb)]; decide),
          hdiv_n_eq 64 hfa hfb, BitVec.toNat_ofNat]
      have hnn := hdiv_nn 64 hfa hfb
      have hf_q' := hf_q; unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi at hf_q'
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, ite_false] at hf_q'
      have hhi_q : za.tdiv zb ≤ 2 ^ 64 - 1 := hf_q'.2
      have hq64 : (za.tdiv zb).toNat < 2 ^ 64 := by omega
      unfold Ir.IT.rep; rw [Int.emod_eq_of_lt hnn (by omega : za.tdiv zb < ((2 ^ 64 : Nat) : Int))]
      simp only [Nat.mod_eq_of_lt hq64]
    · simp only [wd, ite_true, evalSymExpr, evalSymBin, A64.State.maskWidth, hea, heb, Ir.Val.toInt, Ir.IntW.bits]
      rw [toInt64_of_fits zb hfb, toInt64_of_fits za hfa,
          ite_eq_right (by rw [beq_false_of_ne (show zb ≠ 0 from hb0)]; decide)]
      exact it_rep_mod_bv true 64 (by decide) (za.tdiv zb)
    · simp only [wd, Bool.false_eq_true, ite_false, evalSymExpr, evalSymBin, A64.State.maskWidth, hea, heb, Ir.Val.toInt, Ir.IntW.bits]
      rw [toNat64_of_fits zb hfb, toNat64_of_fits za hfa,
          ite_eq_right (by rw [beq_false_of_ne (hzb_ne_nat 64 hfb)]; decide),
          hdiv_n_eq 64 hfa hfb, BitVec.toNat_ofNat]
      have hnn := hdiv_nn 64 hfa hfb
      have hf_q' := hf_q; unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi at hf_q'
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, ite_false] at hf_q'
      have hhi_q : za.tdiv zb ≤ 2 ^ 64 - 1 := hf_q'.2
      have hq64 : (za.tdiv zb).toNat < 2 ^ 64 := by omega
      unfold Ir.IT.rep; rw [Int.emod_eq_of_lt hnn (by omega : za.tdiv zb < ((2 ^ 64 : Nat) : Int))]
      simp only [Nat.mod_eq_of_lt hq64]
    · simp only [wd, ite_true, evalSymExpr, evalSymBin, A64.State.maskWidth, hea, heb, Ir.Val.toInt, Ir.IntW.bits]
      rw [toInt64_of_fits zb hfb, toInt64_of_fits za hfa,
          ite_eq_right (by rw [beq_false_of_ne (show zb ≠ 0 from hb0)]; decide)]
      exact it_rep_mod_bv true 64 (by decide) (za.tdiv zb)

theorem arith_neg_sound {T : Ir.Types} {ρ : SymEnv} {ty : Ir.Ty}
    {s : Bool} {bw : Ir.IntW} {a : Ir.Val} {ea : SymExpr}
    (hk : T.key ty = .int s bw) (h3264 : bw = .w32 ∨ bw = .w64 ∨ bw = .size)
    (ha : ValRep T ty a (evalSymExpr ρ ea)) :
    let wd := match bw with | .w32 => A64.Width.w | _ => A64.Width.x
    let minBv : BitVec 64 := match wd with | .w => 0x8000_0000#64 | .x => 0x8000_0000_0000_0000#64
    let ov := if s then SymCond.cmp .eq wd ea (.const minBv) else SymCond.cmp .ne wd ea (.const 0#64)
    evalSymCond ρ ov = !(Ir.IT.mk s bw.bits).fits (-a.toInt) ∧
    ((Ir.IT.mk s bw.bits).fits (-a.toInt) = true →
      ValRep T ty ((Ir.Key.int s bw).val (-a.toInt))
        (evalSymExpr ρ (canonizeIrInt (some (T.key ty)) (.un .neg wd ea)))) := by
  intro wd minBv ov
  obtain ⟨za, rfl, hfa, hea⟩ := valRep_int_unfold hk ha
  constructor
  · rcases h3264 with rfl | rfl | rfl <;> cases s
    · simp only [wd, ov, Bool.false_eq_true, ite_false, evalSymCond, evalSymCmp, evalSymExpr, hea, Ir.Val.toInt, Ir.IntW.bits]
      unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi at hfa ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, ite_false] at hfa ⊢
      by_cases h : za = 0
      · subst h; decide
      · have hne : (BitVec.ofInt 64 za).setWidth 32 ≠ (0#64 : BitVec 64).setWidth 32 := by
          intro heq; have := congrArg BitVec.toNat heq
          rw [toNat32_of_fits za (by unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi; simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, ite_false]; exact hfa),
            BitVec.toNat_setWidth, BitVec.toNat_zero] at this
          omega
        simp only [bne_iff_ne, ne_eq, decide_eq_true_eq, show ¬(0 ≤ -za) by omega, decide_false, Bool.false_and, Bool.not_false]
        exact hne
    · simp only [wd, minBv, ov, ite_true, evalSymCond, evalSymCmp, evalSymExpr, hea, Ir.Val.toInt, Ir.IntW.bits]
      have hfa' := hfa
      unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi at hfa' ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq, ite_true] at hfa' ⊢
      have hlo : -(2 ^ 31 : Int) ≤ za := hfa'.1
      have hhi : za ≤ 2 ^ 31 - 1 := hfa'.2
      by_cases h : za = -(2 ^ 31 : Int)
      · subst h; decide
      · have hne : (BitVec.ofInt 64 za).setWidth 32 ≠ (0x8000_0000#64 : BitVec 64).setWidth 32 := by
          intro heq; have := congrArg BitVec.toInt heq
          rw [toInt32_of_fits za hfa] at this
          have hmin : ((0x8000_0000#64 : BitVec 64).setWidth 32).toInt = -(2 ^ 31 : Int) := by decide
          omega
        simp only [beq_false_of_ne hne,
          decide_eq_true (show -(2 ^ 31 : Int) ≤ -za by omega),
          decide_eq_true (show -za ≤ (2 : Int) ^ 31 - 1 by omega),
          Bool.and_self, Bool.not_true]
    · simp only [wd, ov, Bool.false_eq_true, ite_false, evalSymCond, evalSymCmp, evalSymExpr, hea, Ir.Val.toInt, Ir.IntW.bits]
      unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi at hfa ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, ite_false] at hfa ⊢
      by_cases h : za = 0
      · subst h; decide
      · have hne : BitVec.ofInt 64 za ≠ 0#64 := by
          intro heq; have := congrArg BitVec.toNat heq
          rw [toNat64_of_fits za (by unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi; simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, ite_false]; exact hfa),
            BitVec.toNat_zero] at this
          omega
        simp only [bne_iff_ne, ne_eq, decide_eq_true_eq, show ¬(0 ≤ -za) by omega, decide_false, Bool.false_and, Bool.not_false]
        exact hne
    · simp only [wd, minBv, ov, ite_true, evalSymCond, evalSymCmp, evalSymExpr, hea, Ir.Val.toInt, Ir.IntW.bits]
      have hfa' := hfa
      unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi at hfa' ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq, ite_true] at hfa' ⊢
      have hlo : -(2 ^ 63 : Int) ≤ za := hfa'.1
      have hhi : za ≤ 2 ^ 63 - 1 := hfa'.2
      by_cases h : za = -(2 ^ 63 : Int)
      · subst h; decide
      · have hne : BitVec.ofInt 64 za ≠ 0x8000_0000_0000_0000#64 := by
          intro heq; have := congrArg BitVec.toInt heq
          rw [toInt64_of_fits za hfa] at this
          have hmin : (0x8000_0000_0000_0000#64 : BitVec 64).toInt = -(2 ^ 63 : Int) := by decide
          omega
        simp only [beq_false_of_ne hne,
          decide_eq_true (show -(2 ^ 63 : Int) ≤ -za by omega),
          decide_eq_true (show -za ≤ (2 : Int) ^ 63 - 1 by omega),
          Bool.and_self, Bool.not_true]
    · simp only [wd, ov, Bool.false_eq_true, ite_false, evalSymCond, evalSymCmp, evalSymExpr, hea, Ir.Val.toInt, Ir.IntW.bits]
      unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi at hfa ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, ite_false] at hfa ⊢
      by_cases h : za = 0
      · subst h; decide
      · have hne : BitVec.ofInt 64 za ≠ 0#64 := by
          intro heq; have := congrArg BitVec.toNat heq
          rw [toNat64_of_fits za (by unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi; simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, ite_false]; exact hfa),
            BitVec.toNat_zero] at this
          omega
        simp only [bne_iff_ne, ne_eq, decide_eq_true_eq, show ¬(0 ≤ -za) by omega, decide_false, Bool.false_and, Bool.not_false]
        exact hne
    · simp only [wd, minBv, ov, ite_true, evalSymCond, evalSymCmp, evalSymExpr, hea, Ir.Val.toInt, Ir.IntW.bits]
      have hfa' := hfa
      unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi at hfa' ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq, ite_true] at hfa' ⊢
      have hlo : -(2 ^ 63 : Int) ≤ za := hfa'.1
      have hhi : za ≤ 2 ^ 63 - 1 := hfa'.2
      by_cases h : za = -(2 ^ 63 : Int)
      · subst h; decide
      · have hne : BitVec.ofInt 64 za ≠ 0x8000_0000_0000_0000#64 := by
          intro heq; have := congrArg BitVec.toInt heq
          rw [toInt64_of_fits za hfa] at this
          have hmin : (0x8000_0000_0000_0000#64 : BitVec 64).toInt = -(2 ^ 63 : Int) := by decide
          omega
        simp only [beq_false_of_ne hne,
          decide_eq_true (show -(2 ^ 63 : Int) ≤ -za by omega),
          decide_eq_true (show -za ≤ (2 : Int) ^ 63 - 1 by omega),
          Bool.and_self, Bool.not_true]
  · intro hf_n
    rw [hk]
    apply canonizeIrInt_fits_sound hk hf_n
    rcases h3264 with rfl | rfl | rfl
    · simp only [wd, evalSymExpr, evalSymUn, A64.State.maskWidth, hea, Ir.Val.toInt, Ir.IntW.bits]
      rw [show (0#64 : BitVec 64) - BitVec.ofInt 64 za = -BitVec.ofInt 64 za from BitVec.zero_sub _,
          ← BitVec.ofInt_neg, sw32_ofInt (-za), BitVec.toNat_setWidth, BitVec.toNat_ofInt]
      have hp32 : (0 : Int) < ((2 ^ 32 : Nat) : Int) := by decide
      have hlt32 : ((-za) % ((2 ^ 32 : Nat) : Int)).toNat < 2 ^ 32 := by
        have hm := Int.emod_lt_of_pos (-za) hp32
        have hnn := Int.emod_nonneg (-za) (Int.ne_of_gt hp32)
        have : (((-za) % ((2 ^ 32 : Nat) : Int)).toNat : Int) < ((2 ^ 32 : Nat) : Int) := by
          rw [Int.toNat_of_nonneg hnn]; exact hm
        exact_mod_cast this
      rw [Nat.mod_eq_of_lt (show _ < 2 ^ 64 by omega), Nat.mod_eq_of_lt hlt32]; rfl
    · simp only [wd, evalSymExpr, evalSymUn, A64.State.maskWidth, hea, Ir.Val.toInt, Ir.IntW.bits]
      rw [show (0#64 : BitVec 64) - BitVec.ofInt 64 za = -BitVec.ofInt 64 za from BitVec.zero_sub _,
          ← BitVec.ofInt_neg]; exact it_rep_mod_bv s 64 (by decide) (-za)
    · simp only [wd, evalSymExpr, evalSymUn, A64.State.maskWidth, hea, Ir.Val.toInt, Ir.IntW.bits]
      rw [show (0#64 : BitVec 64) - BitVec.ofInt 64 za = -BitVec.ofInt 64 za from BitVec.zero_sub _,
          ← BitVec.ofInt_neg]; exact it_rep_mod_bv s 64 (by decide) (-za)

theorem cast_exact_wrap_sound {T : Ir.Types} {ρ : SymEnv} {ty : Ir.Ty}
    {c : Ir.Cast} {arg : IrSymArg} {v : Ir.Val}
    (hc : c = .exact ∨ c = .wrap)
    (harg : IrArgRel T ρ arg v) (hscalar : argIsScalarOrLit64 T arg = true) :
    match T.key ty with
    | .int true bw =>
        ValRep T ty (c.run T ty v) (evalSymExpr ρ (if bw.bits < 64 then .un (.sext bw.bits) .x arg.expr else arg.expr))
    | .int false bw =>
        ValRep T ty (c.run T ty v) (evalSymExpr ρ (if bw.bits < 64 then .un (.zext bw.bits) .x arg.expr else arg.expr))
    | .bool =>
        ValRep T ty (c.run T ty v) (evalSymExpr ρ (.un (.zext 1) .x arg.expr))
    | .char =>
        ValRep T ty (c.run T ty v) (evalSymExpr ρ (.un (.zext 32) .x arg.expr))
    | .ref _ u =>
        T.wide u = false → ValRep T ty (c.run T ty v) (evalSymExpr ρ arg.expr)
    | .ptr _ u =>
        T.wide u = false → ValRep T ty (c.run T ty v) (evalSymExpr ρ arg.expr)
    | _ => True := by
  have hword_arg : evalSymExpr ρ arg.expr = v.word := by
    cases harg with
    | typed hv =>
      exact (valRep_word_eq hv).symm
    | lit _ _ => rfl
  have hrep_arg : ∀ (s : Bool) (bits : Nat), bits ≤ 64 →
      (evalSymExpr ρ arg.expr).toNat % 2 ^ bits = (Ir.IT.mk s bits).rep v.toInt := by
    intro s bits hle
    have hw : (evalSymExpr ρ arg.expr).toNat = (BitVec.ofInt 64 v.toInt).toNat := by
      rw [hword_arg]
      cases v <;> simp [Ir.Val.word, Ir.Val.toInt, BitVec.toNat_ofInt]
    rw [hw]; exact it_rep_mod_bv s bits hle v.toInt
  cases hk : T.key ty with
  | int s bw =>
    have hle : bw.bits ≤ 64 := by cases bw <;> simp [Ir.IntW.bits]
    have hcan := canonizeIrInt_wrap_sound hk (hrep_arg s bw.bits hle)
    have hrun : c.run T ty v = (Ir.Key.int s bw).val ((Ir.IT.mk s bw.bits).wrap v.toInt) := by
      rcases hc with rfl | rfl <;> simp [Ir.Cast.run, hk, Ir.Key.isInt, Ir.Key.it]
    rw [hrun]
    cases s <;> simpa [canonizeIrInt] using hcan
  | bool =>
    have hrun : c.run T ty v = (Ir.Key.bool).val ((Ir.IT.mk false 1).wrap v.toInt) := by
      rcases hc with rfl | rfl <;> simp [Ir.Cast.run, hk, Ir.Key.isInt, Ir.Key.it]
    rw [hrun]; unfold ValRep; rw [hk]
    have hrep := hrep_arg false 1 (by decide)
    have h1 : (Ir.IT.mk false 1).wrap v.toInt = ((evalSymExpr ρ arg.expr).toNat % 2 : Int) := by
      unfold Ir.IT.wrap; simp only [Bool.false_eq_true, false_and, ite_false]
      have h2 : (Ir.IT.mk false 1).rep v.toInt = (evalSymExpr ρ arg.expr).toNat % 2 := by simpa using hrep.symm
      exact_mod_cast h2
    rw [h1]; simp only [Ir.Key.val, evalSymExpr, evalSymUn, A64.State.maskWidth, zextBv]
    simp only [show ¬(1 ≥ 64) by omega, ite_false]
    have h01 : (evalSymExpr ρ arg.expr).toNat % 2 = 0 ∨ (evalSymExpr ρ arg.expr).toNat % 2 = 1 := by omega
    have hcast : ((evalSymExpr ρ arg.expr).toNat : Int) % 2 = (((evalSymExpr ρ arg.expr).toNat % 2 : Nat) : Int) :=
      (Int.natCast_emod _ 2).symm
    rcases h01 with h0 | h1'
    · rw [hcast, h0]
      change ((evalSymExpr ρ arg.expr).setWidth 1).setWidth 64 = if ((0 : Int) != 0) = true then 1#64 else 0#64
      rw [ite_eq_right (by decide)]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, h0]
    · rw [hcast, h1']
      change ((evalSymExpr ρ arg.expr).setWidth 1).setWidth 64 = if ((1 : Int) != 0) = true then 1#64 else 0#64
      rw [ite_eq_left (by decide)]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, h1']
  | char =>
    have hrun : c.run T ty v = (Ir.Key.char).val ((Ir.IT.mk false 32).wrap v.toInt) := by
      rcases hc with rfl | rfl <;> simp [Ir.Cast.run, hk, Ir.Key.isInt, Ir.Key.it]
    rw [hrun]; unfold ValRep; rw [hk]
    have hrep := hrep_arg false 32 (by decide)
    have hfit := int_wrap_fits (Ir.IT.mk false 32) (by decide) v.toInt
    unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi at hfit
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, ite_false] at hfit
    refine ⟨hfit.1, by omega, ?_⟩
    simp only [evalSymExpr, evalSymUn, A64.State.maskWidth, zextBv, show ¬(32 ≥ 64) by omega, ite_false]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofInt]
    have hm : (Ir.IT.mk false 32).wrap v.toInt = ((Ir.IT.mk false 32).rep v.toInt : Int) := by
      unfold Ir.IT.wrap; simp
    rw [hm, ← hrep]
    have hlt32 : (evalSymExpr ρ arg.expr).toNat % 2 ^ 32 < 2 ^ 64 := by omega
    rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast hlt32), Int.toNat_natCast, Nat.mod_eq_of_lt hlt32]
  | ref m u =>
    intro hnw; unfold ValRep; rw [hk, hword_arg]
    rcases hc with rfl | rfl
    · cases v <;> simp [Ir.Cast.run, hk, hnw, Ir.Val.word]
    · simp only [Ir.Cast.run, hk, Ir.Key.it, Ir.Key.val]
      refine ⟨hnw, ?_⟩
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofInt]
      have hwrap : (Ir.IT.mk false 64).rep ((Ir.IT.mk false 64).wrap v.toInt) = (Ir.IT.mk false 64).rep v.toInt :=
        it_rep_wrap (Ir.IT.mk false 64) v.toInt
      change (v.word).toNat = (Ir.IT.mk false 64).rep ((Ir.IT.mk false 64).wrap v.toInt)
      rw [hwrap]; cases v <;> simp [Ir.Val.word, Ir.Val.toInt, Ir.IT.rep, BitVec.toNat_ofInt]
      · rename_i a; exact (Nat.mod_eq_of_lt a.isLt).symm
      · rename_i a _; exact (Nat.mod_eq_of_lt a.isLt).symm
      · rename_i a _; exact (Nat.mod_eq_of_lt a.isLt).symm
      · rename_i t _; exact (by rfl)
  | ptr m u =>
    intro hnw; unfold ValRep; rw [hk, hword_arg]
    rcases hc with rfl | rfl
    · cases v <;> simp [Ir.Cast.run, hk, hnw, Ir.Val.word]
    · simp only [Ir.Cast.run, hk, Ir.Key.it, Ir.Key.val]
      refine ⟨hnw, ?_⟩
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofInt]
      have hwrap : (Ir.IT.mk false 64).rep ((Ir.IT.mk false 64).wrap v.toInt) = (Ir.IT.mk false 64).rep v.toInt :=
        it_rep_wrap (Ir.IT.mk false 64) v.toInt
      change (v.word).toNat = (Ir.IT.mk false 64).rep ((Ir.IT.mk false 64).wrap v.toInt)
      rw [hwrap]; cases v <;> simp [Ir.Val.word, Ir.Val.toInt, Ir.IT.rep, BitVec.toNat_ofInt]
      · rename_i a; exact (Nat.mod_eq_of_lt a.isLt).symm
      · rename_i a _; exact (Nat.mod_eq_of_lt a.isLt).symm
      · rename_i a _; exact (Nat.mod_eq_of_lt a.isLt).symm
      · rename_i t _; exact (by rfl)
  | float _ | str | array _ _ | slice _ _ | tuple _ | adt _ | fn _ _ _ | vec _ _ | mask _ _ => trivial

end A64Leaf
