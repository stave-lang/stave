import A64Stave.Term

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Stave

open Ir (IT Val)
open A64 (Width)

def U {n : Nat} (v : BitVec n) : Val := .int (v.toNat : Int)
def I {n : Nat} (v : BitVec n) : Val := .int v.toInt

theorem wrapU (n : Nat) (z : Int) : (IT.mk false n).wrap z = ((BitVec.ofInt n z).toNat : Int) := by
  unfold IT.wrap IT.rep
  simp only [Bool.false_eq_true, false_and, ite_false, BitVec.toNat_ofInt]

theorem wrapS (w : Width) (z : Int) : (IT.mk true w.bits).wrap z = (BitVec.ofInt w.bits z).toInt := by
  cases w <;> simp only [IT.wrap, IT.rep, true_and, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofInt, Width.bits] <;>
    split <;> split <;> omega

theorem repU {n : Nat} (v : BitVec n) : (IT.mk false n).rep (v.toNat : Int) = v.toNat := by
  unfold IT.rep
  have := v.isLt
  dsimp only
  rw [← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt this]

theorem ofInt_toNat {n : Nat} (v : BitVec n) : BitVec.ofInt n (v.toNat : Int) = v := by
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem ofNat_toNat' {n : Nat} (v : BitVec n) : BitVec.ofNat n v.toNat = v := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem wrapU_nat (n k : Nat) : (IT.mk false n).wrap (k : Int) = ((BitVec.ofNat n k).toNat : Int) := by
  rw [wrapU, BitVec.ofInt_natCast]

section
variable {n : Nat} (a b : BitVec n)

theorem int_add : (IT.mk false n).wrap ((a.toNat : Int) + (b.toNat : Int)) = ((a + b).toNat : Int) := by
  rw [wrapU, BitVec.ofInt_add, ofInt_toNat, ofInt_toNat]

theorem int_sub : (IT.mk false n).wrap ((a.toNat : Int) - (b.toNat : Int)) = ((a - b).toNat : Int) := by
  rw [wrapU, Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, ofInt_toNat, ofInt_toNat, BitVec.sub_eq_add_neg]

theorem int_mul : (IT.mk false n).wrap ((a.toNat : Int) * (b.toNat : Int)) = ((a * b).toNat : Int) := by
  rw [wrapU, BitVec.ofInt_mul, ofInt_toNat, ofInt_toNat]

theorem int_and : (IT.mk false n).wrap (Nat.land ((IT.mk false n).rep a.toNat) ((IT.mk false n).rep b.toNat) : Nat) = ((a &&& b).toNat : Int) := by
  rw [repU, repU, wrapU_nat]
  exact congrArg (fun v : BitVec n => (v.toNat : Int)) (ofNat_toNat' (a &&& b))

theorem int_or : (IT.mk false n).wrap (Nat.lor ((IT.mk false n).rep a.toNat) ((IT.mk false n).rep b.toNat) : Nat) = ((a ||| b).toNat : Int) := by
  rw [repU, repU, wrapU_nat]
  exact congrArg (fun v : BitVec n => (v.toNat : Int)) (ofNat_toNat' (a ||| b))

theorem int_xor : (IT.mk false n).wrap (Nat.xor ((IT.mk false n).rep a.toNat) ((IT.mk false n).rep b.toNat) : Nat) = ((a ^^^ b).toNat : Int) := by
  rw [repU, repU, wrapU_nat]
  exact congrArg (fun v : BitVec n => (v.toNat : Int)) (ofNat_toNat' (a ^^^ b))

theorem int_not : (IT.mk false n).wrap (2 ^ n - 1 - ((IT.mk false n).rep a.toNat : Int)) = ((~~~a).toNat : Int) := by
  rw [repU]
  have h := a.isLt
  have e : (2 ^ n - 1 - (a.toNat : Int)) = ((2 ^ n - 1 - a.toNat : Nat) : Int) := by
    have : ((2 ^ n : Nat) : Int) = (2 : Int) ^ n := by simp
    omega
  rw [e, wrapU_nat, ← BitVec.toNat_not, ofInt_toNat']
where
  ofInt_toNat' : ((BitVec.ofNat n (~~~a).toNat).toNat : Int) = ((~~~a).toNat : Int) := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem int_shl (k : Nat) : (IT.mk false n).wrap ((a.toNat : Int) * 2 ^ k) = ((a <<< k).toNat : Int) := by
  have e : (a.toNat : Int) * 2 ^ k = ((a.toNat * 2 ^ k : Nat) : Int) := by simp
  rw [e, wrapU_nat, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

theorem int_shr (k : Nat) : (a.toNat : Int) / 2 ^ k = ((a >>> k).toNat : Int) := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  simp

theorem int_sar (k : Nat) : a.toInt / 2 ^ k = (a.sshiftRight k).toInt := by
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  simp

end

theorem maskedU (w : Width) (b : BitVec w.bits) (s : Bool) : (IT.mk s w.bits).masked (b.toNat : Int) = b.toNat % w.bits := by
  unfold IT.masked
  cases w <;> simp only [Width.bits] <;> omega

theorem emod_32 (b : BitVec 32) : (b.toInt % ((32 : Nat) : Int)).toNat = b.toNat % 32 := by
  rw [BitVec.toInt_eq_toNat_cond]
  split <;> omega

theorem emod_64 (b : BitVec 64) : (b.toInt % ((64 : Nat) : Int)).toNat = b.toNat % 64 := by
  rw [BitVec.toInt_eq_toNat_cond]
  split <;> omega

theorem maskedS (w : Width) (b : BitVec w.bits) (s : Bool) : (IT.mk s w.bits).masked b.toInt = b.toNat % w.bits := by
  cases w
  · exact emod_32 b
  · exact emod_64 b

theorem maskedN (w : Width) (k : Nat) (h : k < w.bits) (s : Bool) : (IT.mk s w.bits).masked (k : Int) = k := by
  unfold IT.masked
  cases w <;> simp only [Width.bits] at * <;> omega

theorem ofInt_toInt' {n : Nat} (v : BitVec n) : BitVec.ofInt n v.toInt = v := BitVec.ofInt_toInt

def Low (z n : Nat) : Prop := z ≤ 3 ∧ n % 2 ^ z = 0

theorem low0 (n : Nat) : Low 0 n := ⟨by decide, Nat.mod_one n⟩

theorem z_cases {z : Nat} (h : z ≤ 3) : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by omega

theorem Low.of_le {a b n : Nat} (h : Low b n) (hab : a ≤ b) : Low a n := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by omega, ?_⟩
  rcases z_cases h1 with rfl | rfl | rfl | rfl <;> rcases z_cases (Nat.le_trans hab h1) with rfl | rfl | rfl | rfl <;> omega

theorem Low.mod {z n : Nat} (h : Low z n) (w : Width) : Low z (n % 2 ^ w.bits) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, ?_⟩
  rcases z_cases h1 with rfl | rfl | rfl | rfl <;> cases w <;> simp only [Width.bits] at * <;> omega

theorem least_le (a b : Nat) : least a b ≤ a ∧ least a b ≤ b := by
  unfold least
  cases h : Nat.ble a b with
  | true => exact ⟨Nat.le_refl _, Nat.le_of_ble_eq_true h⟩
  | false =>
    have : ¬ a ≤ b := fun e => by rw [Nat.ble_eq_true_of_le e] at h; cases h
    exact ⟨by show b ≤ a; omega, Nat.le_refl _⟩

theorem most_is (a b : Nat) : most a b = a ∨ most a b = b := by
  unfold most
  cases Nat.ble a b
  · exact .inl rfl
  · exact .inr rfl

theorem litZ_ok (n : Nat) : Low (litZ n) n := by
  unfold litZ
  cases h : Nat.beq (n % 8) 0 with
  | true => exact ⟨Nat.le_refl 3, Nat.eq_of_beq_eq_true h⟩
  | false =>
    cases h : Nat.beq (n % 4) 0 with
    | true => exact ⟨Nat.le_succ 2, Nat.eq_of_beq_eq_true h⟩
    | false =>
      cases h : Nat.beq (n % 2) 0 with
      | true => exact ⟨by decide, Nat.eq_of_beq_eq_true h⟩
      | false => exact low0 n

section
variable {z : Nat} {w : Width} {x y : BitVec w.bits}

theorem low_add (hx : Low z x.toNat) (hy : Low z y.toNat) : Low z (x + y).toNat := by
  rw [BitVec.toNat_add]
  refine Low.mod ⟨hx.1, ?_⟩ w
  rw [Nat.add_mod, hx.2, hy.2, Nat.zero_add, Nat.zero_mod]

theorem low_sub (hx : Low z x.toNat) (hy : Low z y.toNat) : Low z (x - y).toNat := by
  rw [BitVec.toNat_sub]
  refine Low.mod ⟨hx.1, ?_⟩ w
  have h1 := hx.2
  have h2 := hy.2
  have := y.isLt
  rcases z_cases hx.1 with rfl | rfl | rfl | rfl <;> cases w <;> simp only [Width.bits] at * <;> omega

theorem low_or (hx : Low z x.toNat) (hy : Low z y.toNat) : Low z (x ||| y).toNat := by
  refine ⟨hx.1, ?_⟩
  rw [BitVec.toNat_or, Nat.or_mod_two_pow, hx.2, hy.2]
  rfl

theorem low_xor (hx : Low z x.toNat) (hy : Low z y.toNat) : Low z (x ^^^ y).toNat := by
  refine ⟨hx.1, ?_⟩
  rw [BitVec.toNat_xor, Nat.xor_mod_two_pow, hx.2, hy.2]
  rfl

theorem low_and (h : Low z x.toNat ∨ Low z y.toNat) : Low z (x &&& y).toNat := by
  rcases h with h | h
  · refine ⟨h.1, ?_⟩
    rw [BitVec.toNat_and, Nat.and_mod_two_pow, h.2, Nat.zero_and]
  · refine ⟨h.1, ?_⟩
    rw [BitVec.toNat_and, Nat.and_mod_two_pow, h.2, Nat.and_zero]

theorem low_shl {k : Nat} (hx : Low z x.toNat) : Low (least 3 (z + k)) (x <<< k).toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  obtain ⟨h1, h2⟩ := least_le 3 (z + k)
  refine Low.mod ⟨h1, ?_⟩ w
  generalize least 3 (z + k) = q at h1 h2
  have h3 : 2 ^ q ∣ x.toNat * 2 ^ k := by
    refine Nat.dvd_trans (Nat.pow_dvd_pow 2 h2) ?_
    rw [Nat.pow_add]
    exact Nat.mul_dvd_mul (Nat.dvd_of_mod_eq_zero hx.2) (Nat.dvd_refl _)
  exact Nat.mod_eq_zero_of_dvd h3

end

end A64Stave
