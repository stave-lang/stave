import Wasm.VecMul

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes
open Ir (LaneOp TrapKind)
open Ir.Soft (El)

section

variable {w : Nat}

theorem masked_num (hw : w ∣ 2 ^ w) (g : Bool) (z : Int) :
    (tyOf g w).masked (num g (BitVec.ofInt w z)) = (z % (w : Int)).toNat := by
  unfold Ir.IT.masked
  show ((num g (BitVec.ofInt w z)) % (w : Int)).toNat = _
  have h1 : num g (BitVec.ofInt w z) % ((2 ^ w : Nat) : Int) = z % ((2 ^ w : Nat) : Int) := by
    have h := congrArg BitVec.toNat (ofInt_num g (BitVec.ofInt w z))
    rw [BitVec.toNat_ofInt, BitVec.toNat_ofInt] at h
    have hp : (0 : Int) < ((2 ^ w : Nat) : Int) := by exact_mod_cast Nat.two_pow_pos w
    have h2 := Int.emod_nonneg (num g (BitVec.ofInt w z)) (show ((2 ^ w : Nat) : Int) ≠ 0 by omega)
    have h3 := Int.emod_nonneg z (show ((2 ^ w : Nat) : Int) ≠ 0 by omega)
    omega
  have hd : (w : Int) ∣ ((2 ^ w : Nat) : Int) := by exact_mod_cast hw
  rw [← Int.emod_emod_of_dvd (num g (BitVec.ofInt w z)) hd, h1, Int.emod_emod_of_dvd _ hd]

theorem bits_dvd (s : Shape) : s.bits ∣ 2 ^ s.bits := by cases s <;> decide

theorem shl_ofInt (g : Bool) (a : BitVec w) (k : Nat) : BitVec.ofInt w (num g a * 2 ^ k) = a <<< k := by
  rw [BitVec.ofInt_mul, ofInt_num, show (2 : Int) ^ k = ((2 ^ k : Nat) : Int) by norm_cast, ofInt_nat]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.mul_mod_mod, Nat.shiftLeft_eq]

theorem shr_ofInt (g : Bool) (a : BitVec w) (k : Nat) :
    BitVec.ofInt w (num g a / 2 ^ k) = if g then a.sshiftRight k else a >>> k := by
  cases g
  · simp only [num, Bool.false_eq_true, ite_false]
    rw [show (a.toNat : Int) / 2 ^ k = ((a.toNat / 2 ^ k : Nat) : Int) by norm_cast, ofInt_nat]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt)
  · simp only [num, ite_true]
    rw [show (2 : Int) ^ k = ((2 ^ k : Nat) : Int) by norm_cast, ← Int.shiftRight_eq_div_pow, ← BitVec.toInt_sshiftRight, BitVec.ofInt_toInt]

theorem total_shl (hw : 0 < w) (hd : w ∣ 2 ^ w) (g : Bool) (a : BitVec w) (z : Int) :
    Ir.Soft.total (.int (tyOf g w)) .shlWrap a.toNat ((tyOf g w).rep z) = (a <<< (z % (w : Int)).toNat).toNat := by
  rw [rep_eq, total_of hw g _ (by decide) (by decide)]
  simp only [Ir.Total.int, ofInt_wrap]
  rw [masked_num hd, shl_ofInt]

theorem total_shr (hw : 0 < w) (hd : w ∣ 2 ^ w) (g : Bool) (a : BitVec w) (z : Int) :
    Ir.Soft.total (.int (tyOf g w)) .shrWrap a.toNat ((tyOf g w).rep z) =
      (if g then a.sshiftRight (z % (w : Int)).toNat else a >>> (z % (w : Int)).toNat).toNat := by
  rw [rep_eq, total_of hw g _ (by decide) (by decide)]
  simp only [Ir.Total.int]
  rw [masked_num hd, shr_ofInt]

theorem num_small (hw : 0 < w) (g : Bool) {z : Int} (h1 : 0 ≤ z) (h2 : z < w) : num g (BitVec.ofInt w z) = z := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h1
  have hn : n < w := by omega
  have hq : n < 2 ^ (w - 1) := by have := Nat.lt_two_pow_self (n := w - 1); omega
  have hp : 2 * 2 ^ (w - 1) = 2 ^ w := by rw [← Nat.pow_succ']; congr 1; omega
  have hv : (BitVec.ofNat w n).toNat = n := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  show num g (BitVec.ofInt w (n : Int)) = n
  rw [ofInt_nat]
  cases g
  · simp only [num, Bool.false_eq_true, ite_false, hv]
  · simp only [num, ite_true]
    rw [BitVec.toInt_eq_toNat_cond, hv, ite_eq_left (by omega)]

theorem arith_shl (hw : 0 < w) (g : Bool) (a : BitVec w) {z : Int} (h1 : 0 ≤ z) (h2 : z < w) :
    Ir.Soft.arith (.int (tyOf g w)) .shl a.toNat ((tyOf g w).rep z) = .ok (a <<< (z % (w : Int)).toNat).toNat := by
  have hm : (z % (w : Int)).toNat = z.toNat := by rw [Int.emod_eq_of_lt h1 h2]
  simp only [Ir.Soft.arith, Ir.Arith.run]
  rw [rep_eq, wrap_num hw, wrap_num hw, num_small hw g h1 h2, Ir.IT.amount, ite_eq_left ⟨h1, h2⟩]
  simp only [rep_eq, ofInt_wrap]
  rw [shl_ofInt, hm]

theorem arith_shr (hw : 0 < w) (g : Bool) (a : BitVec w) {z : Int} (h1 : 0 ≤ z) (h2 : z < w) :
    Ir.Soft.arith (.int (tyOf g w)) .shr a.toNat ((tyOf g w).rep z) =
      .ok (if g then a.sshiftRight (z % (w : Int)).toNat else a >>> (z % (w : Int)).toNat).toNat := by
  have hm : (z % (w : Int)).toNat = z.toNat := by rw [Int.emod_eq_of_lt h1 h2]
  simp only [Ir.Soft.arith, Ir.Arith.run]
  rw [rep_eq, wrap_num hw, wrap_num hw, num_small hw g h1 h2, Ir.IT.amount, ite_eq_left ⟨h1, h2⟩]
  simp only [rep_eq]
  rw [shr_ofInt, hm]

end

def shiftOf (g : Bool) (left : Bool) : VecShift := if left then .shl else if g then .shrS else .shrU

theorem at_shift (s : Shape) (op : VecShift) (ρ : Nat → BitVec 128) (a : Term) (n : Nat) {i : Nat} (hi : i < s.count) :
    at_ s ((Term.shift s op a n).eval ρ) i = op.eval (at_ s (a.eval ρ) i) n := at_of s _ hi

theorem laneTy_int (g : Bool) (s : Shape) : laneTy g s = .int (tyOf g s.bits) := rfl

theorem laneTy_bits (g : Bool) (s : Shape) : 8 * (El.int (tyOf g s.bits)).bytes = s.bits := by
  rw [← laneTy_int, laneTy_bytes, s.octets]

section

variable {T : Ir.Types} {kr k kb : Ir.Key} {g : Bool} {s : Shape}

theorem shiftWrap_sound (left : Bool) (hk : Ir.Soft.shape T k = ⟨laneTy g s, s.count⟩) (hb : (Ir.Soft.shape T kb).n = 1)
    (a : BitVec 128) (z : Int) {n : Nat} (hn : n % s.bits = (z % (s.bits : Int)).toNat) :
    Ir.Soft.lane T (if left then .vecShlWrap else .vecShrWrap) [k, k, kb] [.bits (bytesOf a), .int z] =
      .ok (bytesOf ((Term.shift s (shiftOf g left) (.arg 0) n).eval (two a a))) := by
  rw [lane_shiftWrap (p := if left then .shlWrap else .shrWrap) (by cases left <;> simp) hk hk hb, ← laneTy_int, laneTy_bytes]
  refine congrArg _ (row_of s fun i hi => ?_)
  rw [cell_of s a hi, at_shift s _ _ _ _ hi, laneTy_int]
  cases left
  · simp only [Bool.false_eq_true, ite_false]
    rw [total_shr s.pos (bits_dvd s)]
    cases g <;> simp only [shiftOf, Bool.false_eq_true, ite_false, ite_true, VecShift.eval, hn] <;> rfl
  · simp only [ite_true]
    rw [total_shl s.pos (bits_dvd s)]
    simp only [shiftOf, ite_true, VecShift.eval, hn]; rfl

theorem shift_sound (left : Bool) (hk : Ir.Soft.shape T k = ⟨laneTy g s, s.count⟩) (hb : (Ir.Soft.shape T kb).n = 1)
    (a : BitVec 128) (z : Int) {n : Nat} (h1 : 0 ≤ z) (h2 : z < s.bits) (hn : n % s.bits = z.toNat) :
    Ir.Soft.lane T (if left then .vecShl else .vecShr) [k, k, kb] [.bits (bytesOf a), .int z] =
      .ok (bytesOf ((Term.shift s (shiftOf g left) (.arg 0) n).eval (two a a))) := by
  have hm : n % s.bits = (z % (s.bits : Int)).toNat := by rw [Int.emod_eq_of_lt h1 h2, hn]
  rw [lane_shift (p := if left then .shl else .shr) (by cases left <;> simp) hk hk hb _ _ h1 (by rw [laneTy_bits]; exact h2)
    (g := fun i => (at_ s ((Term.shift s (shiftOf g left) (.arg 0) n).eval (two a a)) i).toNat) fun i hi => by
      rw [← laneTy_int, laneTy_bytes, cell_of s a hi, at_shift s _ _ _ _ hi, laneTy_int]
      cases left
      · simp only [Bool.false_eq_true, ite_false]
        rw [arith_shr s.pos g _ h1 h2]
        cases g <;> simp only [shiftOf, Bool.false_eq_true, ite_false, ite_true, VecShift.eval, hm] <;> rfl
      · simp only [ite_true]
        rw [arith_shl s.pos g _ h1 h2]
        simp only [shiftOf, ite_true, VecShift.eval, hm]; rfl]
  rw [laneTy_bytes]
  exact congrArg _ (row_of s fun i _ => rfl)

theorem shift_trap (left : Bool) (hk : Ir.Soft.shape T k = ⟨laneTy g s, s.count⟩) (hb : (Ir.Soft.shape T kb).n = 1)
    (a : List UInt8) (z : Int) (h : ¬ (0 ≤ z ∧ z < s.bits)) :
    Ir.Soft.lane T (if left then .vecShl else .vecShr) [k, k, kb] [.bits a, .int z] = .error .overflow :=
  lane_shift_trap (by cases left <;> simp) hk hk hb (by cases s <;> decide) a z (by rw [laneTy_bits]; exact h)

end

end Wasm.VecIr
