import Wasm.VecCells
import Wasm.VecPair

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes
open Ir (LaneOp)
open Ir.Soft (El)

theorem byte_bit (s : Shape) (v : BitVec 128) (i k : Nat) (hk : k < s.bits) :
    (at_ s v i).getLsbD k = (at_ .b8 v (i * s.bytes + k / 8)).getLsbD (k % 8) := by
  rw [at_bit, at_bit]
  have h8 : k % 8 < 8 := Nat.mod_lt _ (by decide)
  have e : (i * s.bytes + k / 8) * Shape.b8.bits + k % 8 = i * s.bits + k := by
    show (i * s.bytes + k / 8) * 8 + k % 8 = _
    rw [s.octets, Nat.add_mul, show i * (8 * s.bytes) = i * s.bytes * 8 by rw [Nat.mul_comm 8, Nat.mul_assoc]]
    omega
  rw [e, show decide (k % 8 < Shape.b8.bits) = true from decide_eq_true h8, decide_eq_true hk]

def groups (s : Shape) (ls L : List Nat) : Bool :=
  (List.range s.count).all fun i => decide (L.getD i 0 < 2 * s.count) &&
    (List.range s.bytes).all fun k => ls.getD (i * s.bytes + k) 0 == L.getD i 0 * s.bytes + k

theorem at_shuffled {s : Shape} {ls L : List Nat} (h : groups s ls L = true) (a b : BitVec 128) {i : Nat} (hi : i < s.count) :
    at_ s (Vec.shuffled ls a b) i = if L.getD i 0 < s.count then at_ s a (L.getD i 0) else at_ s b (L.getD i 0 - s.count) := by
  have hg := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  rw [Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨h1, h2⟩ := hg
  generalize L.getD i 0 = l at *
  have hb : 0 < s.bytes := by cases s <;> decide
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hq : k / 8 < s.bytes := by rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm, ← s.octets]; exact hk
  have h3 := List.all_eq_true.mp h2 (k / 8) (List.mem_range.mpr hq)
  rw [beq_iff_eq] at h3
  have hs : i * s.bytes + k / 8 < Shape.b8.count := by
    have h4 : i * s.bytes + s.bytes ≤ s.count * s.bytes := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
    have := s.span
    show _ < 16
    omega
  have h5 : l * s.bytes + s.bytes ≤ s.count * s.bytes ↔ l < s.count := by
    rw [← Nat.succ_mul]
    exact ⟨fun h => Nat.le_of_mul_le_mul_right h hb, fun h => Nat.mul_le_mul_right _ h⟩
  have h6 := s.span
  rw [byte_bit s _ i k hk, Vec.shuffled, at_of .b8 _ hs, h3]
  split
  · rename_i hc
    have hl : l < s.count := by
      rcases Nat.lt_or_ge l s.count with h | h
      · exact h
      · have := Nat.mul_le_mul_right s.bytes h; omega
    rw [ite_eq_left hl, byte_bit s a l k hk]
  · rename_i hc
    have hl : ¬ l < s.count := fun h => hc (by have := h5.mpr h; omega)
    have h7 : l * s.bytes + k / 8 - 16 = (l - s.count) * s.bytes + k / 8 := by
      have := Nat.mul_le_mul_right s.bytes (Nat.le_of_not_lt hl)
      rw [Nat.sub_mul]; omega
    rw [ite_eq_right hl, h7, byte_bit s b _ k hk]

theorem wide_bits {s : Shape} (hs : s ≠ .b64) : s.wide.bits = s.bits + s.bits := by cases s <;> first | rfl | exact absurd rfl hs
theorem wide_count {s : Shape} (hs : s ≠ .b64) : s.count = s.wide.count + s.wide.count := by cases s <;> first | rfl | exact absurd rfl hs

theorem at_even {s : Shape} (hs : s ≠ .b64) (v : BitVec 128) (i : Nat) : at_ s v (2 * i) = (at_ s.wide v i).setWidth s.bits := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hw := wide_bits hs
  rw [BitVec.getLsbD_setWidth, at_bit, at_bit, hw, show 2 * i * s.bits = i * (s.bits + s.bits) by
    rw [← Nat.two_mul, Nat.mul_left_comm i 2, Nat.mul_assoc]]
  simp [hk, show k < s.bits + s.bits by omega]

theorem at_odd {s : Shape} (hs : s ≠ .b64) (v : BitVec 128) (i : Nat) :
    at_ s v (2 * i + 1) = (at_ s.wide v i >>> s.bits).setWidth s.bits := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hw := wide_bits hs
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, at_bit, at_bit, hw,
    show (2 * i + 1) * s.bits + k = i * (s.bits + s.bits) + (s.bits + k) by
      rw [← Nat.two_mul, Nat.mul_left_comm i 2, Nat.add_mul, Nat.mul_assoc]; omega]
  simp [hk]

theorem ext_ofInt {w : Nat} (g : Bool) (u : Nat) (a : BitVec w) (h : g = true ∨ w ≤ u) : Vec.ext g u a = BitVec.ofInt u (num g a) := by
  cases g
  · simp only [Vec.ext, num, Bool.false_eq_true, ite_false, ofInt_nat]
    apply BitVec.eq_of_toNat_eq
    simp
  · simp only [Vec.ext, num, ite_true]
    rfl

theorem low_ofInt {w u : Nat} (h : w ≤ u) (z : Int) : (BitVec.ofInt u z).setWidth w = BitVec.ofInt w z := by
  apply BitVec.eq_of_toNat_eq
  have h1 : ((2 ^ w : Nat) : Int) ∣ ((2 ^ u : Nat) : Int) := by exact_mod_cast Nat.pow_dvd_pow 2 h
  have h2 : (0 : Int) < (2 ^ u : Nat) := by exact_mod_cast Nat.two_pow_pos u
  have h3 : (0 : Int) < (2 ^ w : Nat) := by exact_mod_cast Nat.two_pow_pos w
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
    Int.emod_emod_of_dvd _ h1]

theorem high_ofInt {w : Nat} (z : Int) : ((BitVec.ofInt (w + w) z) >>> w).setWidth w = BitVec.ofInt w (z / 2 ^ w) := by
  apply BitVec.eq_of_toNat_eq
  have h3 : (0 : Int) < (2 ^ w : Nat) := by exact_mod_cast Nat.two_pow_pos w
  have hc : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by norm_cast
  have h2 : ((2 ^ (w + w) : Nat) : Int) = (2 ^ w : Nat) * (2 ^ w : Nat) := by rw [Nat.pow_add]; norm_cast
  have h4 : (0 : Int) < (2 ^ (w + w) : Nat) := by exact_mod_cast Nat.two_pow_pos (w + w)
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofInt, BitVec.toNat_ofInt, Nat.shiftRight_eq_div_pow, ← hc]
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod, Int.natCast_ediv, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), h2]
  generalize ((2 ^ w : Nat) : Int) = M at *
  have e := Int.emod_add_mul_ediv z (M * M)
  generalize hr : z % (M * M) = r at *
  rw [← e, show r + M * M * (z / (M * M)) = r + M * (z / (M * M)) * M by ac_rfl]
  rw [Int.add_mul_ediv_right _ _ (by omega), Int.add_mul_emod_self_left]

end Wasm.VecIr
