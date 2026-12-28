import Wasm.VecExec

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes

theorem bytes_len (n : Nat) : ∀ z, (Ir.bytes n z).length = n := by
  induction n with
  | zero => intro z; rfl
  | succ n ih => intro z; simp [Ir.bytes, ih]

theorem bytes_mod (n : Nat) : ∀ z, Ir.bytes n (z % 256 ^ n) = Ir.bytes n z := by
  induction n with
  | zero => intro z; rfl
  | succ n ih =>
    intro z
    simp only [Ir.bytes]
    have h1 : z % 256 ^ (n + 1) % 256 = z % 256 := by
      rw [Nat.pow_succ]; exact Nat.mod_mul_left_mod _ _ _
    have h2 : z % 256 ^ (n + 1) / 256 = z / 256 % 256 ^ n := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul_right_div_self]
    rw [h2, ih]
    congr 1
    apply UInt8.toNat_inj.mp
    simpa using h1

theorem bytes_congr (n : Nat) {x y : Nat} (h : x % 256 ^ n = y % 256 ^ n) : Ir.bytes n x = Ir.bytes n y := by
  rw [← bytes_mod n x, h, bytes_mod]

theorem bytes_add (m : Nat) : ∀ (n z : Nat), Ir.bytes (m + n) z = Ir.bytes m z ++ Ir.bytes n (z / 256 ^ m) := by
  induction m with
  | zero => intro n z; simp [Ir.bytes]
  | succ m ih =>
    intro n z
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp only [Ir.bytes, ih, List.cons_append]
    rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 256]

theorem nat_bytes (n : Nat) : ∀ z, Ir.nat (Ir.bytes n z) = z % 256 ^ n := by
  induction n with
  | zero => intro z; simp [Ir.nat, Ir.bytes, Nat.mod_one]
  | succ n ih =>
    intro z
    have h : Ir.nat (Ir.bytes (n + 1) z) = (UInt8.ofNat z).toNat + 256 * Ir.nat (Ir.bytes n (z / 256)) := rfl
    rw [h, ih, Nat.pow_succ, Nat.mul_comm (256 ^ n), Nat.mod_mul]
    simp

theorem bytes_part {n j b z : Nat} (h : j + b ≤ n) : ((Ir.bytes n z).drop j).take b = Ir.bytes b (z / 256 ^ j) := by
  obtain ⟨r, rfl⟩ : ∃ r, n = j + (b + r) := ⟨n - j - b, by omega⟩
  rw [bytes_add, bytes_add]
  rw [show List.drop j (Ir.bytes j z ++ (Ir.bytes b (z / 256 ^ j) ++ Ir.bytes r (z / 256 ^ j / 256 ^ b))) =
    Ir.bytes b (z / 256 ^ j) ++ Ir.bytes r (z / 256 ^ j / 256 ^ b) from by
      rw [List.drop_append_of_le_length (by rw [bytes_len]; exact Nat.le_refl _), List.drop_of_length_le (by rw [bytes_len]; exact Nat.le_refl _), List.nil_append]]
  rw [List.take_append_of_le_length (by rw [bytes_len]; exact Nat.le_refl _), List.take_of_length_le (by rw [bytes_len]; exact Nat.le_refl _)]

theorem pow8 (b : Nat) : 256 ^ b = 2 ^ (8 * b) := by rw [Nat.pow_mul]

def bytesOf (v : BitVec 128) : List UInt8 := Ir.bytes 16 v.toNat

theorem bytesOf_len (v : BitVec 128) : (bytesOf v).length = 16 := bytes_len _ _

theorem ofNat_nat (v : BitVec 128) : BitVec.ofNat 128 (Ir.nat (bytesOf v)) = v := by
  unfold bytesOf
  rw [nat_bytes, pow8, Nat.mod_eq_of_lt v.isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem bytesOf_inj {a b : BitVec 128} (h : bytesOf a = bytesOf b) : a = b := by
  rw [← ofNat_nat a, h, ofNat_nat]

theorem get_nat (w : Nat) (v : BitVec 128) (i : Nat) : (Lanes.get w v i).toNat = v.toNat / 2 ^ (i * w) % 2 ^ w := by
  simp [Lanes.get, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

theorem lane_part (s : Shape) (v : BitVec 128) {i : Nat} (hi : i < s.count) :
    ((bytesOf v).drop (i * s.bytes)).take s.bytes = Ir.bytes s.bytes (at_ s v i).toNat := by
  have hs : i * s.bytes + s.bytes ≤ 16 := by
    rw [← Nat.succ_mul, ← s.span]; exact Nat.mul_le_mul_right _ hi
  unfold bytesOf
  rw [bytes_part hs]
  apply bytes_congr
  unfold at_
  rw [get_nat, pow8, pow8, s.octets, show i * (8 * s.bytes) = 8 * (i * s.bytes) by rw [Nat.mul_left_comm], Nat.mod_mod]

theorem gen_lt (w : Nat) (f : Nat → BitVec w) (n : Nat) (h : n * w ≤ 128) : (gen w f n).toNat < 2 ^ (n * w) := by
  induction n with
  | zero => simp [gen]
  | succ n ih =>
    have hs : (n + 1) * w = n * w + w := Nat.succ_mul n w
    simp only [gen, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth]
    apply Nat.or_lt_two_pow
    · exact Nat.lt_of_lt_of_le (ih (by omega)) (Nat.pow_le_pow_right (by decide) (by omega))
    · refine Nat.lt_of_le_of_lt (Nat.mod_le _ _) ?_
      rw [Nat.shiftLeft_eq, hs, Nat.pow_add, Nat.mul_comm (2 ^ (n * w))]
      exact Nat.mul_lt_mul_of_pos_right (Nat.lt_of_le_of_lt (Nat.mod_le _ _) (f n).isLt) (Nat.two_pow_pos _)

theorem gen_succ (w : Nat) (f : Nat → BitVec w) (n : Nat) (h : (n + 1) * w ≤ 128) :
    (gen w f (n + 1)).toNat = (gen w f n).toNat + 2 ^ (n * w) * (f n).toNat := by
  have hs : (n + 1) * w = n * w + w := Nat.succ_mul n w
  have hl := gen_lt w f n (by omega)
  have h1 : (f n).toNat < 2 ^ 128 := Nat.lt_of_lt_of_le (f n).isLt (Nat.pow_le_pow_right (by decide) (by omega))
  have h2 : (f n).toNat * 2 ^ (n * w) < 2 ^ 128 := by
    refine Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (f n).isLt (Nat.two_pow_pos _)) ?_
    rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  simp only [gen, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt h1, Nat.shiftLeft_eq, Nat.mod_eq_of_lt h2, Nat.or_comm, Nat.mul_comm (f n).toNat, ← Nat.two_pow_add_eq_or_of_lt hl,
    Nat.add_comm]

theorem bytes_gen (b : Nat) (f : Nat → BitVec (8 * b)) : ∀ n, n * (8 * b) ≤ 128 →
    Ir.bytes (n * b) (gen (8 * b) f n).toNat = (List.range n).flatMap fun i => Ir.bytes b (f i).toNat := by
  intro n
  induction n with
  | zero => intro _; simp [Ir.bytes]
  | succ n ih =>
    intro h
    have hs : (n + 1) * (8 * b) = n * (8 * b) + 8 * b := Nat.succ_mul _ _
    have hp : 256 ^ (n * b) = 2 ^ (n * (8 * b)) := by rw [pow8]; congr 1; rw [Nat.mul_left_comm]
    have hl := gen_lt (8 * b) f n (by omega)
    rw [Nat.succ_mul, bytes_add, List.range_succ, List.flatMap_append, ← ih (by omega), gen_succ _ _ _ h]
    congr 1
    · apply bytes_congr
      rw [hp, Nat.add_mul_mod_self_left]
    · rw [hp, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hl, Nat.zero_add]
      simp

theorem bytesOf_of (s : Shape) (f : Nat → BitVec s.bits) :
    bytesOf (of s f) = (List.range s.count).flatMap fun i => Ir.bytes s.bytes (f i).toNat := by
  cases s
  · exact bytes_gen 1 f 16 (by decide)
  · exact bytes_gen 2 f 8 (by decide)
  · exact bytes_gen 4 f 4 (by decide)
  · exact bytes_gen 8 f 2 (by decide)

end Wasm.VecIr
