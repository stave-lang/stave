import A64Run.FloatOps
import A64Run.FloatE

set_option autoImplicit false

namespace A64Run

open Arm64 (FpPrec fpPackFinite fpUnpackFinite fpClassify fpMul fpFromUnsigned fpExpNat fpFracNat fpSign natBitLen)

def enc (m : Nat) (e : Int) : BitVec 64 := BitVec.ofNat 64 (2 ^ 52 * (e + 1075).toNat + (m - 2 ^ 52))

theorem enc_bits {m : Nat} {e : Int} (h1 : 2 ^ 52 ≤ m) (h2 : m < 2 ^ 53) (h3 : -1074 ≤ e) (h4 : e ≤ 971) :
    (0#64 ||| BitVec.ofNat 64 ((((e + (52 : Nat) + 1023).toNat &&& 0x7ff) <<< 52) ||| (m &&& (2 ^ 52 - 1)))) = enc m e := by
  unfold enc
  rw [BitVec.zero_or, show (0x7ff : Nat) = 2 ^ 11 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftLeft_eq, Nat.mul_comm _ (2 ^ 52), ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by decide))]
  have h5 : (e + (52 : Nat) + 1023).toNat % 2 ^ 11 = (e + 1075).toNat := by omega
  have h6 : m % 2 ^ 52 = m - 2 ^ 52 := by omega
  rw [h5, h6]

theorem log2_of {n k : Nat} (h1 : 2 ^ k ≤ n) (h2 : n < 2 ^ (k + 1)) : n.log2 = k :=
  (Nat.log2_eq_iff (by have := Nat.two_pow_pos k; omega)).2 ⟨h1, h2⟩

theorem rm0 : (0#2).toNat = 0 := rfl

theorem pack_small {n k : Nat} {e : Int} (h1 : 2 ^ k ≤ n) (h2 : n < 2 ^ (k + 1)) (hk : k ≤ 52) (h3 : -900 ≤ e) (h4 : e ≤ 900) :
    (fpPackFinite .f64 false e n false 0#2 false).1 = enc (n * 2 ^ (52 - k)) (e - (52 - k : Nat)) := by
  have hn : n ≠ 0 := by have := Nat.two_pow_pos k; omega
  have hb : natBitLen n = k + 1 := by
    unfold natBitLen
    rw [log2_of h1 h2, ite_eq_right (by simpa using hn)]
  have m1 : 2 ^ 52 ≤ n * 2 ^ (52 - k) := by
    have := Nat.mul_le_mul_right (2 ^ (52 - k)) h1
    rwa [← Nat.pow_add, show k + (52 - k) = 52 by omega] at this
  have m2 : n * 2 ^ (52 - k) < 2 ^ 53 := by
    have := Nat.mul_lt_mul_of_pos_right h2 (Nat.two_pow_pos (52 - k))
    rwa [← Nat.pow_add, show k + 1 + (52 - k) = 53 by omega] at this
  have b2 : (n == 0) = false := by simpa using hn
  have b3 : (e + ((k + 1 : Nat) : Int) - 1 < -1022) = False := eq_false (by omega)
  have b4 : (((k + 1 : Nat) : Int) - ((52 + 1 : Nat) : Int) ≤ 0) = True := eq_true (by omega)
  have b5 : (-(((k + 1 : Nat) : Int) - ((52 + 1 : Nat) : Int))).toNat = 52 - k := by omega
  have b6 : (n * 2 ^ (52 - k) ≥ 1 <<< 52 <<< 1) = False := eq_false (by rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]; omega)
  have b7 : (e - ((52 - k : Nat) : Int) + ((52 : Nat) : Int) > 1023) = False := eq_false (by omega)
  have b8 : (n * 2 ^ (52 - k) < 1 <<< 52) = False := eq_false (by rw [Nat.shiftLeft_eq]; omega)
  unfold fpPackFinite
  simp only [hb, b2, b3, b4, b5, b6, b7, b8, rm0, FpPrec.fracBits, FpPrec.minNormalExp, FpPrec.maxNormalExp, FpPrec.bias, FpPrec.expFieldMaskNat,
    FpPrec.fracMaskNat, Bool.false_eq_true, ite_false, ite_true, decide_false, Bool.and_false, Bool.or_false, Bool.false_and, Nat.shiftLeft_eq n]
  exact enc_bits m1 m2 (by omega) (by omega)

theorem pack_wide {m : Nat} {e : Int} (h1 : 2 ^ 52 ≤ m) (h2 : m < 2 ^ 53) (h3 : -900 ≤ e) (h4 : e ≤ 900) :
    (fpPackFinite .f64 false e (m * 2 ^ 52) false 0#2 false).1 = enc m (e + 52) := by
  have hb : natBitLen (m * 2 ^ 52) = 105 := by
    unfold natBitLen
    rw [log2_of (k := 104) (by omega) (by omega), ite_eq_right (by simp only [beq_iff_eq]; omega)]
  have b2 : (m * 2 ^ 52 == 0) = false := by rw [beq_eq_false_iff_ne]; omega
  have b3 : (e + ((105 : Nat) : Int) - 1 < -1022) = False := eq_false (by omega)
  have b4 : (((105 : Nat) : Int) - ((52 + 1 : Nat) : Int) ≤ 0) = False := eq_false (by decide)
  have b5 : (((105 : Nat) : Int) - ((52 + 1 : Nat) : Int)).toNat = 52 := by decide
  have b6 : (m ≥ 1 <<< 52 <<< 1) = False := eq_false (by rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]; omega)
  have b7 : (e + ((52 : Nat) : Int) + ((52 : Nat) : Int) > 1023) = False := eq_false (by omega)
  have b8 : (m < 1 <<< 52) = False := eq_false (by rw [Nat.shiftLeft_eq]; omega)
  have c1 : (m * 2 ^ 52) >>> 52 = m := by rw [Nat.shiftRight_eq_div_pow]; omega
  have c2 : ((m * 2 ^ 52) >>> (52 - 1) &&& 1 != 0) = false := by
    rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, bne_eq_false_iff_eq]; omega
  have c3 : (m * 2 ^ 52 &&& 1 <<< (52 - 1) - 1 != 0) = false := by
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod, bne_eq_false_iff_eq]; omega
  have c4 : (52 > 105) = False := eq_false (by decide)
  have c5 : ((52 : Nat) == 1) = false := rfl
  unfold fpPackFinite
  simp only [hb, b2, b3, b4, b5, b6, b7, b8, c1, c2, c3, c4, c5, rm0, FpPrec.fracBits, FpPrec.minNormalExp, FpPrec.maxNormalExp, FpPrec.bias, FpPrec.expFieldMaskNat,
    FpPrec.fracMaskNat, Bool.false_eq_true, ite_false, decide_false, Bool.and_false, Bool.or_false, Bool.false_and]
  exact enc_bits h1 h2 (by omega) (by omega)

theorem enc_nat {m : Nat} {e : Int} (h2 : m < 2 ^ 53) (h4 : e ≤ 900) :
    (enc m e).toNat = 2 ^ 52 * (e + 1075).toNat + (m - 2 ^ 52) := by
  unfold enc
  rw [BitVec.toNat_ofNat]
  omega

theorem enc_exp {m : Nat} {e : Int} (h2 : m < 2 ^ 53) (h4 : e ≤ 900) : fpExpNat .f64 (enc m e) = (e + 1075).toNat := by
  show (enc m e).toNat >>> 52 &&& (2 ^ 11 - 1) = _
  rw [enc_nat h2 h4, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem enc_frac {m : Nat} {e : Int} (h2 : m < 2 ^ 53) (h4 : e ≤ 900) : fpFracNat .f64 (enc m e) = m - 2 ^ 52 := by
  show (enc m e).toNat &&& (2 ^ 52 - 1) = _
  rw [enc_nat h2 h4, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem enc_sign {m : Nat} {e : Int} (h2 : m < 2 ^ 53) (h4 : e ≤ 900) : fpSign .f64 (enc m e) = false := by
  have h : (enc m e).getLsbD 63 = false := by
    rw [← BitVec.testBit_toNat, enc_nat h2 h4]
    refine Nat.testBit_lt_two_pow ?_
    omega
  show (enc m e &&& BitVec.twoPow 64 63 != 0#64) = false
  rw [BitVec.and_twoPow, h]
  rfl

theorem enc_class {m : Nat} {e : Int} (h2 : m < 2 ^ 53) (h3 : -900 ≤ e) (h4 : e ≤ 900) : fpClassify .f64 (enc m e) = .normal := by
  unfold fpClassify
  have c1 : ((e + 1075).toNat == 0) = false := by rw [beq_eq_false_iff_ne]; omega
  have c2 : ((e + 1075).toNat == 0x7ff) = false := by rw [beq_eq_false_iff_ne]; omega
  simp only [enc_exp h2 h4, c1, FpPrec.maxExpField, c2, Bool.false_eq_true, ite_false]

theorem enc_unpack {m : Nat} {e : Int} (h1 : 2 ^ 52 ≤ m) (h2 : m < 2 ^ 53) (h3 : -900 ≤ e) (h4 : e ≤ 900) :
    fpUnpackFinite .f64 (enc m e) = (false, e, m) := by
  unfold fpUnpackFinite
  have c1 : ((e + 1075).toNat == 0) = false := by rw [beq_eq_false_iff_ne]; omega
  have c2 : (((e + 1075).toNat : Nat) : Int) - 1023 - ((52 : Nat) : Int) = e := by omega
  have c3 : 1 <<< 52 ||| (m - 2 ^ 52) = m := by
    rw [Nat.shiftLeft_eq, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega)]
    omega
  simp only [enc_exp h2 h4, enc_frac h2 h4, enc_sign h2 h4, c1, FpPrec.bias, FpPrec.fracBits, c2, c3, Bool.false_eq_true, ite_false]

theorem mul_normal {a b : BitVec 64} {ea eb : Int} {ma mb : Nat} (k1 : fpClassify .f64 a = .normal) (k2 : fpClassify .f64 b = .normal)
    (u1 : fpUnpackFinite .f64 a = (false, ea, ma)) (u2 : fpUnpackFinite .f64 b = (false, eb, mb))
    (s1 : fpSign .f64 a = false) (s2 : fpSign .f64 b = false) :
    (fpMul .f64 false a b 0#2 false).1 = (fpPackFinite .f64 false (ea + eb) (ma * mb) false 0#2 false).1 := by
  unfold fpMul
  simp only [Arm64.fpFlushInput, Arm64.fpIsInf, Arm64.fpIsZero, k1, k2, u1, u2, s1, s2, Bool.false_and, Bool.or_false, Bool.and_false, Bool.false_eq_true, ite_false,
    show (Arm64.FpClass.normal == .qnan) = false from rfl, show (Arm64.FpClass.normal == .snan) = false from rfl, bne_self_eq_false]

theorem mul_zero {b : BitVec 64} (k2 : fpClassify .f64 b = .normal) (s2 : fpSign .f64 b = false) :
    (fpMul .f64 false 0#64 b 0#2 false).1 = 0#64 := by
  have k1 : fpClassify .f64 0#64 = .posZero := by decide
  have s1 : fpSign .f64 0#64 = false := by decide
  unfold fpMul
  simp only [Arm64.fpFlushInput, Arm64.fpIsInf, Arm64.fpIsZero, k1, k2, s1, s2, Bool.false_and, Bool.or_false, Bool.and_false, Bool.false_eq_true, ite_false,
    show (Arm64.FpClass.normal == .qnan) = false from rfl, show (Arm64.FpClass.normal == .snan) = false from rfl,
    show (Arm64.FpClass.posZero == .qnan) = false from rfl, show (Arm64.FpClass.posZero == .snan) = false from rfl, bne_self_eq_false, ite_true]
  rfl

theorem mul_enc {m p : Nat} {e f : Int} (h1 : 2 ^ 52 ≤ m) (h2 : m < 2 ^ 53) (h3 : -400 ≤ e) (h4 : e ≤ 400) (h5 : -400 ≤ f) (h6 : f ≤ 400)
    (hp : p = 2 ^ 52) : (fpMul .f64 false (enc m e) (enc p f) 0#2 false).1 = enc m (e + f + 52) := by
  rw [mul_normal (enc_class h2 (by omega) (by omega)) (enc_class (by omega) (by omega) (by omega)) (enc_unpack h1 h2 (by omega) (by omega))
    (enc_unpack (by omega) (by omega) (by omega) (by omega)) (enc_sign h2 (by omega)) (enc_sign (by omega) (by omega)), hp]
  exact pack_wide h1 h2 (by omega) (by omega)

theorem scale_enc {k : Nat} (hk : k ≤ 64) : BitVec.ofNat 64 (scaleLit k) = enc (2 ^ 52) (-(k : Int) - 52) := by
  unfold enc scaleLit
  rw [show (-(k : Int) - 52 + 1075).toNat = 1023 - k by omega, Nat.sub_self, Nat.add_zero, Nat.mul_comm]

theorem fix_ok {k : Nat} (hk : k ≤ 64) (a : BitVec 32) : fixD k a = fmul64 (f64_of_u32 a) (BitVec.ofNat 64 (scaleLit k)) := by
  rw [scale_enc hk]
  unfold fmul64 f64_of_u32 fixD fpFromUnsigned
  by_cases h0 : a.toNat = 0
  · rw [ite_eq_left (beq_iff_eq.2 h0), ite_eq_left (beq_iff_eq.2 h0)]
    exact (mul_zero (enc_class (by omega) (by omega) (by omega)) (enc_sign (by omega) (by omega))).symm
  · rw [ite_eq_right (by rw [beq_iff_eq]; exact h0), ite_eq_right (by rw [beq_iff_eq]; exact h0)]
    have ha := a.isLt
    have l1 := Nat.log2_self_le h0
    have l2 : a.toNat < 2 ^ (a.toNat.log2 + 1) := Nat.lt_log2_self
    have l3 : a.toNat.log2 < 32 := (Nat.log2_lt h0).2 ha
    have m1 : 2 ^ 52 ≤ a.toNat * 2 ^ (52 - a.toNat.log2) := by
      have := Nat.mul_le_mul_right (2 ^ (52 - a.toNat.log2)) l1
      rwa [← Nat.pow_add, show a.toNat.log2 + (52 - a.toNat.log2) = 52 by omega] at this
    have m2 : a.toNat * 2 ^ (52 - a.toNat.log2) < 2 ^ 53 := by
      have := Nat.mul_lt_mul_of_pos_right l2 (Nat.two_pow_pos (52 - a.toNat.log2))
      rwa [← Nat.pow_add, show a.toNat.log2 + 1 + (52 - a.toNat.log2) = 53 by omega] at this
    rw [pack_small l1 l2 (by omega) (by omega) (by omega), pack_small l1 l2 (by omega) (by omega) (by omega),
      mul_enc m1 m2 (by omega) (by omega) (by omega) (by omega) rfl]
    congr 1
    omega

end A64Run
