import IrCode.Eval

set_option autoImplicit false

namespace Ir.Code

open Lean

def u8 (x : UInt8) : Val := .int (x.toNat : Int)
def u16 (x : UInt16) : Val := .int (x.toNat : Int)
def u32 (x : UInt32) : Val := .int (x.toNat : Int)
abbrev u64 (x : UInt64) : Val := word x
def i8 (x : Int8) : Val := .int x.toInt
def i16 (x : Int16) : Val := .int x.toInt
def i32 (x : Int32) : Val := .int x.toInt
def i64 (x : Int64) : Val := .int x.toInt

theorem val16 (z : Int) : Key.val (.int false .w16) z = .int z := rfl
theorem valI8 (z : Int) : Key.val (.int true .w8) z = .int z := rfl
theorem valI16 (z : Int) : Key.val (.int true .w16) z = .int z := rfl
theorem valI32 (z : Int) : Key.val (.int true .w32) z = .int z := rfl
theorem valI64 (z : Int) : Key.val (.int true .w64) z = .int z := rfl
theorem valISize (z : Int) : Key.val (.int true .size) z = .int z := rfl

theorem fits_u8 (x : UInt8) : (IT.mk false 8).fits (x.toNat : Int) = true := by
  have := x.toNat_lt
  simp [IT.fits, IT.lo, IT.hi]
  omega

theorem fits_u16 (x : UInt16) : (IT.mk false 16).fits (x.toNat : Int) = true := by
  have := x.toNat_lt
  simp [IT.fits, IT.lo, IT.hi]
  omega

theorem fits_u32 (x : UInt32) : (IT.mk false 32).fits (x.toNat : Int) = true := by
  have := x.toNat_lt
  simp [IT.fits, IT.lo, IT.hi]
  omega

theorem fits_i8 (x : Int8) : (IT.mk true 8).fits x.toInt = true := by
  have h := x.toBitVec.isLt
  simp only [IT.fits, IT.lo, IT.hi, ite_true, Bool.and_eq_true, decide_eq_true_eq]
  change -(2 ^ (8 - 1)) ≤ x.toBitVec.toInt ∧ x.toBitVec.toInt ≤ 2 ^ (8 - 1) - 1
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [Nat.reduceSub, Nat.reducePow, Int.reducePow] at h ⊢
  split <;> omega

theorem fits_i16 (x : Int16) : (IT.mk true 16).fits x.toInt = true := by
  have h := x.toBitVec.isLt
  simp only [IT.fits, IT.lo, IT.hi, ite_true, Bool.and_eq_true, decide_eq_true_eq]
  change -(2 ^ (16 - 1)) ≤ x.toBitVec.toInt ∧ x.toBitVec.toInt ≤ 2 ^ (16 - 1) - 1
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [Nat.reduceSub, Nat.reducePow, Int.reducePow] at h ⊢
  split <;> omega

theorem fits_i32 (x : Int32) : (IT.mk true 32).fits x.toInt = true := by
  have h := x.toBitVec.isLt
  simp only [IT.fits, IT.lo, IT.hi, ite_true, Bool.and_eq_true, decide_eq_true_eq]
  change -(2 ^ (32 - 1)) ≤ x.toBitVec.toInt ∧ x.toBitVec.toInt ≤ 2 ^ (32 - 1) - 1
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [Nat.reduceSub, Nat.reducePow, Int.reducePow] at h ⊢
  split <;> omega

theorem fits_i64 (x : Int64) : (IT.mk true 64).fits x.toInt = true := by
  have h := x.toBitVec.isLt
  simp only [IT.fits, IT.lo, IT.hi, ite_true, Bool.and_eq_true, decide_eq_true_eq]
  change -(2 ^ (64 - 1)) ≤ x.toBitVec.toInt ∧ x.toBitVec.toInt ≤ 2 ^ (64 - 1) - 1
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [Nat.reduceSub, Nat.reducePow, Int.reducePow] at h ⊢
  split <;> omega

theorem wrap8 (z : Int) (n : UInt8) (h : (n.toNat : Int) = z % 2 ^ 8) : (IT.mk false 8).wrap z = n.toNat := by
  unfold IT.wrap IT.rep
  simp only [Bool.false_eq_true, false_and, ite_false, Nat.reducePow]
  omega

theorem wrap16 (z : Int) (n : UInt16) (h : (n.toNat : Int) = z % 2 ^ 16) : (IT.mk false 16).wrap z = n.toNat := by
  unfold IT.wrap IT.rep
  simp only [Bool.false_eq_true, false_and, ite_false, Nat.reducePow]
  omega

theorem wrap32 (z : Int) (n : UInt32) (h : (n.toNat : Int) = z % 2 ^ 32) : (IT.mk false 32).wrap z = n.toNat := by
  unfold IT.wrap IT.rep
  simp only [Bool.false_eq_true, false_and, ite_false, Nat.reducePow]
  omega

theorem wrap_cast_unsigned {n : Nat} (z : Int) (h : 0 ≤ z ∧ z < 2 ^ n) :
    (IT.mk false n).wrap ((IT.mk true n).wrap z) = z := by
  unfold IT.wrap IT.rep
  have hmod : z % (2 ^ n : Nat) = z := Int.emod_eq_of_lt h.1 h.2
  simp only [Bool.false_eq_true, false_and, ite_false, true_and, hmod]
  by_cases hs : 2 ^ (n - 1) ≤ z.toNat
  · rw [ite_eq_left hs]
    have hsub : ((z.toNat : Int) - (2 ^ n : Nat)) % (2 ^ n : Nat) = z := by
      have : (z.toNat : Int) - (2 ^ n : Nat) = z + (-1) * (2 ^ n : Nat) := by omega
      rw [this, Int.add_mul_emod_self_right, hmod]
    rw [hsub]
    omega
  · rw [ite_eq_right hs]
    have hzt : (z.toNat : Int) = z := by omega
    rw [hzt, hmod]
    omega

private theorem wrapU_bv (n : Nat) (z : Int) :
    (IT.mk false n).wrap z = ((BitVec.ofInt n z).toNat : Int) := by
  unfold IT.wrap IT.rep
  simp only [Bool.false_eq_true, false_and, ite_false, BitVec.toNat_ofInt]

private theorem repU_bv {n : Nat} (v : BitVec n) :
    (IT.mk false n).rep (v.toNat : Int) = v.toNat := by
  unfold IT.rep
  have h := v.isLt
  dsimp only
  rw [← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt h]

private theorem bv_ofInt_toNat {n : Nat} (v : BitVec n) : BitVec.ofInt n (v.toNat : Int) = v := by
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem bv_ofNat_toNat {n : Nat} (v : BitVec n) : BitVec.ofNat n v.toNat = v := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem wrap_add_bv {n : Nat} (a b : BitVec n) :
    (IT.mk false n).wrap ((a.toNat : Int) + (b.toNat : Int)) = ((a + b).toNat : Int) := by
  rw [wrapU_bv, BitVec.ofInt_add, bv_ofInt_toNat, bv_ofInt_toNat]

private theorem wrap_sub_bv {n : Nat} (a b : BitVec n) :
    (IT.mk false n).wrap ((a.toNat : Int) - (b.toNat : Int)) = ((a - b).toNat : Int) := by
  rw [wrapU_bv, Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, bv_ofInt_toNat, bv_ofInt_toNat,
    BitVec.sub_eq_add_neg]

private theorem wrap_mul_bv {n : Nat} (a b : BitVec n) :
    (IT.mk false n).wrap ((a.toNat : Int) * (b.toNat : Int)) = ((a * b).toNat : Int) := by
  rw [wrapU_bv, BitVec.ofInt_mul, bv_ofInt_toNat, bv_ofInt_toNat]

private theorem wrap_and_bv {n : Nat} (a b : BitVec n) :
    (IT.mk false n).wrap (Nat.land ((IT.mk false n).rep a.toNat) ((IT.mk false n).rep b.toNat) : Nat) =
      ((a &&& b).toNat : Int) := by
  rw [repU_bv, repU_bv, wrapU_bv, BitVec.ofInt_natCast]
  exact congrArg (fun v : BitVec n => (v.toNat : Int)) (bv_ofNat_toNat (a &&& b))

private theorem wrap_or_bv {n : Nat} (a b : BitVec n) :
    (IT.mk false n).wrap (Nat.lor ((IT.mk false n).rep a.toNat) ((IT.mk false n).rep b.toNat) : Nat) =
      ((a ||| b).toNat : Int) := by
  rw [repU_bv, repU_bv, wrapU_bv, BitVec.ofInt_natCast]
  exact congrArg (fun v : BitVec n => (v.toNat : Int)) (bv_ofNat_toNat (a ||| b))

private theorem wrap_xor_bv {n : Nat} (a b : BitVec n) :
    (IT.mk false n).wrap (Nat.xor ((IT.mk false n).rep a.toNat) ((IT.mk false n).rep b.toNat) : Nat) =
      ((a ^^^ b).toNat : Int) := by
  rw [repU_bv, repU_bv, wrapU_bv, BitVec.ofInt_natCast]
  exact congrArg (fun v : BitVec n => (v.toNat : Int)) (bv_ofNat_toNat (a ^^^ b))

private theorem wrap_not_bv {n : Nat} (a : BitVec n) :
    (IT.mk false n).wrap (2 ^ n - 1 - ((IT.mk false n).rep a.toNat : Int)) = ((~~~a).toNat : Int) := by
  rw [repU_bv]
  have h := a.isLt
  have e : (2 ^ n - 1 - (a.toNat : Int)) = ((2 ^ n - 1 - a.toNat : Nat) : Int) := by
    have : ((2 ^ n : Nat) : Int) = (2 : Int) ^ n := by simp
    omega
  rw [e, wrapU_bv, BitVec.ofInt_natCast, ← BitVec.toNat_not, bv_ofNat_toNat]

private theorem bv_toInt_inj {n : Nat} {a b : BitVec n} (h : a.toInt = b.toInt) : a = b := by
  apply BitVec.toNat_inj.mp
  have ha := a.isLt
  have hb := b.isLt
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond] at h
  split at h <;> split at h <;> omega

private theorem amount32 (k : Nat) (h : k < 32) : (IT.mk false 32).amount (k : Int) = some k := by
  unfold IT.amount
  rw [ite_eq_left ⟨by omega, by dsimp only; omega⟩, Int.toNat_natCast]

private theorem not_amount32 (k : Nat) (h : ¬ k < 32) : (IT.mk false 32).amount (k : Int) = none := by
  unfold IT.amount
  exact ite_eq_right fun e => h (by have := e.2; dsimp only at this; omega)

section
variable {T : Types} {t u : Ty} {m : Mem}

theorem run_gt_int (h : T.key t = .bool) (a b : Int) :
    Total.run T t u .gt (.int a) (.int b) = .bool (decide (b < a)) := by
  show (T.key t).val (if b < a then 1 else 0) = _
  rw [h]
  by_cases k : b < a
  · rw [ite_eq_left k, decide_eq_true k]; rfl
  · rw [ite_eq_right k, decide_eq_false k]; rfl

theorem run_le_int (h : T.key t = .bool) (a b : Int) :
    Total.run T t u .le (.int a) (.int b) = .bool (decide (a ≤ b)) := by
  show (T.key t).val (if a ≤ b then 1 else 0) = _
  rw [h]
  by_cases k : a ≤ b
  · rw [ite_eq_left k, decide_eq_true k]; rfl
  · rw [ite_eq_right k, decide_eq_false k]; rfl

theorem run_lt_u32 {x y : UInt32} (h : T.key t = .bool) :
    Total.run T t u .lt (u32 x) (u32 y) = .bool (decide (x < y)) := by
  rw [u32, u32, run_lt_int h]
  have hxy : x < y ↔ (x.toNat : Int) < (y.toNat : Int) := by
    rw [UInt32.lt_iff_toNat_lt]; omega
  by_cases k : x < y
  · rw [decide_eq_true (hxy.mp k), decide_eq_true k]
  · rw [decide_eq_false (mt hxy.mpr k), decide_eq_false k]

theorem run_le_u32 {x y : UInt32} (h : T.key t = .bool) :
    Total.run T t u .le (u32 x) (u32 y) = .bool (decide (x ≤ y)) := by
  rw [u32, u32, run_le_int h]
  have hxy : x ≤ y ↔ (x.toNat : Int) ≤ (y.toNat : Int) := by
    rw [UInt32.le_iff_toNat_le]; omega
  by_cases k : x ≤ y
  · rw [decide_eq_true (hxy.mp k), decide_eq_true k]
  · rw [decide_eq_false (mt hxy.mpr k), decide_eq_false k]

theorem run_gt_u32 {x y : UInt32} (h : T.key t = .bool) :
    Total.run T t u .gt (u32 x) (u32 y) = .bool (decide (y < x)) := by
  rw [u32, u32, run_gt_int h]
  have hyx : y < x ↔ (y.toNat : Int) < (x.toNat : Int) := by
    rw [UInt32.lt_iff_toNat_lt]; omega
  by_cases k : y < x
  · rw [decide_eq_true (hyx.mp k), decide_eq_true k]
  · rw [decide_eq_false (mt hyx.mpr k), decide_eq_false k]

theorem run_ge_u32 {x y : UInt32} (h : T.key t = .bool) :
    Total.run T t u .ge (u32 x) (u32 y) = .bool (decide (y ≤ x)) := by
  rw [u32, u32, run_ge_int h]
  have hyx : y ≤ x ↔ (y.toNat : Int) ≤ (x.toNat : Int) := by
    rw [UInt32.le_iff_toNat_le]; omega
  by_cases k : y ≤ x
  · rw [decide_eq_true (hyx.mp k), decide_eq_true k]
  · rw [decide_eq_false (mt hyx.mpr k), decide_eq_false k]

theorem run_le_u64 {x y : UInt64} (h : T.key t = .bool) :
    Total.run T t u .le (word x) (word y) = .bool (decide (x ≤ y)) := by
  rw [word, word, run_le_int h]
  have hxy : x ≤ y ↔ (x.toNat : Int) ≤ (y.toNat : Int) := by
    rw [UInt64.le_iff_toNat_le]; omega
  by_cases k : x ≤ y
  · rw [decide_eq_true (hxy.mp k), decide_eq_true k]
  · rw [decide_eq_false (mt hxy.mpr k), decide_eq_false k]

theorem run_gt_u64 {x y : UInt64} (h : T.key t = .bool) :
    Total.run T t u .gt (word x) (word y) = .bool (decide (y < x)) := by
  rw [word, word, run_gt_int h]
  have hyx : y < x ↔ (y.toNat : Int) < (x.toNat : Int) := by
    rw [UInt64.lt_iff_toNat_lt]; omega
  by_cases k : y < x
  · rw [decide_eq_true (hyx.mp k), decide_eq_true k]
  · rw [decide_eq_false (mt hyx.mpr k), decide_eq_false k]

theorem run_ge_u64 {x y : UInt64} (h : T.key t = .bool) :
    Total.run T t u .ge (word x) (word y) = .bool (decide (y ≤ x)) := by
  rw [word, word, run_ge_int h]
  have hyx : y ≤ x ↔ (y.toNat : Int) ≤ (x.toNat : Int) := by
    rw [UInt64.le_iff_toNat_le]; omega
  by_cases k : y ≤ x
  · rw [decide_eq_true (hyx.mp k), decide_eq_true k]
  · rw [decide_eq_false (mt hyx.mpr k), decide_eq_false k]

theorem u8_same {x y : UInt8} : (u8 x).same (u8 y) = (x == y) := by
  show ((x.toNat : Int) == (y.toNat : Int)) = _
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← UInt8.toNat_inj]
  omega

theorem u16_same {x y : UInt16} : (u16 x).same (u16 y) = (x == y) := by
  show ((x.toNat : Int) == (y.toNat : Int)) = _
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · intro h
    cases x; cases y
    exact congrArg UInt16.ofBitVec (BitVec.eq_of_toNat_eq (Int.ofNat.inj h)) |> fun heq => by simpa using heq
  · intro h; subst h; rfl

theorem u32_same {x y : UInt32} : (u32 x).same (u32 y) = (x == y) := by
  show ((x.toNat : Int) == (y.toNat : Int)) = _
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · intro h
    cases x; cases y
    exact congrArg UInt32.ofBitVec (BitVec.eq_of_toNat_eq (Int.ofNat.inj h)) |> fun heq => by simpa using heq
  · intro h; subst h; rfl

theorem i32_same {x y : Int32} : (i32 x).same (i32 y) = (x == y) := by
  show (x.toInt == y.toInt) = _
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · intro h
    exact congrArg Int32.ofBitVec (bv_toInt_inj h) |> fun heq => by simpa using heq
  · intro h; subst h; rfl

theorem i64_same {x y : Int64} : (i64 x).same (i64 y) = (x == y) := by
  show (x.toInt == y.toInt) = _
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · intro h
    exact congrArg Int64.ofBitVec (bv_toInt_inj h) |> fun heq => by simpa using heq
  · intro h; subst h; rfl

theorem run_addWrap_u8 {x y : UInt8} (h : T.key t = .int false .w8) :
    Total.run T t u .addWrap (u8 x) (u8 y) = u8 (x + y) := by
  show (T.key t).val ((T.key t).it.wrap ((x.toNat : Int) + (y.toNat : Int))) = _
  rw [h]
  exact congrArg Val.int (wrap_add_bv x.toBitVec y.toBitVec)

theorem run_addWrap_u16 {x y : UInt16} (h : T.key t = .int false .w16) :
    Total.run T t u .addWrap (u16 x) (u16 y) = u16 (x + y) := by
  show (T.key t).val ((T.key t).it.wrap ((x.toNat : Int) + (y.toNat : Int))) = _
  rw [h]
  exact congrArg Val.int (wrap_add_bv x.toBitVec y.toBitVec)

theorem run_addWrap_u32 {x y : UInt32} (h : T.key t = .int false .w32) :
    Total.run T t u .addWrap (u32 x) (u32 y) = u32 (x + y) := by
  show (T.key t).val ((T.key t).it.wrap ((x.toNat : Int) + (y.toNat : Int))) = _
  rw [h]
  exact congrArg Val.int (wrap_add_bv x.toBitVec y.toBitVec)

theorem run_addWrap_size {x y : UInt64} (h : T.key t = .int false .size) :
    Total.run T t u .addWrap (word x) (word y) = word (x + y) := by
  show (T.key t).val ((T.key t).it.wrap ((x.toNat : Int) + (y.toNat : Int))) = _
  rw [h]
  exact congrArg Val.int (wrap_add_bv x.toBitVec y.toBitVec)

theorem run_subWrap_u8 {x y : UInt8} (h : T.key t = .int false .w8) :
    Total.run T t u .subWrap (u8 x) (u8 y) = u8 (x - y) := by
  show (T.key t).val ((T.key t).it.wrap ((x.toNat : Int) - (y.toNat : Int))) = _
  rw [h]
  exact congrArg Val.int (wrap_sub_bv x.toBitVec y.toBitVec)

theorem run_subWrap_u16 {x y : UInt16} (h : T.key t = .int false .w16) :
    Total.run T t u .subWrap (u16 x) (u16 y) = u16 (x - y) := by
  show (T.key t).val ((T.key t).it.wrap ((x.toNat : Int) - (y.toNat : Int))) = _
  rw [h]
  exact congrArg Val.int (wrap_sub_bv x.toBitVec y.toBitVec)

theorem run_subWrap_u32 {x y : UInt32} (h : T.key t = .int false .w32) :
    Total.run T t u .subWrap (u32 x) (u32 y) = u32 (x - y) := by
  show (T.key t).val ((T.key t).it.wrap ((x.toNat : Int) - (y.toNat : Int))) = _
  rw [h]
  exact congrArg Val.int (wrap_sub_bv x.toBitVec y.toBitVec)

theorem run_subWrap_u64 {x y : UInt64} (h : T.key t = .int false .w64) :
    Total.run T t u .subWrap (word x) (word y) = word (x - y) := by
  show (T.key t).val ((T.key t).it.wrap ((x.toNat : Int) - (y.toNat : Int))) = _
  rw [h]
  exact congrArg Val.int (wrap_sub_bv x.toBitVec y.toBitVec)

theorem run_subWrap_size {x y : UInt64} (h : T.key t = .int false .size) :
    Total.run T t u .subWrap (word x) (word y) = word (x - y) := by
  show (T.key t).val ((T.key t).it.wrap ((x.toNat : Int) - (y.toNat : Int))) = _
  rw [h]
  exact congrArg Val.int (wrap_sub_bv x.toBitVec y.toBitVec)

theorem run_mulWrap_u32 {x y : UInt32} (h : T.key t = .int false .w32) :
    Total.run T t u .mulWrap (u32 x) (u32 y) = u32 (x * y) := by
  show (T.key t).val ((T.key t).it.wrap ((x.toNat : Int) * (y.toNat : Int))) = _
  rw [h]
  exact congrArg Val.int (wrap_mul_bv x.toBitVec y.toBitVec)

theorem run_mulWrap_u64 {x y : UInt64} (h : T.key t = .int false .w64) :
    Total.run T t u .mulWrap (word x) (word y) = word (x * y) := by
  show (T.key t).val ((T.key t).it.wrap ((x.toNat : Int) * (y.toNat : Int))) = _
  rw [h]
  exact congrArg Val.int (wrap_mul_bv x.toBitVec y.toBitVec)

theorem run_mulWrap_size {x y : UInt64} (h : T.key t = .int false .size) :
    Total.run T t u .mulWrap (word x) (word y) = word (x * y) := by
  show (T.key t).val ((T.key t).it.wrap ((x.toNat : Int) * (y.toNat : Int))) = _
  rw [h]
  exact congrArg Val.int (wrap_mul_bv x.toBitVec y.toBitVec)

theorem run_and_u8 {x y : UInt8} (h : T.key t = .int false .w8) :
    Total.run T t u .and (u8 x) (u8 y) = u8 (x &&& y) := by
  show (T.key t).val ((T.key t).it.wrap (Nat.land ((T.key t).it.rep x.toNat) ((T.key t).it.rep y.toNat))) = _
  rw [h]
  exact congrArg Val.int (wrap_and_bv x.toBitVec y.toBitVec)

theorem run_and_u32 {x y : UInt32} (h : T.key t = .int false .w32) :
    Total.run T t u .and (u32 x) (u32 y) = u32 (x &&& y) := by
  show (T.key t).val ((T.key t).it.wrap (Nat.land ((T.key t).it.rep x.toNat) ((T.key t).it.rep y.toNat))) = _
  rw [h]
  exact congrArg Val.int (wrap_and_bv x.toBitVec y.toBitVec)

theorem run_and_u64 {x y : UInt64} (h : T.key t = .int false .w64) :
    Total.run T t u .and (word x) (word y) = word (x &&& y) := by
  show (T.key t).val ((T.key t).it.wrap (Nat.land ((T.key t).it.rep x.toNat) ((T.key t).it.rep y.toNat))) = _
  rw [h]
  exact congrArg Val.int (wrap_and_bv x.toBitVec y.toBitVec)

theorem run_and_size {x y : UInt64} (h : T.key t = .int false .size) :
    Total.run T t u .and (word x) (word y) = word (x &&& y) := by
  show (T.key t).val ((T.key t).it.wrap (Nat.land ((T.key t).it.rep x.toNat) ((T.key t).it.rep y.toNat))) = _
  rw [h]
  exact congrArg Val.int (wrap_and_bv x.toBitVec y.toBitVec)

theorem run_or_u8 {x y : UInt8} (h : T.key t = .int false .w8) :
    Total.run T t u .or (u8 x) (u8 y) = u8 (x ||| y) := by
  show (T.key t).val ((T.key t).it.wrap (Nat.lor ((T.key t).it.rep x.toNat) ((T.key t).it.rep y.toNat))) = _
  rw [h]
  exact congrArg Val.int (wrap_or_bv x.toBitVec y.toBitVec)

theorem run_or_u32 {x y : UInt32} (h : T.key t = .int false .w32) :
    Total.run T t u .or (u32 x) (u32 y) = u32 (x ||| y) := by
  show (T.key t).val ((T.key t).it.wrap (Nat.lor ((T.key t).it.rep x.toNat) ((T.key t).it.rep y.toNat))) = _
  rw [h]
  exact congrArg Val.int (wrap_or_bv x.toBitVec y.toBitVec)

theorem run_or_u64 {x y : UInt64} (h : T.key t = .int false .w64) :
    Total.run T t u .or (word x) (word y) = word (x ||| y) := by
  show (T.key t).val ((T.key t).it.wrap (Nat.lor ((T.key t).it.rep x.toNat) ((T.key t).it.rep y.toNat))) = _
  rw [h]
  exact congrArg Val.int (wrap_or_bv x.toBitVec y.toBitVec)

theorem run_or_size {x y : UInt64} (h : T.key t = .int false .size) :
    Total.run T t u .or (word x) (word y) = word (x ||| y) := by
  show (T.key t).val ((T.key t).it.wrap (Nat.lor ((T.key t).it.rep x.toNat) ((T.key t).it.rep y.toNat))) = _
  rw [h]
  exact congrArg Val.int (wrap_or_bv x.toBitVec y.toBitVec)

theorem run_xor_u8 {x y : UInt8} (h : T.key t = .int false .w8) :
    Total.run T t u .xor (u8 x) (u8 y) = u8 (x ^^^ y) := by
  show (T.key t).val ((T.key t).it.wrap (Nat.xor ((T.key t).it.rep x.toNat) ((T.key t).it.rep y.toNat))) = _
  rw [h]
  exact congrArg Val.int (wrap_xor_bv x.toBitVec y.toBitVec)

theorem run_xor_u32 {x y : UInt32} (h : T.key t = .int false .w32) :
    Total.run T t u .xor (u32 x) (u32 y) = u32 (x ^^^ y) := by
  show (T.key t).val ((T.key t).it.wrap (Nat.xor ((T.key t).it.rep x.toNat) ((T.key t).it.rep y.toNat))) = _
  rw [h]
  exact congrArg Val.int (wrap_xor_bv x.toBitVec y.toBitVec)

theorem run_xor_u64 {x y : UInt64} (h : T.key t = .int false .w64) :
    Total.run T t u .xor (word x) (word y) = word (x ^^^ y) := by
  show (T.key t).val ((T.key t).it.wrap (Nat.xor ((T.key t).it.rep x.toNat) ((T.key t).it.rep y.toNat))) = _
  rw [h]
  exact congrArg Val.int (wrap_xor_bv x.toBitVec y.toBitVec)

theorem run_xor_size {x y : UInt64} (h : T.key t = .int false .size) :
    Total.run T t u .xor (word x) (word y) = word (x ^^^ y) := by
  show (T.key t).val ((T.key t).it.wrap (Nat.xor ((T.key t).it.rep x.toNat) ((T.key t).it.rep y.toNat))) = _
  rw [h]
  exact congrArg Val.int (wrap_xor_bv x.toBitVec y.toBitVec)

theorem run_not_u8 {x : UInt8} (h : T.key t = .int false .w8) (b : Val) :
    Total.run T t u .not (u8 x) b = u8 (~~~x) := by
  show (T.key t).val ((T.key t).it.wrap (2 ^ (T.key t).it.bits - 1 - ((T.key t).it.rep x.toNat : Int))) = _
  rw [h]
  exact congrArg Val.int (wrap_not_bv x.toBitVec)

theorem run_not_u32 {x : UInt32} (h : T.key t = .int false .w32) (b : Val) :
    Total.run T t u .not (u32 x) b = u32 (~~~x) := by
  show (T.key t).val ((T.key t).it.wrap (2 ^ (T.key t).it.bits - 1 - ((T.key t).it.rep x.toNat : Int))) = _
  rw [h]
  exact congrArg Val.int (wrap_not_bv x.toBitVec)

theorem run_not_size {x : UInt64} (h : T.key t = .int false .size) (b : Val) :
    Total.run T t u .not (word x) b = word (~~~x) := by
  show (T.key t).val ((T.key t).it.wrap (2 ^ (T.key t).it.bits - 1 - ((T.key t).it.rep x.toNat : Int))) = _
  rw [h]
  exact congrArg Val.int (wrap_not_bv x.toBitVec)

theorem do_add_u32 (x y : UInt32) :
    Res.act (.int false .w32) m (Arith.run (Key.int false .w32).it .add (u32 x).toInt (u32 y).toInt) =
      if x.toNat + y.toNat < 2 ^ 32 then .val (some (u32 (x + y))) m else .trap .overflow := by
  show Res.act _ m ((IT.mk false 32).keep ((x.toNat : Int) + (y.toNat : Int))) = _
  unfold IT.keep IT.fits
  by_cases h : x.toNat + y.toNat < 2 ^ 32
  · rw [ite_eq_left h]
    rw [ite_eq_left (by simp only [IT.lo, IT.hi, Bool.false_eq_true, ite_false, Bool.and_eq_true,
      decide_eq_true_eq, Nat.reducePow, Int.reducePow] at h ⊢; omega)]
    show Act.val (some (Val.int ((x.toNat : Int) + (y.toNat : Int)))) m =
      Act.val (some (Val.int ((x + y).toNat : Int))) m
    have hadd : (x + y).toNat = x.toNat + y.toNat := by
      show (x.toBitVec + y.toBitVec).toNat = x.toBitVec.toNat + y.toBitVec.toNat
      rw [BitVec.toNat_add]
      exact Nat.mod_eq_of_lt h
    rw [hadd]
    exact congrArg (fun z : Int => Act.val (some (Val.int z)) m) (by push_cast; rfl)
  · rw [ite_eq_right h]
    rw [ite_eq_right (by simp only [IT.lo, IT.hi, Bool.false_eq_true, ite_false, Bool.and_eq_true,
      decide_eq_true_eq, Nat.reducePow, Int.reducePow] at h ⊢; omega)]
    rfl

theorem do_add_u64 (x y : UInt64) :
    Res.act (.int false .w64) m (Arith.run (Key.int false .w64).it .add (word x).toInt (word y).toInt) =
      if x.toNat + y.toNat < 2 ^ 64 then .val (some (word (x + y))) m else .trap .overflow := by
  show Res.act _ m ((IT.mk false 64).keep ((x.toNat : Int) + (y.toNat : Int))) = _
  unfold IT.keep IT.fits
  by_cases h : x.toNat + y.toNat < 2 ^ 64
  · rw [ite_eq_left h]
    rw [ite_eq_left (by simp only [IT.lo, IT.hi, Bool.false_eq_true, ite_false, Bool.and_eq_true,
      decide_eq_true_eq, Nat.reducePow, Int.reducePow] at h ⊢; omega)]
    show Act.val (some (Val.int ((x.toNat : Int) + (y.toNat : Int)))) m =
      Act.val (some (Val.int ((x + y).toNat : Int))) m
    have hadd : (x + y).toNat = x.toNat + y.toNat := by
      show (x.toBitVec + y.toBitVec).toNat = x.toBitVec.toNat + y.toBitVec.toNat
      rw [BitVec.toNat_add]
      exact Nat.mod_eq_of_lt h
    rw [hadd]
    exact congrArg (fun z : Int => Act.val (some (Val.int z)) m) (by push_cast; rfl)
  · rw [ite_eq_right h]
    rw [ite_eq_right (by simp only [IT.lo, IT.hi, Bool.false_eq_true, ite_false, Bool.and_eq_true,
      decide_eq_true_eq, Nat.reducePow, Int.reducePow] at h ⊢; omega)]
    rfl

theorem do_sub_u32 (x y : UInt32) :
    Res.act (.int false .w32) m (Arith.run (Key.int false .w32).it .sub (u32 x).toInt (u32 y).toInt) =
      if y ≤ x then .val (some (u32 (x - y))) m else .trap .overflow := by
  rw [u32, u32, do_sub32]
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  by_cases h : y ≤ x
  · rw [ite_eq_left h]
    have h' := UInt32.le_iff_toNat_le.mp h
    rw [ite_eq_left (by omega)]
    rw [u32, UInt32.toNat_sub_of_le x y h]
    congr 3
    omega
  · rw [ite_eq_right h]
    have h' := mt UInt32.le_iff_toNat_le.mpr h
    rw [ite_eq_right (by omega)]

theorem do_shr_u32 (x k : UInt32) :
    Res.act (.int false .w32) m (Arith.run (Key.int false .w32).it .shr (u32 x).toInt (u32 k).toInt) =
      if k.toNat < 32 then .val (some (u32 (x >>> k))) m else .trap .overflow := by
  show Res.act _ m (match (IT.mk false 32).amount (k.toNat : Int) with
    | some j => Res.ok ((x.toNat : Int) / 2 ^ j) | none => .trap .overflow) = _
  by_cases h : k.toNat < 32
  · rw [amount32 _ h, ite_eq_left h]
    show Act.val (some (Val.int _)) m = Act.val (some (Val.int _)) m
    rw [UInt32.toNat_shiftRight, Nat.mod_eq_of_lt h, Nat.shiftRight_eq_div_pow]
    simp
  · rw [not_amount32 _ h, ite_eq_right h]; rfl

theorem do_shl_u32 (x k : UInt32) :
    Res.act (.int false .w32) m (Arith.run (Key.int false .w32).it .shl (u32 x).toInt (u32 k).toInt) =
      if k.toNat < 32 then .val (some (u32 (x <<< k))) m else .trap .overflow := by
  show Res.act _ m (match (IT.mk false 32).amount (k.toNat : Int) with
    | some j => Res.ok ((IT.mk false 32).wrap ((x.toNat : Int) * 2 ^ j)) | none => .trap .overflow) = _
  by_cases h : k.toNat < 32
  · rw [amount32 _ h, ite_eq_left h]
    show Act.val (some (Val.int _)) m = Act.val (some (Val.int _)) m
    rw [wrap32 _ (x <<< k)]
    rw [UInt32.toNat_shiftLeft, Nat.mod_eq_of_lt h, Nat.shiftLeft_eq]
    simp
  · rw [not_amount32 _ h, ite_eq_right h]; rfl

theorem cast_exact_u64_size {x : UInt64} (h : T.key t = .int false .size) :
    Cast.run T t .exact (word x) = word x := by
  have hx := x.toNat_lt
  unfold Cast.run
  rw [h]
  show Val.int ((IT.mk false 64).wrap (x.toNat : Int)) = Val.int (x.toNat : Int)
  rw [wrap64 (x.toNat : Int) x (by omega)]

theorem cast_exact_size_u64 {x : UInt64} (h : T.key t = .int false .w64) :
    Cast.run T t .exact (word x) = word x := by
  have hx := x.toNat_lt
  unfold Cast.run
  rw [h]
  show Val.int ((IT.mk false 64).wrap (x.toNat : Int)) = Val.int (x.toNat : Int)
  rw [wrap64 (x.toNat : Int) x (by omega)]

theorem cast_exact_u8_u32 {x : UInt8} (h : T.key t = .int false .w32) :
    Cast.run T t .exact (u8 x) = u32 x.toUInt32 := by
  have hx := x.toBitVec.isLt
  unfold Cast.run
  rw [h]
  show Val.int ((IT.mk false 32).wrap (x.toNat : Int)) = Val.int (x.toUInt32.toNat : Int)
  rw [wrap32 (x.toNat : Int) x.toUInt32]
  show (x.toBitVec.toNat : Int) = (x.toBitVec.toNat : Int) % 2 ^ 32
  omega

theorem cast_exact_u8_u64 {x : UInt8} (h : T.key t = .int false .w64) :
    Cast.run T t .exact (u8 x) = word x.toUInt64 := by
  have hx := x.toBitVec.isLt
  unfold Cast.run
  rw [h]
  show Val.int ((IT.mk false 64).wrap (x.toNat : Int)) = Val.int (x.toUInt64.toNat : Int)
  rw [wrap64 (x.toNat : Int) x.toUInt64]
  show (x.toBitVec.toNat : Int) = (x.toBitVec.toNat : Int) % 2 ^ 64
  omega

theorem cast_exact_u32_u64 {x : UInt32} (h : T.key t = .int false .w64) :
    Cast.run T t .exact (u32 x) = word x.toUInt64 := by
  have hx := x.toBitVec.isLt
  unfold Cast.run
  rw [h]
  show Val.int ((IT.mk false 64).wrap (x.toNat : Int)) = Val.int (x.toUInt64.toNat : Int)
  rw [wrap64 (x.toNat : Int) x.toUInt64]
  show (x.toBitVec.toNat : Int) = (x.toBitVec.toNat : Int) % 2 ^ 64
  omega

end

macro "ir_scalar" ts:(Lean.Parser.Tactic.simpArgs)? : tactic => do
  let more := match ts with | some ts => ts.raw[1].getSepArgs | none => #[]
  let more : Syntax.TSepArray [`Lean.Parser.Tactic.simpStar, `Lean.Parser.Tactic.simpErase, `Lean.Parser.Tactic.simpLemma] "," := ⟨mkSepArray more (mkAtom ",")⟩
  `(tactic| simp (maxSteps := 100000) only [block_succ, open_some, insts_nil, insts_cons, term_br, term_cbr, term_ret, act_val, act_run, Names.bind, Names.opnd, Names.val, Names.set, Names.give,
    ↓keyOf, ↓keyAtOf, ↓exactOf, ↓wideOf, do_shr, do_shl, do_sub, do_sub32, do_add_u32, do_add_u64, do_sub_u32, do_shr_u32, do_shl_u32,
    cast64, cast_exact_u64_size, cast_exact_size_u64, cast_exact_u8_u32, cast_exact_u8_u64, cast_exact_u32_u64,
    run_wide, ↓givesOf, ↓blockOf, opnd_int, val64, val32, val16, val8, valI8, valI16, valI32, valI64, valSize, valISize, valBool,
    run_add, run_addWrap_u8, run_addWrap_u16, run_addWrap_u32, run_addWrap_size,
    run_subWrap_u8, run_subWrap_u16, run_subWrap_u32, run_subWrap_u64, run_subWrap_size,
    run_mulWrap_u32, run_mulWrap_u64, run_mulWrap_size,
    run_and_u8, run_and_u32, run_and_u64, run_and_size,
    run_or_u8, run_or_u32, run_or_u64, run_or_size,
    run_xor_u8, run_xor_u32, run_xor_u64, run_xor_size,
    run_not, run_not_u8, run_not_u32, run_not_size, run_bool_not,
    run_lt, run_lt_int, run_gt_int, run_le_int, run_ge_int,
    run_lt_u32, run_le_u32, run_gt_u32, run_ge_u32, run_le_u64, run_gt_u64, run_ge_u64,
    run_eq, run_ne, word_same, u8_same, u16_same, u32_same, i32_same, i64_same, int_same, bool_same, cast_wrap,
    act_total, act_cast, act_arith, act_make, act_call, act_enumMake, act_enumTag, act_enumGet, ↓tag_zero, ↓tag_one, act_get, w128, w128_eta, Val.isTrue,
    List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Option.getD_none, Option.map_some, Option.map_none,
    ne_eq, reduceCtorEq, not_false_eq_true, true_and, and_true, forall_const,
    Nat.reduceEqDiff, Nat.reduceAdd, Int.reduceToNat, Int.reduceLT, Int.reduceLE, Int.reducePow, Nat.succ_ne_self,
    ite_true, ite_false, Int.reduceBNe, Int.reduceBEq, Bool.false_eq_true, Bool.true_eq_false, Bool.not_true, Bool.not_false, false_implies, true_implies, ↓reduceIte,
    UInt64.reduceOfNat, UInt64.reduceToNat, UInt64.reduceLE, UInt32.reduceOfNat, UInt32.reduceToNat, UInt32.reduceLE, UInt8.reduceOfNat, UInt8.reduceToNat, Nat.reduceLT, $more,*])

macro "ir_scalar_fits" "[" hs:term,* "]" : tactic =>
  `(tactic| simp only [takes, Types.has, all2, ↓keyOf, ↓depthOf, ↓shapeOf, word, u8, u16, u32, u64, i8, i16, i32, i64,
    IntW.bits, fits_word, fits32, fits8, fits_u8, fits_u16, fits_u32, fits_i8, fits_i16, fits_i32, fits_i64,
    Bool.and_true, Bool.true_and, Bool.and_self, w128, $[$hs:term],*])

end Ir.Code
