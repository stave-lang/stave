import Leaf.ArithInt

set_option autoImplicit false

namespace Leaf

open A64Leaf (SymExpr SymCond SymBin SymEnv evalSymExpr evalSymCond evalSymBin evalSymCmp evalSymUn sextBv)

namespace ArithNarrow

theorem add_ov {n : Nat} (hn : n = 8 ∨ n = 16) (x y : BitVec n) :
    ((x + y).toInt != x.toInt + y.toInt) = (x.msb == y.msb && (x + y).msb != x.msb) := by
  rcases hn with rfl | rfl
  all_goals
    have h := BitVec.toInt_add x y
    have h1 := BitVec.le_toInt x; have h2 := BitVec.toInt_lt (x := x)
    have h3 := BitVec.le_toInt y; have h4 := BitVec.toInt_lt (x := y)
    rw [BitVec.msb_eq_toInt, BitVec.msb_eq_toInt, BitVec.msb_eq_toInt, Bool.eq_iff_iff]
    simp only [bne_iff_ne, Bool.and_eq_true, beq_iff_eq, ne_eq, decide_eq_decide]
    unfold Int.bmod at h
    generalize (x + y).toInt = s at *
    generalize x.toInt = a at *
    generalize y.toInt = b at *
    simp only [Nat.reducePow, Nat.reduceSub, Int.reducePow, Int.cast_ofNat_Int] at *
    split at h <;> omega

theorem sub_ov {n : Nat} (hn : n = 8 ∨ n = 16) (x y : BitVec n) :
    ((x - y).toInt != x.toInt - y.toInt) = (x.msb != y.msb && (x - y).msb != x.msb) := by
  rcases hn with rfl | rfl
  all_goals
    have h := BitVec.toInt_sub (x := x) (y := y)
    have h1 := BitVec.le_toInt x; have h2 := BitVec.toInt_lt (x := x)
    have h3 := BitVec.le_toInt y; have h4 := BitVec.toInt_lt (x := y)
    rw [BitVec.msb_eq_toInt, BitVec.msb_eq_toInt, BitVec.msb_eq_toInt, Bool.eq_iff_iff]
    simp only [bne_iff_ne, Bool.and_eq_true, ne_eq, decide_eq_decide]
    unfold Int.bmod at h
    generalize (x - y).toInt = s at *
    generalize x.toInt = a at *
    generalize y.toInt = b at *
    simp only [Nat.reducePow, Nat.reduceSub, Int.reducePow, Int.cast_ofNat_Int] at *
    split at h <;> omega

theorem toInt_small {n : Nat} (hn : n = 8 ∨ n = 16) (x : BitVec n) : -32768 ≤ x.toInt ∧ x.toInt < 32768 := by
  have h1 := BitVec.le_toInt x; have h2 := BitVec.toInt_lt (x := x)
  rcases hn with rfl | rfl <;> simp only [Nat.reduceSub, Int.reducePow] at h1 h2 <;> omega

theorem sext_is {n : Nat} (hn : n = 8 ∨ n = 16) {v : BitVec 64} {x : BitVec n} (h : v.setWidth n = x) :
    sextBv n v = BitVec.ofInt 64 x.toInt := by
  unfold sextBv
  rw [ite_eq_right (by omega), h]; rfl

theorem low_add {n : Nat} (hn : n = 8 ∨ n = 16) (a b : BitVec 64) :
    (evalSymBin .add .w a b).setWidth n = a.setWidth n + b.setWidth n := by
  rcases hn with rfl | rfl <;>
    (apply BitVec.eq_of_toNat_eq
     simp only [evalSymBin, A64.State.maskWidth, BitVec.toNat_setWidth, BitVec.toNat_add, Nat.reducePow]
     omega)

theorem low_sub {n : Nat} (hn : n = 8 ∨ n = 16) (a b : BitVec 64) :
    (evalSymBin .sub .w a b).setWidth n = a.setWidth n - b.setWidth n := by
  rcases hn with rfl | rfl <;>
    (apply BitVec.eq_of_toNat_eq
     simp only [evalSymBin, A64.State.maskWidth, BitVec.toNat_setWidth, BitVec.toNat_sub, Nat.reducePow]
     omega)

theorem ne_int {u v : Int} (hu : -9223372036854775808 ≤ u ∧ u < 9223372036854775808)
    (hv : -9223372036854775808 ≤ v ∧ v < 9223372036854775808) : (BitVec.ofInt 64 u != BitVec.ofInt 64 v) = (u != v) := by
  rw [Bool.eq_iff_iff]
  simp only [bne_iff_ne, ne_eq, ArithInt.ofInt_inj hu.1 hu.2 hv.1 hv.2]

theorem ov_add {n : Nat} (hn : n = 8 ∨ n = 16) {ρ : SymEnv} {a b : SymExpr} {x y : BitVec 64}
    (ha : (evalSymExpr ρ a).setWidth n = x.setWidth n) (hb : (evalSymExpr ρ b).setWidth n = y.setWidth n) :
    evalSymCond ρ (ovNarrow .add n a b) =
      ((x.setWidth n).msb == (y.setWidth n).msb && (x.setWidth n + y.setWidth n).msb != (x.setWidth n).msb) := by
  have hr : (evalSymBin .add .w (evalSymExpr ρ a) (evalSymExpr ρ b)).setWidth n = x.setWidth n + y.setWidth n := by
    rw [low_add hn, ha, hb]
  have h1 := toInt_small hn (x.setWidth n)
  have h2 := toInt_small hn (y.setWidth n)
  have h3 := toInt_small hn (x.setWidth n + y.setWidth n)
  rw [← add_ov hn, ← ne_int (by omega) (by omega), BitVec.ofInt_add, ← sext_is hn ha, ← sext_is hn hb, ← sext_is hn hr]
  rfl

theorem ov_sub {n : Nat} (hn : n = 8 ∨ n = 16) {ρ : SymEnv} {a b : SymExpr} {x y : BitVec 64}
    (ha : (evalSymExpr ρ a).setWidth n = x.setWidth n) (hb : (evalSymExpr ρ b).setWidth n = y.setWidth n) :
    evalSymCond ρ (ovNarrow .sub n a b) =
      ((x.setWidth n).msb != (y.setWidth n).msb && (x.setWidth n - y.setWidth n).msb != (x.setWidth n).msb) := by
  have hr : (evalSymBin .sub .w (evalSymExpr ρ a) (evalSymExpr ρ b)).setWidth n = x.setWidth n - y.setWidth n := by
    rw [low_sub hn, ha, hb]
  have h1 := toInt_small hn (x.setWidth n)
  have h2 := toInt_small hn (y.setWidth n)
  have h3 := toInt_small hn (x.setWidth n - y.setWidth n)
  rw [← sub_ov hn, ← ne_int (by omega) (by omega), ArithInt.ofInt_sub', ← sext_is hn ha, ← sext_is hn hb, ← sext_is hn hr]
  rfl

end ArithNarrow

end Leaf
