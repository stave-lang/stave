import PtxLeaf.SymSound
import Ir.Act
set_option autoImplicit false

namespace PtxLeaf

open Ptx (keep)

def W (m : Nat) (z : Int) : BitVec 64 := keep m (BitVec.ofInt 64 z)

def N (m : Nat) (v : BitVec 64) : Nat := (keep m v).toNat

def Z (m : Nat) (v : BitVec 64) : Int := (sext m v).toInt

structure Wide (m : Nat) : Prop where
  or : m = 16 ∨ m = 32 ∨ m = 64

theorem Wide.le {m : Nat} (h : Wide m) : m ≤ 64 := by rcases h.or with h | h | h <;> omega

theorem N_eq (m : Nat) (h : m ≤ 64) (v : BitVec 64) : N m v = v.toNat % 2 ^ m := by
  unfold N keep
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  apply Nat.mod_eq_of_lt
  exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) h)

theorem N_keep {m : Nat} (v : BitVec 64) : N m (keep m v) = N m v := by unfold N; rw [keep_self]

theorem N_inj {m : Nat} {u v : BitVec 64} (h : N m u = N m v) : keep m u = keep m v := BitVec.eq_of_toNat_eq h

theorem Z_eq (m : Nat) (h0 : 0 < m) (h : m ≤ 64) (v : BitVec 64) :
    Z m v = if N m v < 2 ^ (m - 1) then (N m v : Int) else (N m v : Int) - 2 ^ m := by
  unfold Z sext
  rw [BitVec.toInt_signExtend_of_le h, BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth, N_eq m h]
  have h2 : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  by_cases hc : v.toNat % 2 ^ m < 2 ^ (m - 1)
  · rw [ite_eq_left hc, ite_eq_left (by omega)]
  · rw [ite_eq_right hc, ite_eq_right (by omega)]
    norm_cast

theorem ofInt_toNat (z : Int) : (BitVec.ofInt 64 z).toNat = (z % 18446744073709551616).toNat := by
  rw [BitVec.toNat_ofInt]; rfl

theorem N_W {m : Nat} (h : Wide m) (z : Int) : (N m (W m z) : Int) = z % 2 ^ m := by
  rw [W, N_keep, N_eq m h.le, ofInt_toNat]
  rcases h.or with rfl | rfl | rfl <;> omega

theorem N_run (m : Nat) (o : BinOp) (a b : BitVec 64) : N m (o.run m a b) = N m (match o with
  | .add => a + b
  | .sub => a - b
  | .mul => a * b
  | .hiU => BitVec.ofNat 64 ((keep m a).toNat * (keep m b).toNat / 2 ^ m)
  | .hiS => BitVec.ofInt 64 ((sext m a).toInt * (sext m b).toInt / 2 ^ m)
  | .and => a &&& b
  | .or => a ||| b
  | .xor => a ^^^ b
  | .shl => a <<< amount m b
  | .shrU => keep m a >>> amount m b
  | .shrS => (sext m a).sshiftRight (amount m b)
  | .divU => BitVec.ofNat 64 ((keep m a).toNat / (keep m b).toNat)
  | .remU => BitVec.ofNat 64 ((keep m a).toNat % (keep m b).toNat)
  | .divS => BitVec.ofInt 64 ((sext m a).toInt.tdiv (sext m b).toInt)
  | .remS => BitVec.ofInt 64 ((sext m a).toInt.tmod (sext m b).toInt)
  | .popc => BitVec.ofNat 64 (Ptx.popCount m (keep m a))
  | .clz => BitVec.ofNat 64 (Ptx.leadZeros m (keep m a))
  | .brev => Ptx.bitReverse m (keep m a)
  | .rotl => (Ptx.pair32 a a <<< (b.setWidth 5).toNat) >>> 32
  | .rotr => Ptx.pair32 a a >>> (b.setWidth 5).toNat
  | .prmt => permute a b) := by
  unfold BinOp.run; exact N_keep _

theorem run_keep (m : Nat) (o : BinOp) (a b : BitVec 64) : keep m (o.run m a b) = o.run m a b := by
  unfold BinOp.run; exact keep_self _ _

theorem run_W {m : Nat} (h : Wide m) {o : BinOp} {a b : BitVec 64} {z : Int} (hz : (N m (o.run m a b) : Int) = z % 2 ^ m) :
    o.run m a b = W m z := by
  have := N_inj (m := m) (u := o.run m a b) (v := W m z) (by have := N_W h z; omega)
  rw [run_keep] at this
  rw [this, W, keep_self]

theorem add_W {m : Nat} (h : Wide m) (x y : Int) : BinOp.add.run m (W m x) (W m y) = W m (x + y) := by
  apply run_W h
  have hx := N_W h x
  have hy := N_W h y
  rw [N_run]
  simp only [N_eq m h.le, BitVec.toNat_add] at *
  rcases h.or with rfl | rfl | rfl <;> omega

theorem sub_W {m : Nat} (h : Wide m) (x y : Int) : BinOp.sub.run m (W m x) (W m y) = W m (x - y) := by
  apply run_W h
  have hx := N_W h x
  have hy := N_W h y
  rw [N_run]
  simp only [N_eq m h.le, BitVec.toNat_sub] at *
  have := (W m x).isLt
  have := (W m y).isLt
  rcases h.or with rfl | rfl | rfl <;> omega

theorem mul_W {m : Nat} (h : Wide m) (x y : Int) : BinOp.mul.run m (W m x) (W m y) = W m (x * y) := by
  apply run_W h
  have hx := N_W h x
  have hy := N_W h y
  rw [N_run]
  simp only [N_eq m h.le, BitVec.toNat_mul] at *
  have h2 : ∀ p : Nat, p % 2 ^ 64 % 2 ^ m = p % 2 ^ m := fun p => by
    have : 2 ^ 64 = 2 ^ m * 2 ^ (64 - m) := by rw [← Nat.pow_add]; congr 1; have := h.le; omega
    rw [this]; exact Nat.mod_mul_right_mod _ _ _
  rw [h2]
  push_cast
  rw [Int.mul_emod]
  have h3 : ((W m x).toNat : Int) % 2 ^ m = x % 2 ^ m := by rw [← hx]; push_cast; rfl
  have h4 : ((W m y).toNat : Int) % 2 ^ m = y % 2 ^ m := by rw [← hy]; push_cast; rfl
  rw [h3, h4, ← Int.mul_emod]

theorem fits_iff {s : Bool} {n : Nat} {z : Int} : (Ir.IT.mk s n).fits z = true ↔
    (if s then -(2 ^ (n - 1)) else 0) ≤ z ∧ z ≤ (if s then 2 ^ (n - 1) - 1 else 2 ^ n - 1) := by
  unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi
  cases s <;> simp

theorem ltU_iff (m : Nat) (a b : BitVec 64) : CmpOp.ltU.run m a b = decide (N m a < N m b) := rfl
theorem leU_iff (m : Nat) (a b : BitVec 64) : CmpOp.leU.run m a b = decide (N m a ≤ N m b) := by
  rw [Bool.eq_iff_iff]
  simp only [CmpOp.run, BitVec.ult, N, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
  exact decide_eq_true_iff.symm
theorem ltS_iff (m : Nat) (a b : BitVec 64) : CmpOp.ltS.run m a b = decide (Z m a < Z m b) := rfl
theorem leS_iff (m : Nat) (a b : BitVec 64) : CmpOp.leS.run m a b = decide (Z m a ≤ Z m b) := by
  rw [Bool.eq_iff_iff]
  simp only [CmpOp.run, BitVec.slt, Z, Bool.not_eq_true', decide_eq_false_iff_not, Int.not_lt]
  exact decide_eq_true_iff.symm
theorem eq_iff (m : Nat) (a b : BitVec 64) : CmpOp.eq.run m a b = decide (N m a = N m b) := by
  rw [Bool.eq_iff_iff]
  simp only [CmpOp.run, beq_iff_eq, decide_eq_true_eq]
  exact ⟨fun h => congrArg BitVec.toNat h, N_inj⟩
theorem ne_iff (m : Nat) (a b : BitVec 64) : CmpOp.ne.run m a b = decide (N m a ≠ N m b) := by
  have h := eq_iff m a b
  simp only [CmpOp.run, bne] at *
  rw [h]; simp

theorem Z_W {m : Nat} (h : Wide m) {z : Int} (hz : (Ir.IT.mk true m).fits z = true) : Z m (W m z) = z := by
  rw [Z_eq m (by rcases h.or with h | h | h <;> omega) h.le]
  have hn := N_W h z
  rw [fits_iff] at hz
  simp only [ite_true] at hz
  rcases h.or with rfl | rfl | rfl <;> split <;> omega

theorem N_Wu {m : Nat} (h : Wide m) {z : Int} (hz : (Ir.IT.mk false m).fits z = true) : (N m (W m z) : Int) = z := by
  have hn := N_W h z
  rw [fits_iff] at hz
  simp only [Bool.false_eq_true, ite_false] at hz
  rcases h.or with rfl | rfl | rfl <;> omega

theorem Z_neg {m : Nat} (h : Wide m) (v : BitVec 64) : decide (Z m v < 0) = v.getLsbD (m - 1) := by
  rw [Z_eq m (by rcases h.or with h | h | h <;> omega) h.le]
  have hb : v.getLsbD (m - 1) = decide (2 ^ (m - 1) ≤ N m v) := by
    rw [N_eq m h.le, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
    have := v.isLt
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    rcases h.or with rfl | rfl | rfl <;> omega
  rw [hb, Bool.eq_iff_iff]
  have : N m v < 2 ^ m := by rw [N_eq m h.le]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  simp only [decide_eq_true_eq]
  rcases h.or with rfl | rfl | rfl <;> split <;> omega

theorem getLsbD_keep (m i : Nat) (v : BitVec 64) : (keep m v).getLsbD i = (decide (i < 64) && (decide (i < m) && v.getLsbD i)) := by
  unfold keep; simp only [BitVec.getLsbD_setWidth]

theorem Z_and {m : Nat} (h : Wide m) (a b : BitVec 64) :
    decide (Z m (BinOp.and.run m a b) < 0) = (decide (Z m a < 0) && decide (Z m b < 0)) := by
  rw [Z_neg h, Z_neg h, Z_neg h]
  simp only [BinOp.run, getLsbD_keep, BitVec.getLsbD_and]
  rcases h.or with rfl | rfl | rfl <;> simp

theorem Z_xor {m : Nat} (h : Wide m) (a b : BitVec 64) :
    decide (Z m (BinOp.xor.run m a b) < 0) = (decide (Z m a < 0) ^^ decide (Z m b < 0)) := by
  rw [Z_neg h, Z_neg h, Z_neg h]
  simp only [BinOp.run, getLsbD_keep, BitVec.getLsbD_xor]
  rcases h.or with rfl | rfl | rfl <;> simp

theorem Z_zero {m : Nat} (h : Wide m) : Z m 0#64 = 0 := by
  rcases h.or with rfl | rfl | rfl <;> decide

theorem carry_add {m : Nat} (h : Wide m) {x y : Int} (hx : (Ir.IT.mk false m).fits x = true) (hy : (Ir.IT.mk false m).fits y = true) :
    CmpOp.ltU.run m (W m (x + y)) (W m x) = !(Ir.IT.mk false m).fits (x + y) := by
  rw [ltU_iff, Bool.eq_iff_iff]
  have h1 := N_W h (x + y)
  have h2 := N_Wu h hx
  rw [Bool.not_eq_true', ← Bool.not_eq_true, fits_iff]
  rw [fits_iff] at hx hy
  simp only [Bool.false_eq_true, ite_false, decide_eq_true_eq] at *
  rcases h.or with rfl | rfl | rfl <;> omega

theorem carry_sub {m : Nat} (h : Wide m) {x y : Int} (hx : (Ir.IT.mk false m).fits x = true) (hy : (Ir.IT.mk false m).fits y = true) :
    CmpOp.ltU.run m (W m x) (W m y) = !(Ir.IT.mk false m).fits (x - y) := by
  rw [ltU_iff, Bool.eq_iff_iff]
  have h1 := N_Wu h hx
  have h2 := N_Wu h hy
  rw [Bool.not_eq_true', ← Bool.not_eq_true, fits_iff]
  rw [fits_iff] at hx hy
  simp only [Bool.false_eq_true, ite_false, decide_eq_true_eq] at *
  rcases h.or with rfl | rfl | rfl <;> omega

theorem Z_Wmod {m : Nat} (h : Wide m) (z : Int) :
    Z m (W m z) = if z % 2 ^ m < 2 ^ (m - 1) then z % 2 ^ m else z % 2 ^ m - 2 ^ m := by
  rw [Z_eq m (by rcases h.or with h | h | h <;> omega) h.le]
  have hn := N_W h z
  rcases h.or with rfl | rfl | rfl <;> split <;> split <;> omega

theorem over_add {m : Nat} (h : Wide m) {x y : Int} (hx : (Ir.IT.mk true m).fits x = true) (hy : (Ir.IT.mk true m).fits y = true) :
    CmpOp.ltS.run m (BinOp.and.run m (BinOp.xor.run m (W m x) (W m (x + y))) (BinOp.xor.run m (W m y) (W m (x + y)))) 0#64
      = !(Ir.IT.mk true m).fits (x + y) := by
  rw [ltS_iff, Z_zero h, Z_and h, Z_xor h, Z_xor h, Z_W h hx, Z_W h hy, Z_Wmod h, Bool.eq_iff_iff,
    Bool.not_eq_true', ← Bool.not_eq_true, fits_iff]
  rw [fits_iff] at hx hy
  simp only [ite_true, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_decide] at *
  rcases h.or with rfl | rfl | rfl <;> split <;> omega

theorem over_sub {m : Nat} (h : Wide m) {x y : Int} (hx : (Ir.IT.mk true m).fits x = true) (hy : (Ir.IT.mk true m).fits y = true) :
    CmpOp.ltS.run m (BinOp.and.run m (BinOp.xor.run m (W m x) (W m y)) (BinOp.xor.run m (W m x) (W m (x - y)))) 0#64
      = !(Ir.IT.mk true m).fits (x - y) := by
  rw [ltS_iff, Z_zero h, Z_and h, Z_xor h, Z_xor h, Z_W h hx, Z_W h hy, Z_Wmod h, Bool.eq_iff_iff,
    Bool.not_eq_true', ← Bool.not_eq_true, fits_iff]
  rw [fits_iff] at hx hy
  simp only [ite_true, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_decide] at *
  rcases h.or with rfl | rfl | rfl <;> split <;> omega

theorem N_ofInt {m : Nat} (h : Wide m) (z : Int) : (N m (BitVec.ofInt 64 z) : Int) = z % 2 ^ m := by
  rw [← N_W h z, W, N_keep]

theorem mul_le {x y a b : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxa : x ≤ a) (hyb : y ≤ b) : x * y ≤ a * b :=
  Int.mul_le_mul hxa hyb hy (by omega)

theorem high_mulU {m : Nat} (h : Wide m) {x y : Int} (hx : (Ir.IT.mk false m).fits x = true) (hy : (Ir.IT.mk false m).fits y = true) :
    CmpOp.ne.run m (BinOp.hiU.run m (W m x) (W m y)) 0#64 = !(Ir.IT.mk false m).fits (x * y) := by
  rw [ne_iff, N_run, Bool.eq_iff_iff, Bool.not_eq_true', ← Bool.not_eq_true, fits_iff]
  have h1 : ((keep m (W m x)).toNat : Int) = x := N_Wu h hx
  have h2 : ((keep m (W m y)).toNat : Int) = y := N_Wu h hy
  rw [fits_iff] at hx hy
  simp only [Bool.false_eq_true, ite_false, decide_eq_true_eq] at *
  have hp : (((keep m (W m x)).toNat * (keep m (W m y)).toNat : Nat) : Int) = x * y := by push_cast; rw [h1, h2]
  have h0 : 0 ≤ x * y := Int.mul_nonneg hx.1 hy.1
  have h3 := mul_le hx.1 hy.1 hx.2 hy.2
  generalize (keep m (W m x)).toNat * (keep m (W m y)).toNat = p at *
  generalize x * y = q at *
  rw [N_eq m h.le, N_eq m h.le, BitVec.toNat_ofNat]
  rcases h.or with rfl | rfl | rfl <;> simp <;> omega

theorem abs_mul {x y B : Int} (hx : -B ≤ x ∧ x ≤ B) (hy : -B ≤ y ∧ y ≤ B) : -(B * B) ≤ x * y ∧ x * y ≤ B * B := by
  have h1 : (x * y).natAbs ≤ (B * B).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_mul]
    exact Nat.mul_le_mul (by omega) (by omega)
  have h2 : 0 ≤ B * B := Int.mul_nonneg (by omega) (by omega)
  omega

theorem amount_ofNat {m : Nat} (h : Wide m) : amount m (BitVec.ofNat 64 (m - 1)) = m - 1 := by
  rcases h.or with rfl | rfl | rfl <;> decide

theorem high_mulS {m : Nat} (h : Wide m) {x y : Int} (hx : (Ir.IT.mk true m).fits x = true) (hy : (Ir.IT.mk true m).fits y = true) :
    CmpOp.ne.run m (BinOp.hiS.run m (W m x) (W m y)) (BinOp.shrS.run m (W m (x * y)) (BitVec.ofNat 64 (m - 1)))
      = !(Ir.IT.mk true m).fits (x * y) := by
  rw [ne_iff, N_run, N_run, Bool.eq_iff_iff, Bool.not_eq_true', ← Bool.not_eq_true, fits_iff]
  have h1 : (sext m (W m x)).toInt = x := Z_W h hx
  have h2 : (sext m (W m y)).toInt = y := Z_W h hy
  have h3 : (sext m (W m (x * y))).toInt = _ := Z_Wmod h (x * y)
  simp only [h1, h2, amount_ofNat h]
  have h4 := N_ofInt h (x * y / 2 ^ m)
  have h5 : (sext m (W m (x * y))).sshiftRight (m - 1) = BitVec.ofInt 64 ((sext m (W m (x * y))).toInt / 2 ^ (m - 1)) := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, BitVec.toInt_ofInt, Int.bmod_eq_of_le]
    · push_cast; rfl
    all_goals
      have := (sext m (W m (x * y))).toInt_lt
      have := (sext m (W m (x * y))).le_toInt
      rcases h.or with rfl | rfl | rfl <;> omega
  rw [h5, h3]
  have h6 := N_ofInt h ((if x * y % 2 ^ m < 2 ^ (m - 1) then x * y % 2 ^ m else x * y % 2 ^ m - 2 ^ m) / 2 ^ (m - 1))
  rw [fits_iff] at hx hy
  simp only [ite_true, decide_eq_true_eq] at *
  have h7 := abs_mul (x := x) (y := y) (B := 2 ^ (m - 1)) (by omega) (by omega)
  generalize x * y = p at *
  generalize hq1 : p / 2 ^ m = q1 at *
  generalize hq2 : (if p % 2 ^ m < 2 ^ (m - 1) then p % 2 ^ m else p % 2 ^ m - 2 ^ m) / 2 ^ (m - 1) = q2 at *
  generalize N m (BitVec.ofInt 64 q1) = n1 at *
  generalize N m (BitVec.ofInt 64 q2) = n2 at *
  clear h1 h2 h3 h5
  rcases h.or with rfl | rfl | rfl <;> split at hq2 <;> simp at h7 ⊢ <;> omega

theorem N16_lt (v : BitVec 64) : N 16 v < 65536 := by rw [N_eq 16 (by decide)]; exact Nat.mod_lt _ (by decide)

theorem N_sx8 (v : BitVec 64) : (N 16 (keep 16 (sext 8 v)) : Int) = Z 8 v % 65536 := by
  rw [N_keep, N_eq 16 (by decide)]
  have h : ((sext 8 v).toNat : Int) = Z 8 v % 18446744073709551616 := by
    unfold Z
    rw [BitVec.toInt_eq_toNat_bmod, Int.bmod_def]
    have := (sext 8 v).isLt
    split <;> omega
  omega

theorem N8_of16 (v : BitVec 64) : N 8 v = N 16 v % 256 := by
  rw [N_eq 8 (by decide), N_eq 16 (by decide)]; omega

theorem Z8_of16 (v : BitVec 64) : Z 8 v = if N 16 v % 256 < 128 then (N 16 v % 256 : Int) else (N 16 v % 256 : Int) - 256 := by
  rw [Z_eq 8 (by decide) (by decide), N8_of16]; rfl

theorem narrowS {z : Int} (h : -16384 ≤ z ∧ z ≤ 16384) :
    CmpOp.ne.run 16 (keep 16 (sext 8 (W 16 z))) (W 16 z) = !(Ir.IT.mk true 8).fits z := by
  rw [ne_iff, Bool.eq_iff_iff, Bool.not_eq_true', ← Bool.not_eq_true, fits_iff]
  have h1 := N_sx8 (W 16 z)
  rw [Z8_of16] at h1
  have h2 := N_W ⟨.inl rfl⟩ z
  simp only [ite_true, decide_eq_true_eq]
  split at h1 <;> omega

theorem narrowU {z : Int} (h : 0 ≤ z ∧ z ≤ 65535) :
    CmpOp.ltU.run 16 255#64 (W 16 z) = !(Ir.IT.mk false 8).fits z := by
  rw [ltU_iff, Bool.eq_iff_iff, Bool.not_eq_true', ← Bool.not_eq_true, fits_iff]
  have h2 := N_W ⟨.inl rfl⟩ z
  have h3 : N 16 255#64 = 255 := by decide
  simp only [Bool.false_eq_true, ite_false, decide_eq_true_eq]
  omega

theorem carry_sub8 {x y : Int} (hx : (Ir.IT.mk false 8).fits x = true) (hy : (Ir.IT.mk false 8).fits y = true) :
    CmpOp.ltU.run 16 (W 16 x) (W 16 y) = !(Ir.IT.mk false 8).fits (x - y) := by
  rw [ltU_iff, Bool.eq_iff_iff, Bool.not_eq_true', ← Bool.not_eq_true, fits_iff]
  have h1 := N_W ⟨.inl rfl⟩ x
  have h2 := N_W ⟨.inl rfl⟩ y
  rw [fits_iff] at hx hy
  simp only [Bool.false_eq_true, ite_false, decide_eq_true_eq] at *
  omega

theorem W_congr {m : Nat} (h : Wide m) {x y : Int} (k : x % 2 ^ m = y % 2 ^ m) : W m x = W m y := by
  have h1 := N_W h x
  have h2 := N_W h y
  have := N_inj (m := m) (u := W m x) (v := W m y) (by omega)
  simpa [W, keep_self] using this

theorem wrap_mod {s : Bool} {n : Nat} (hn : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64) (z : Int) :
    (Ir.IT.mk s n).wrap z = if s ∧ 2 ^ (n - 1) ≤ z % 2 ^ n then z % 2 ^ n - 2 ^ n else z % 2 ^ n := by
  have h0 : ((2 ^ n : Nat) : Int) = 2 ^ n := by push_cast; rfl
  have hr : (((Ir.IT.mk s n).rep z : Nat) : Int) = z % 2 ^ n := by
    unfold Ir.IT.rep
    simp only
    rw [h0, Int.toNat_of_nonneg]
    exact Int.emod_nonneg _ (by rcases hn with rfl | rfl | rfl | rfl <;> decide)
  unfold Ir.IT.wrap
  simp only
  rw [h0]
  generalize (Ir.IT.mk s n).rep z = r at *
  rw [← hr]
  have h1 : (2 ^ (n - 1) ≤ r) = ((2 : Int) ^ (n - 1) ≤ r) := by
    rcases hn with rfl | rfl | rfl | rfl <;> simp only [eq_iff_iff] <;> omega
  simp only [h1]

theorem wrap_W {m : Nat} (h : Wide m) (s : Bool) (z : Int) : W m ((Ir.IT.mk s m).wrap z) = W m z := by
  apply W_congr h
  rw [wrap_mod (by rcases h.or with h | h | h <;> omega)]
  rcases h.or with rfl | rfl | rfl <;> split <;> omega

theorem wrap8U (z : Int) : BinOp.and.run 16 (W 16 z) 255#64 = W 16 ((Ir.IT.mk false 8).wrap z) := by
  apply run_W ⟨.inl rfl⟩
  have e : N 16 (BinOp.and.run 16 (W 16 z) 255#64) = N 16 (W 16 z &&& 255#64) := N_run 16 .and _ _
  rw [e, N_eq 16 (by decide), wrap_mod (.inl rfl)]
  have h : (W 16 z).toNat &&& 255 = (W 16 z).toNat % 256 := Nat.and_two_pow_sub_one_eq_mod _ 8
  have h2 := N_W ⟨.inl rfl⟩ z
  rw [N_eq 16 (by decide)] at h2
  rw [BitVec.toNat_and, show (255#64).toNat = 255 from rfl, h]
  simp only [Bool.false_eq_true, false_and, ite_false]
  omega

theorem wrap8S (z : Int) : keep 16 (sext 8 (W 16 z)) = W 16 ((Ir.IT.mk true 8).wrap z) := by
  have h1 := N_sx8 (W 16 z)
  rw [Z8_of16] at h1
  have h2 := N_W ⟨.inl rfl⟩ z
  have h3 := N_W ⟨.inl rfl⟩ ((Ir.IT.mk true 8).wrap z)
  have h4 := wrap_mod (s := true) (n := 8) (.inl rfl) z
  generalize (Ir.IT.mk true 8).wrap z = w at *
  have := N_inj (m := 16) (u := keep 16 (sext 8 (W 16 z))) (v := W 16 w) (by
    simp only [true_and] at h4
    split at h1 <;> split at h4 <;> omega)
  simpa [W, keep_self] using this

end PtxLeaf
