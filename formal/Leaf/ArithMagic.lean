import Leaf.ArithShift
import Leaf.ArithMem

set_option autoImplicit false

namespace Leaf

open A64Leaf (SymExpr SymCond SymEnv evalSymExpr evalSymCond evalSymBin evalSymCmp evalSymUn eval_simpConst
  exprMemLe exprMemLe_const exprMemLe_bin)
open ArithInt ArithBin ArithMul ArithDiv ArithShift

namespace ArithMagic

theorem magic_nat {x k m N p : Nat} (hN : 0 < N) (hk : 0 < k) (hx : x < p) (h1 : N ≤ m * k) (h2 : (m * k - N) * p ≤ N) :
    x * m / N = x / k := by
  apply Nat.div_eq_of_lt_le
  · calc x / k * N ≤ x / k * (m * k) := Nat.mul_le_mul_left _ h1
      _ = (x / k * k) * m := by rw [Nat.mul_comm m k, Nat.mul_assoc]
      _ ≤ x * m := Nat.mul_le_mul_right _ (Nat.div_mul_le_self x k)
  · apply Nat.lt_of_mul_lt_mul_right (a := k)
    have he : m * k = N + (m * k - N) := by omega
    generalize m * k - N = e at he h2
    have hxe : x * e < N := by
      rcases Nat.eq_zero_or_pos e with h0 | h0
      · subst h0; simpa using hN
      · exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hx h0) (by rw [Nat.mul_comm]; exact h2)
    have hs : x + 1 ≤ (x / k + 1) * k := by
      have := Nat.lt_mul_div_succ x hk
      rw [Nat.mul_comm] at this
      exact this
    calc x * m * k = x * N + x * e := by rw [Nat.mul_assoc, he, Nat.mul_add]
      _ < x * N + N := by omega
      _ = (x + 1) * N := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ (x / k + 1) * k * N := Nat.mul_le_mul_right _ hs
      _ = (x / k + 1) * N * k := by rw [Nat.mul_assoc, Nat.mul_comm k N, Nat.mul_assoc]

theorem magic_neg {w k m N p : Nat} (hk : 0 < k) (hw : 0 < w) (hx : w ≤ p) (h1 : N < m * k) (h2 : (m * k - N) * p ≤ N) :
    w / k * N < w * m ∧ w * m ≤ (w / k + 1) * N := by
  constructor
  · rcases Nat.eq_zero_or_pos (w / k) with h0 | h0
    · rw [h0, Nat.zero_mul]
      have hm : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h | h
        · subst h; omega
        · exact h
      exact Nat.mul_pos hw hm
    · calc w / k * N < w / k * (m * k) := Nat.mul_lt_mul_of_pos_left h1 h0
        _ = (w / k * k) * m := by rw [Nat.mul_comm m k, Nat.mul_assoc]
        _ ≤ w * m := Nat.mul_le_mul_right _ (Nat.div_mul_le_self w k)
  · apply Nat.le_of_mul_le_mul_right (c := k) _ hk
    have he : m * k = N + (m * k - N) := by omega
    generalize m * k - N = e at he h2
    have hxe : w * e ≤ N := Nat.le_trans (Nat.mul_le_mul_right e hx) (by rw [Nat.mul_comm]; exact h2)
    have hs : w + 1 ≤ (w / k + 1) * k := by
      have := Nat.lt_mul_div_succ w hk
      rw [Nat.mul_comm] at this
      exact this
    calc w * m * k = w * N + w * e := by rw [Nat.mul_assoc, he, Nat.mul_add]
      _ ≤ w * N + N := by omega
      _ = (w + 1) * N := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ (w / k + 1) * k * N := Nat.mul_le_mul_right _ hs
      _ = (w / k + 1) * N * k := by rw [Nat.mul_assoc, Nat.mul_comm k N, Nat.mul_assoc]

theorem magic_int {x : Int} {k m N p : Nat} (hN : 0 < N) (hk : 0 < k) (hx : -(p : Int) ≤ x ∧ x < p) (h1 : N < m * k)
    (h2 : (m * k - N) * p ≤ N) : x * m / N - (if x < 0 then -1 else 0) = x.tdiv k := by
  by_cases h0 : x < 0
  · obtain ⟨w, rfl⟩ : ∃ w : Nat, x = -(w : Int) := ⟨(-x).toNat, by omega⟩
    have h3 := magic_neg (w := w) hk (by omega) (by omega) h1 h2
    rw [ite_eq_left h0, Int.neg_tdiv, ← Int.ofNat_tdiv]
    generalize hq : w / k = q at h3 ⊢
    have h4 : ((q * N : Nat) : Int) < ((w * m : Nat) : Int) := by omega
    have h5 : ((w * m : Nat) : Int) ≤ (((q + 1) * N : Nat) : Int) := by omega
    have h6 : -(w : Int) * m / N = -((q : Int) + 1) := by
      apply Int.le_antisymm
      · apply Int.le_of_lt_add_one
        apply Int.ediv_lt_of_lt_mul (by omega)
        rw [Int.neg_mul, ← Int.natCast_mul]
        rw [show (-((q : Int) + 1) + 1) * N = -((q * N : Nat) : Int) by
          rw [show -((q : Int) + 1) + 1 = -(q : Int) by omega, Int.neg_mul, Int.natCast_mul]]
        omega
      · apply Int.le_ediv_of_mul_le (by omega)
        rw [Int.neg_mul, Int.neg_mul, ← Int.natCast_mul]
        rw [show ((q : Int) + 1) * N = (((q + 1) * N : Nat) : Int) by rw [Int.natCast_mul, Int.natCast_add]; rfl]
        omega
    rw [h6]; omega
  · obtain ⟨w, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ x by omega)
    rw [ite_eq_right h0, ← Int.natCast_mul, ← Int.natCast_ediv, ← Int.ofNat_tdiv,
      magic_nat hN hk (show w < p by omega) (Nat.le_of_lt h1) h2]
    omega

theorem shr_opt {ρ : SymEnv} {op : A64Leaf.SymBin} {e : SymExpr} {j : Nat} (hj : j < 64) (hop : op = .lsr ∨ op = .asr) :
    evalSymExpr ρ (Arith.shrOpt op e j) = evalSymExpr ρ (Arith.bin op .x e (.const (BitVec.ofNat 64 j))) := by
  unfold Arith.shrOpt
  split
  · rename_i h0
    subst h0
    rw [eval_bin]
    rcases hop with rfl | rfl <;>
      simp only [evalSymBin, A64.State.maskWidth, evalSymExpr, show (BitVec.ofNat 64 0).toNat % 64 = 0 from rfl] <;> simp
  · rfl

theorem lsr_nat {ρ : SymEnv} {e : SymExpr} {v j : Nat} (he : evalSymExpr ρ e = BitVec.ofNat 64 v) (hv : v < 2 ^ 64) (hj : j < 64) :
    evalSymExpr ρ (Arith.bin .lsr .x e (.const (BitVec.ofNat 64 j))) = BitVec.ofNat 64 (v / 2 ^ j) := by
  rw [eval_bin, he]
  simp only [evalSymBin, A64.State.maskWidth, evalSymExpr]
  rw [show (BitVec.ofNat 64 j).toNat % 64 = j by rw [BitVec.toNat_ofNat]; omega]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hv)]

theorem umulh_nat {ρ : SymEnv} {a : SymExpr} {x m : Nat} (ha : evalSymExpr ρ a = BitVec.ofNat 64 x) (hx : x < 2 ^ 64) (hm : m < 2 ^ 64) :
    evalSymExpr ρ (Arith.bin .umulh .x a (.const (BitVec.ofNat 64 m))) = BitVec.ofNat 64 (x * m / 2 ^ 64) ∧ x * m / 2 ^ 64 ≤ x := by
  constructor
  · rw [eval_bin, ha]
    simp only [evalSymBin, evalSymExpr]
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hm]
  · exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm (2 ^ 64)]; exact Nat.mul_le_mul_left _ (Nat.le_of_lt hm))

theorem quoAdd {ρ : SymEnv} {n sh r : Nat} {a t : SymExpr} {x k : Nat} (hx : x < 2 ^ n) (hx64 : x < 2 ^ 64) (hk : 0 < k)
    (ha : evalSymExpr ρ a = BitVec.ofNat 64 x) (ht : evalSymExpr ρ t = BitVec.ofNat 64 (x * r / 2 ^ 64)) (hle : x * r / 2 ^ 64 ≤ x)
    (hs : 1 ≤ sh ∧ sh < 64) (h1 : 2 ^ (64 + sh) ≤ (r + 2 ^ 64) * k) (h2 : ((r + 2 ^ 64) * k - 2 ^ (64 + sh)) * 2 ^ n ≤ 2 ^ (64 + sh)) :
    evalSymExpr ρ (Arith.shrOpt .lsr (Arith.bin .add .x t (Arith.bin .lsr .x (Arith.bin .sub .x a t) (.const (BitVec.ofNat 64 1)))) (sh - 1)) =
      BitVec.ofNat 64 (x / k) := by
  have hr := magic_nat (Nat.two_pow_pos _) hk hx h1 h2
  clear h1 h2
  have hM : x * (r + 2 ^ 64) / 2 ^ 64 = x * r / 2 ^ 64 + x := by
    rw [Nat.mul_add, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 64)]
  have hq : (x * r / 2 ^ 64 + x) / 2 ^ 1 / 2 ^ (sh - 1) = x / k := by
    rw [← hM, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← Nat.pow_add, ← Nat.pow_add, ← hr]
    congr 2
    omega
  clear hM hr
  generalize x * r / 2 ^ 64 = v at ht hle hq
  have hsub : evalSymExpr ρ (Arith.bin .sub .x a t) = BitVec.ofNat 64 (x - v) := by
    rw [eval_bin, ha, ht]
    apply BitVec.eq_of_toNat_eq
    simp only [evalSymBin, A64.State.maskWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hhalf := lsr_nat (j := 1) hsub (by omega) (by omega)
  have hsum : evalSymExpr ρ (Arith.bin .add .x t (Arith.bin .lsr .x (Arith.bin .sub .x a t) (.const (BitVec.ofNat 64 1)))) =
      BitVec.ofNat 64 ((v + x) / 2 ^ 1) := by
    rw [eval_bin, hhalf, ht]
    apply BitVec.eq_of_toNat_eq
    simp only [evalSymBin, A64.State.maskWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [shr_opt (by omega) (Or.inl rfl), lsr_nat hsum (by omega) (by omega), hq]

theorem hiMul_eval {ρ : SymEnv} {x86 : Bool} {op : A64Leaf.SymBin} {a : SymExpr} {c : BitVec 64} (hop : op = .umulh ∨ op = .smulh) :
    evalSymExpr ρ (Arith.hiMul x86 op a c) = evalSymExpr ρ (Arith.bin op .x a (.const c)) := by
  unfold Arith.hiMul
  split
  · rw [eval_bin, eval_bin]
    rcases hop with rfl | rfl
    · simp only [evalSymBin]; rw [Nat.mul_comm]
    · simp only [evalSymBin]; rw [Int.mul_comm]
  · rfl

theorem hiMul_nat {ρ : SymEnv} {x86 : Bool} {a : SymExpr} {x m : Nat} (ha : evalSymExpr ρ a = BitVec.ofNat 64 x) (hx : x < 2 ^ 64)
    (hm : m < 2 ^ 64) :
    evalSymExpr ρ (Arith.hiMul x86 .umulh a (BitVec.ofNat 64 m)) = BitVec.ofNat 64 (x * m / 2 ^ 64) ∧ x * m / 2 ^ 64 ≤ x := by
  rw [hiMul_eval (Or.inl rfl)]
  exact umulh_nat ha hx hm

theorem quoU_eval {ρ : SymEnv} {x86 : Bool} {n : Nat} {a q : SymExpr} {x k : Nat} (hx : x < 2 ^ n) (hx64 : x < 2 ^ 64) (hk : 0 < k)
    (ha : evalSymExpr ρ a = BitVec.ofNat 64 x) (h : Arith.quoU x86 n a k = some q) : evalSymExpr ρ q = BitVec.ofNat 64 (x / k) := by
  unfold Arith.quoU at h
  dsimp only at h
  generalize (Arith.chooseMul k n).1 = m at h
  generalize (Arith.chooseMul k n).2 = sh at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hm, hs⟩, h1⟩, h2⟩ := hc
    cases h
    have hu := hiMul_nat (x86 := x86) ha hx64 hm
    rw [shr_opt hs (Or.inl rfl), lsr_nat hu.1 (Nat.lt_of_le_of_lt hu.2 hx64) hs, Nat.div_div_eq_div_mul, ← Nat.pow_add]
    rw [magic_nat (Nat.two_pow_pos _) hk hx h1 h2]
  · split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨hlo, hm⟩, hs⟩, h1⟩, h2⟩ := hc
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hlo
      rw [Nat.add_sub_cancel] at h
      cases h
      have hu := hiMul_nat (x86 := x86) (m := r) ha hx64 (by omega)
      exact quoAdd hx hx64 hk ha hu.1 hu.2 hs h1 h2
    · cases h

theorem smulh_int {x m : Int} (hx : -9223372036854775808 ≤ x ∧ x < 9223372036854775808) (hm : 0 ≤ m ∧ m < 9223372036854775808) :
    evalSymBin .smulh .x (BitVec.ofInt 64 x) (BitVec.ofInt 64 m) = BitVec.ofInt 64 (x * m / 18446744073709551616) := by
  simp only [evalSymBin]
  rw [toInt_of hx.1 hx.2, toInt_of (by omega) hm.2]
  have h := mul_abs (x := x) (y := m) (B := 9223372036854775808) (by omega) (by omega)
  generalize x * m = p at h ⊢
  simp only [Nat.reduceMul] at h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, BitVec.toNat_ofInt, Nat.shiftRight_eq_div_pow]
  simp only [Nat.reducePow, Int.cast_ofNat_Int]
  omega

theorem sign_bit {ρ : SymEnv} {a : SymExpr} {x : Int} (hx : -9223372036854775808 ≤ x ∧ x < 9223372036854775808)
    (ha : evalSymExpr ρ a = BitVec.ofInt 64 x) :
    evalSymExpr ρ (Arith.bin .lsr .x a (.const 63#64)) = BitVec.ofInt 64 (if x < 0 then 1 else 0) := by
  rw [eval_bin, ha]
  simp only [evalSymBin, A64.State.maskWidth, evalSymExpr]
  rw [show (63#64 : BitVec 64).toNat % 64 = 63 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  simp only [Nat.reducePow, Int.cast_ofNat_Int]
  split <;> omega

theorem signFix_eval {ρ : SymEnv} {x86 : Bool} {a q : SymExpr} {x z : Int}
    (hx : -9223372036854775808 ≤ x ∧ x < 9223372036854775808) (ha : evalSymExpr ρ a = BitVec.ofInt 64 x)
    (hq : evalSymExpr ρ q = BitVec.ofInt 64 z) :
    evalSymExpr ρ (Arith.signFix x86 q a) = BitVec.ofInt 64 (z - (if x < 0 then -1 else 0)) := by
  unfold Arith.signFix
  split
  · rw [add_x hq (sign_bit hx ha)]
    congr 1
    split <;> omega
  · have hsg := asr_x (b := .const 63#64) (k := 63) ha hx rfl (by decide)
    have hsgn : x / 2 ^ 63 = if x < 0 then -1 else 0 := by simp only [Int.reducePow]; split <;> omega
    rw [hsgn] at hsg
    exact sub_x hq hsg

theorem quoS_eval {ρ : SymEnv} {x86 : Bool} {n : Nat} {a q : SymExpr} {x : Int} {k : Nat} (hx : -((2 ^ (n - 1) : Nat) : Int) ≤ x ∧ x < ((2 ^ (n - 1) : Nat) : Int))
    (hx64 : -9223372036854775808 ≤ x ∧ x < 9223372036854775808) (hk : 0 < k)
    (ha : evalSymExpr ρ a = BitVec.ofInt 64 x) (h : Arith.quoS x86 n a k = some q) : evalSymExpr ρ q = BitVec.ofInt 64 (x.tdiv k) := by
  unfold Arith.quoS at h
  dsimp only at h
  generalize (Arith.chooseMul k (n - 1)).1 = m at h
  generalize (Arith.chooseMul k (n - 1)).2 = sh at h
  split at h
  rotate_left
  · cases h
  rename_i hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hm, hs⟩, h1⟩, h2⟩ := hc
  cases h
  have hm' : m < 9223372036854775808 := by simpa using hm
  have h0 : evalSymExpr ρ (Arith.hiMul x86 .smulh a (BitVec.ofNat 64 m)) = BitVec.ofInt 64 (x * m / 18446744073709551616) := by
    rw [hiMul_eval (Or.inr rfl), eval_bin, ha]
    simp only [evalSymExpr]
    rw [← BitVec.ofInt_natCast, smulh_int hx64 ⟨by omega, by omega⟩]
  have hr : -9223372036854775808 ≤ x * m / 18446744073709551616 ∧ x * m / 18446744073709551616 < 9223372036854775808 := by
    have h := mul_abs (x := x) (y := (m : Int)) (B := 9223372036854775808) (by omega) (by omega)
    generalize x * (m : Int) = p at h ⊢
    simp only [Nat.reduceMul] at h
    omega
  have hq := asr_x (b := .const (BitVec.ofNat 64 sh)) (k := sh) h0 hr (by simp only [evalSymExpr, BitVec.toNat_ofNat]; omega) hs
  rw [← shr_opt hs (Or.inr rfl)] at hq
  rw [signFix_eval hx64 ha hq]
  congr 1
  rw [← magic_int (Nat.two_pow_pos (64 + sh)) hk hx h1 h2]
  congr 1
  rw [show (18446744073709551616 : Int) = ((2 ^ 64 : Nat) : Int) from rfl, pow_cast, Int.ediv_ediv_of_nonneg (by omega),
    ← Int.natCast_mul, ← Nat.pow_add]

theorem mul_nat {ρ : SymEnv} {a : SymExpr} {x m : Nat} (ha : evalSymExpr ρ a = BitVec.ofNat 64 x) :
    evalSymExpr ρ (Arith.bin .mul .x a (.const (BitVec.ofNat 64 m))) = BitVec.ofNat 64 (x * m) := by
  rw [eval_bin, ha]
  simp only [evalSymBin, A64.State.maskWidth, evalSymExpr]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ← Nat.mul_mod]

theorem quoU32_eval {ρ : SymEnv} {n : Nat} {a q : SymExpr} {x k : Nat} (hx : x < 2 ^ n) (hx32 : x < 2 ^ 32) (hk : 0 < k)
    (ha : evalSymExpr ρ a = BitVec.ofNat 64 x) (h : Arith.quoU32 n a k = some q) : evalSymExpr ρ q = BitVec.ofNat 64 (x / k) := by
  unfold Arith.quoU32 at h
  dsimp only at h
  generalize (Arith.chooseMul32 k n).1 = m at h
  generalize (Arith.chooseMul32 k n).2 = sh at h
  split at h
  rotate_left
  · cases h
  rename_i hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hs, h1⟩, h2⟩ := hc
  have hr := magic_nat (Nat.two_pow_pos _) hk hx h1 h2
  split at h
  · rename_i hm
    cases h
    have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h
        rw [Nat.zero_mul] at h1
        exact absurd h1 (Nat.not_le_of_lt (Nat.two_pow_pos _))
      · exact h
    have hxm : x * m < 2 ^ 64 :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hx hm0) (by rw [Nat.mul_comm]; exact hm)
    rw [lsr_nat (mul_nat ha) hxm (by omega), hr]
  · split at h
    rotate_left
    · cases h
    rename_i hc
    obtain ⟨_, hlo, hhi⟩ := hc
    cases h
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hlo
    rw [Nat.add_sub_cancel]
    clear h1 h2
    have hr32 : r < 2 ^ 32 := by omega
    have hxr : x * r < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt_succ hx32) (Nat.le_of_lt_succ hr32)) (by decide)
    have hv : x * r / 2 ^ 32 ≤ x := Nat.div_le_of_le_mul (by rw [Nat.mul_comm (2 ^ 32)]; exact Nat.mul_le_mul_left _ (Nat.le_of_lt hr32))
    have hM : x * (r + 2 ^ 32) / 2 ^ 32 = x * r / 2 ^ 32 + x := by
      rw [Nat.mul_add, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 32)]
    have hq : (x * r / 2 ^ 32 + x) / 2 ^ sh = x / k := by
      rw [← hM, Nat.div_div_eq_div_mul, ← Nat.pow_add, hr]
    have ht := lsr_nat (j := 32) (mul_nat (m := r) ha) hxr (by omega)
    clear hM hr
    generalize x * r / 2 ^ 32 = v at hv hq ht
    have hsum : evalSymExpr ρ (Arith.bin .add .x (Arith.bin .lsr .x (Arith.bin .mul .x a (.const (BitVec.ofNat 64 r)))
        (.const (BitVec.ofNat 64 32))) a) = BitVec.ofNat 64 (v + x) := by
      rw [eval_bin, ht, ha]
      simp only [evalSymBin, A64.State.maskWidth]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [lsr_nat hsum (by omega) (by omega), hq]

theorem quoS32_eval {ρ : SymEnv} {n : Nat} {a q : SymExpr} {x : Int} {k : Nat} (hx : -((2 ^ (n - 1) : Nat) : Int) ≤ x ∧ x < ((2 ^ (n - 1) : Nat) : Int))
    (hx32 : -2147483648 ≤ x ∧ x < 2147483648) (hk : 0 < k)
    (ha : evalSymExpr ρ a = BitVec.ofInt 64 x) (h : Arith.quoS32 n a k = some q) : evalSymExpr ρ q = BitVec.ofInt 64 (x.tdiv k) := by
  unfold Arith.quoS32 at h
  dsimp only at h
  generalize (Arith.chooseMul32 k (n - 1)).1 = m at h
  generalize (Arith.chooseMul32 k (n - 1)).2 = sh at h
  split at h
  rotate_left
  · cases h
  rename_i hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hm, hs⟩, h1⟩, h2⟩ := hc
  cases h
  have hm' : m < 4294967296 := by simpa using hm
  have hr : -9223372036854775808 ≤ x * m ∧ x * m < 9223372036854775808 := by
    have h : (x * (m : Int)).natAbs ≤ 2147483648 * 4294967295 := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul (by omega) (by omega)
    generalize x * (m : Int) = p at h ⊢
    simp only [Nat.reduceMul] at h
    omega
  have hp := mul_x (b := .const (BitVec.ofNat 64 m)) ha (BitVec.ofInt_natCast 64 m).symm
  have hq := asr_x (b := .const (BitVec.ofNat 64 (32 + sh))) (k := 32 + sh) hp hr (by simp only [evalSymExpr, BitVec.toNat_ofNat]; omega) (by omega)
  rw [signFix_eval (by omega) ha hq]
  congr 1
  rw [← magic_int (Nat.two_pow_pos (32 + sh)) hk hx h1 h2, pow_cast]

theorem subMul_eval {ρ : SymEnv} {x86 : Bool} {a q : SymExpr} {c : BitVec 64} :
    evalSymExpr ρ (Arith.subMul x86 a q c) = evalSymExpr ρ (Arith.bin .sub .x a (.bin .mul .x q (.const c))) := by
  unfold Arith.subMul
  split
  · rw [eval_bin, eval_bin]
    simp only [evalSymExpr, evalSymBin, A64.State.maskWidth]
    rw [BitVec.mul_neg, BitVec.add_comm, BitVec.sub_eq_add_neg]
  · rfl

theorem divMagic_good {ρ : SymEnv} {x86 rem s : Bool} {n : Nat} {a : SymExpr} {c : BitVec 64} {x y : Int} {o : Out} (hn : Bits n)
    (ha : evalSymExpr ρ a = BitVec.ofInt 64 x) (hc : evalSymExpr ρ (.const c) = BitVec.ofInt 64 y)
    (hx : (Ir.IT.mk s n).fits x = true) (hy : (Ir.IT.mk s n).fits y = true)
    (h : Arith.divMagic x86 rem s n a c = some o) : Good ρ ⟨s, n⟩ (divRes ⟨s, n⟩ rem x y) o := by
  have hcy : c = BitVec.ofInt 64 y := hc
  have hxr := range64u hn hx
  have hyr := range64u hn hy
  unfold Arith.divMagic at h
  split at h
  rotate_left
  · cases h
  rename_i hk
  have hyk : y = ((c.toNat : Nat) : Int) := by
    have := congrArg BitVec.toNat hcy
    rw [BitVec.toNat_ofInt] at this
    simp only [Nat.reducePow, Int.cast_ofNat_Int] at this
    omega
  rw [Option.map_eq_some_iff] at h
  obtain ⟨q, hq, rfl⟩ := h
  have hqe : evalSymExpr ρ q = BitVec.ofInt 64 (x.tdiv y) := by
    unfold Arith.quoOf at hq
    cases s
    · simp only [Bool.false_eq_true, ite_false] at hq
      obtain ⟨m, rfl, hm, hm64⟩ := nat_of hn hx
      rw [hyk, ← Int.ofNat_tdiv, BitVec.ofInt_natCast]
      split at hq
      · rename_i hw
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hw
        have hm32 : m < 2 ^ 32 := by
          rcases hn.or with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hw.2 | omega
        exact quoU32_eval hm hm32 (by omega) (by rw [ha, BitVec.ofInt_natCast]) hq
      · exact quoU_eval hm (by omega) (by omega) (by rw [ha, BitVec.ofInt_natCast]) hq
    · simp only [ite_true] at hq
      rw [hyk]
      have h64 := range64 hn hx
      rw [fits_iff] at hx
      simp only [ite_true] at hx
      split at hq
      · rename_i hw
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hw
        have h32 : -2147483648 ≤ x ∧ x < 2147483648 := by
          rcases hn.or with rfl | rfl | rfl | rfl <;> simp only [Nat.reduceSub, Int.reducePow] at hx <;>
            first | exact absurd rfl hw.2 | omega
        simp only [pow_cast] at hx
        exact quoS32_eval hx h32 (by omega) ha hq
      · simp only [pow_cast] at hx
        exact quoS_eval hx h64 (by omega) ha hq
  have hf : (Ir.IT.mk s n).fits (x.tdiv y) = true := by
    cases s
    · obtain ⟨m, rfl, hm, _⟩ := nat_of hn hx
      rw [hyk, ← Int.ofNat_tdiv, fits_iff]
      simp only [Bool.false_eq_true, ite_false, pow_cast]
      have := Nat.lt_of_le_of_lt (Nat.div_le_self m c.toNat) hm
      generalize m / c.toNat = q at this ⊢
      omega
    · rw [tdiv_fits hn hx (by omega), show decide (y = -1) = false from decide_eq_false (by omega), Bool.and_false, Bool.not_false]
  unfold divRes
  rw [ite_eq_right (by omega)]
  simp only [hf, ite_true, Good, firstTrap]
  cases rem
  · exact ⟨trivial, hqe, hf⟩
  · refine ⟨trivial, ?_, tmod_fits hx (fun _ => by omega)⟩
    simp only [ite_true]
    rw [subMul_eval]
    exact msub ha hc hqe

theorem hiMul_le {m : Nat} {x86 : Bool} {op : A64Leaf.SymBin} {a : SymExpr} (ha : exprMemLe m a) (c : BitVec 64) :
    exprMemLe m (Arith.hiMul x86 op a c) := by
  unfold Arith.hiMul
  split
  · exact ArithMem.bin_le _ _ (exprMemLe_const _) ha
  · exact ArithMem.bin_le _ _ ha (exprMemLe_const _)

theorem signFix_le {m : Nat} {x86 : Bool} {a q : SymExpr} (ha : exprMemLe m a) (hq : exprMemLe m q) :
    exprMemLe m (Arith.signFix x86 q a) := by
  unfold Arith.signFix
  split <;> exact ArithMem.bin_le _ _ hq (ArithMem.bin_le _ _ ha (exprMemLe_const _))

theorem quoU32_le {m n k : Nat} {a q : SymExpr} (ha : exprMemLe m a) (h : Arith.quoU32 n a k = some q) : exprMemLe m q := by
  have hb := fun op v w => ArithMem.bin_le (m := m) op .x (ArithMem.bin_le .mul .x ha (exprMemLe_const v)) (exprMemLe_const w)
  unfold Arith.quoU32 at h
  dsimp only at h
  split at h
  · split at h
    · cases h; exact hb _ _ _
    · split at h
      · cases h; exact ArithMem.bin_le _ _ (ArithMem.bin_le _ _ (hb _ _ _) ha) (exprMemLe_const _)
      · cases h
  · cases h

theorem quoS32_le {m n k : Nat} {a q : SymExpr} (ha : exprMemLe m a) (h : Arith.quoS32 n a k = some q) : exprMemLe m q := by
  unfold Arith.quoS32 at h
  dsimp only at h
  split at h
  · cases h
    exact signFix_le ha (ArithMem.bin_le _ _ (ArithMem.bin_le _ _ ha (exprMemLe_const _)) (exprMemLe_const _))
  · cases h

theorem quoU_le {m n k : Nat} {x86 : Bool} {a q : SymExpr} (ha : exprMemLe m a) (h : Arith.quoU x86 n a k = some q) : exprMemLe m q := by
  have hs : ∀ op e j, exprMemLe m e → exprMemLe m (Arith.shrOpt op e j) := by
    intro op e j he
    unfold Arith.shrOpt
    split
    · exact he
    · exact ArithMem.bin_le _ _ he (exprMemLe_const _)
  have ht := fun v => hiMul_le (m := m) (x86 := x86) (op := .umulh) ha v
  unfold Arith.quoU at h
  dsimp only at h
  split at h
  · cases h; exact hs _ _ _ (ht _)
  · split at h
    · cases h
      exact hs _ _ _ (ArithMem.bin_le _ _ (ht _) (ArithMem.bin_le _ _ (ArithMem.bin_le _ _ ha (ht _)) (exprMemLe_const _)))
    · cases h

theorem quoS_le {m n k : Nat} {x86 : Bool} {a q : SymExpr} (ha : exprMemLe m a) (h : Arith.quoS x86 n a k = some q) : exprMemLe m q := by
  have hs : ∀ op e j, exprMemLe m e → exprMemLe m (Arith.shrOpt op e j) := by
    intro op e j he
    unfold Arith.shrOpt
    split
    · exact he
    · exact ArithMem.bin_le _ _ he (exprMemLe_const _)
  unfold Arith.quoS at h
  dsimp only at h
  split at h
  · cases h
    exact signFix_le ha (hs _ _ _ (hiMul_le ha _))
  · cases h

theorem divMagic_le {m n : Nat} {x86 rem s : Bool} {a : SymExpr} {c : BitVec 64} {o : Out} (ha : exprMemLe m a)
    (h : Arith.divMagic x86 rem s n a c = some o) : OutLe m o := by
  unfold Arith.divMagic at h
  split at h
  · rw [Option.map_eq_some_iff] at h
    obtain ⟨q, hq, rfl⟩ := h
    have hqm : exprMemLe m q := by
      unfold Arith.quoOf at hq
      split at hq <;> split at hq
      · exact quoS32_le ha hq
      · exact quoU32_le ha hq
      · exact quoS_le ha hq
      · exact quoU_le ha hq
    apply ArithMem.free_le
    split
    · unfold Arith.subMul
      split
      · exact ArithMem.bin_le _ _ (exprMemLe_bin _ _ hqm (exprMemLe_const _)) ha
      · exact ArithMem.bin_le _ _ ha (exprMemLe_bin _ _ hqm (exprMemLe_const _))
    · exact hqm
  · cases h

end ArithMagic

end Leaf
