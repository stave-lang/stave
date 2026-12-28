import Leaf.ArithDiv

set_option autoImplicit false

namespace Leaf

open A64Leaf (SymExpr SymCond SymEnv evalSymExpr evalSymCond evalSymBin evalSymCmp evalSymUn eval_simpConst
  sextBv zextBv int_wrap_fits)
open ArithInt ArithBin ArithMul ArithDiv

namespace ArithShift

theorem mask_le (wd : A64.Width) (v : BitVec 64) : (A64.State.maskWidth wd v).toNat ≤ v.toNat := by
  cases wd
  · simp only [A64.State.maskWidth, BitVec.toNat_setWidth]
    have := v.isLt; omega
  · exact Nat.le_refl _

theorem below_sound {ρ : SymEnv} {n : Nat} : ∀ (e : SymExpr), Arith.below n e = true → (evalSymExpr ρ e).toNat < n
  | .const v, h => by simpa [Arith.below, evalSymExpr] using h
  | .bin op wd a b, h => by
    cases op <;> simp only [Arith.below, Bool.false_eq_true, Bool.or_eq_true] at h
    simp only [evalSymExpr, evalSymBin]
    refine Nat.lt_of_le_of_lt (mask_le _ _) ?_
    rw [BitVec.toNat_and]
    rcases h with h | h
    · exact Nat.lt_of_le_of_lt (Nat.le_trans Nat.and_le_left (mask_le _ _)) (below_sound a h)
    · exact Nat.lt_of_le_of_lt (Nat.le_trans Nat.and_le_right (mask_le _ _)) (below_sound b h)
  | .un op wd a, h => by
    cases op <;> simp only [Arith.below, Bool.false_eq_true] at h
    simp only [evalSymExpr, evalSymUn]
    have hb := below_sound (ρ := ρ) a h
    refine Nat.lt_of_le_of_lt (mask_le _ _) (Nat.lt_of_le_of_lt ?_ hb)
    unfold zextBv
    split
    · exact Nat.le_refl _
    · rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
      exact Nat.le_trans (Nat.mod_le _ _) (Nat.mod_le _ _)
  | .var _, h => by simp only [Arith.below, Bool.false_eq_true] at h
  | .extr _ _ _ _, h => by simp only [Arith.below, Bool.false_eq_true] at h
  | .ite _ _ _, h => by simp only [Arith.below, Bool.false_eq_true] at h
  | .load _ _ _ _ _, h => by simp only [Arith.below, Bool.false_eq_true] at h

theorem div_bounds {x p : Int} (hp : 1 ≤ p) : (0 ≤ x → 0 ≤ x / p ∧ x / p ≤ x) ∧ (x < 0 → x ≤ x / p ∧ x / p < 0) := by
  constructor
  · intro h
    exact ⟨Int.ediv_nonneg h (by omega), Int.ediv_le_self p h⟩
  · intro h
    refine ⟨?_, Int.ediv_neg_of_neg_of_pos h (by omega)⟩
    rw [Int.le_ediv_iff_mul_le (by omega)]
    have h1 := Int.mul_le_mul_of_nonneg_left hp (show 0 ≤ -x by omega)
    rw [Int.neg_mul, Int.neg_mul] at h1
    omega

theorem shr_fits {s : Bool} {n k : Nat} {x : Int} (hx : (Ir.IT.mk s n).fits x = true) :
    (Ir.IT.mk s n).fits (x / 2 ^ k) = true := by
  have hp : (1 : Int) ≤ 2 ^ k := by
    have : 0 < 2 ^ k := Nat.two_pow_pos k
    rw [show ((2 : Int) ^ k) = ((2 ^ k : Nat) : Int) by rw [Int.natCast_pow]; rfl]
    omega
  have hb := div_bounds (x := x) hp
  rw [fits_iff] at hx ⊢
  cases s
  · simp only [Bool.false_eq_true, ite_false] at hx ⊢
    have := hb.1 hx.1
    omega
  · simp only [ite_true] at hx ⊢
    by_cases h0 : 0 ≤ x
    · have := hb.1 h0; omega
    · have := hb.2 (by omega); omega

theorem lsr_x {ρ : SymEnv} {a b : SymExpr} {x : Int} {k : Nat} (ha : evalSymExpr ρ a = BitVec.ofInt 64 x)
    (hx : 0 ≤ x ∧ x < 18446744073709551616) (hb : (evalSymExpr ρ b).toNat = k) (hk : k < 64) :
    evalSymExpr ρ (Arith.bin .lsr .x a b) = BitVec.ofInt 64 (x / 2 ^ k) := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hx.1
  rw [eval_bin]
  simp only [evalSymBin, A64.State.maskWidth, ha, hb]
  rw [show ((2 : Int) ^ k) = ((2 ^ k : Nat) : Int) by rw [Int.natCast_pow]; rfl, ← Int.natCast_ediv,
    BitVec.ofInt_natCast, BitVec.ofInt_natCast, Nat.mod_eq_of_lt hk]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hm : m < 2 ^ 64 := by simp only [Nat.reducePow]; omega
  rw [Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hm)]

theorem asr_x {ρ : SymEnv} {a b : SymExpr} {x : Int} {k : Nat} (ha : evalSymExpr ρ a = BitVec.ofInt 64 x)
    (hx : -9223372036854775808 ≤ x ∧ x < 9223372036854775808) (hb : (evalSymExpr ρ b).toNat = k) (hk : k < 64) :
    evalSymExpr ρ (Arith.bin .asr .x a b) = BitVec.ofInt 64 (x / 2 ^ k) := by
  rw [eval_bin]
  simp only [evalSymBin, A64.State.maskWidth, ha, hb]
  rw [Nat.mod_eq_of_lt hk]
  apply BitVec.eq_of_toInt_eq
  have hf := shr_fits (s := true) (n := 64) (k := k) (x := x) (by rw [fits_iff]; simpa using hx)
  rw [fits_iff] at hf
  simp only [ite_true, Nat.reduceSub, Int.reducePow] at hf
  rw [BitVec.toInt_sshiftRight, toInt_of hx.1 hx.2, Int.shiftRight_eq_div_pow, toInt_of]
  · rw [show ((2 : Int) ^ k) = ((2 ^ k : Nat) : Int) by rw [Int.natCast_pow]; rfl]
  · exact hf.1
  · exact hf.2

theorem lsr_w {ρ : SymEnv} {a b : SymExpr} {x : Int} {k : Nat} (ha : (evalSymExpr ρ a).setWidth 32 = BitVec.ofInt 32 x)
    (hx : 0 ≤ x ∧ x < 4294967296) (hb : (A64.State.maskWidth .w (evalSymExpr ρ b)).toNat = k) (hk : k < 32) :
    evalSymExpr ρ (Arith.bin .lsr .w a b) = BitVec.ofInt 64 (x / 2 ^ k) := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hx.1
  rw [eval_bin]
  simp only [evalSymBin, hb]
  rw [low_mask, ha, show ((2 : Int) ^ k) = ((2 ^ k : Nat) : Int) by rw [Int.natCast_pow]; rfl, ← Int.natCast_ediv,
    BitVec.ofInt_natCast, BitVec.ofInt_natCast, Nat.mod_eq_of_lt hk]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hm : m < 2 ^ 32 := by simp only [Nat.reducePow]; omega
  have hq := Nat.lt_of_le_of_lt (Nat.div_le_self m (2 ^ k)) hm
  rw [Nat.mod_eq_of_lt hm]

theorem mask_low (e : SymExpr) (ρ : SymEnv) :
    A64.State.maskWidth .w (evalSymExpr ρ (Arith.low e)) = A64.State.maskWidth .w (evalSymExpr ρ e) := by
  rw [eval_low]
  simp only [A64.State.maskWidth]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  omega

theorem low_of_eq {ρ : SymEnv} {e : SymExpr} {x : Int} (he : evalSymExpr ρ e = BitVec.ofInt 64 x)
    (hx : 0 ≤ x ∧ x < 4294967296) : evalSymExpr ρ (Arith.low e) = BitVec.ofInt 64 x := by
  rw [eval_low, mask_of_low (lowOf he), W_of hx.1 hx.2]

def shRes (shr : Bool) (t : Ir.IT) (x : Int) (k : Nat) : Int := if shr then x / 2 ^ k else t.wrap (x * 2 ^ k)

theorem shRes_fits {shr s : Bool} {n k : Nat} {x : Int} (hn : Bits n) (hx : (Ir.IT.mk s n).fits x = true) :
    (Ir.IT.mk s n).fits (shRes shr ⟨s, n⟩ x k) = true := by
  cases shr
  · exact int_wrap_fits _ (Bits.pos hn) _
  · exact shr_fits hx

theorem shiftE_eval {ρ : SymEnv} {shr s : Bool} {n k : Nat} {a b : SymExpr} {x : Int} (hn : Bits n)
    (ha : evalSymExpr ρ a = BitVec.ofInt 64 x) (hx : (Ir.IT.mk s n).fits x = true)
    (hb : (evalSymExpr ρ b).toNat = k) (hk : k < n) :
    evalSymExpr ρ (Arith.shiftE shr s false n a b) = BitVec.ofInt 64 (shRes shr ⟨s, n⟩ x k) := by
  have hk64 : k < 64 := by have := hn.or; omega
  unfold Arith.shiftE Arith.shiftOp shRes
  cases shr
  · simp only [Bool.false_eq_true, ite_false]
    exact norm_wrap hn (Or.inl (lsl_x ha hb hk64))
  · cases s
    · simp only [ite_true, Bool.false_eq_true, ite_false]
      have hr := range64u hn hx
      rw [fits_iff] at hx
      simp only [Bool.false_eq_true, ite_false] at hx
      exact lsr_x ha ⟨hx.1, hr.2⟩ hb hk64
    · simp only [ite_true, Bool.false_eq_true, ite_false]
      exact asr_x ha (range64 hn hx) hb hk64

theorem shiftVal_eval {ρ : SymEnv} {x86 shr s cst : Bool} {n k : Nat} {a b : SymExpr} {x : Int} (hn : Bits n)
    (ha : evalSymExpr ρ a = BitVec.ofInt 64 x) (hx : (Ir.IT.mk s n).fits x = true)
    (hb : (evalSymExpr ρ b).toNat = k) (hk : k < n) :
    evalSymExpr ρ (Arith.shiftVal x86 shr s cst n a b) = BitVec.ofInt 64 (shRes shr ⟨s, n⟩ x k) := by
  have hk64 : k < 64 := by have := hn.or; omega
  have hE := shiftE_eval (shr := shr) hn ha hx hb hk
  unfold Arith.shiftVal
  by_cases h1 : n = 32 ∧ s = false
  · obtain ⟨rfl, rfl⟩ := h1
    simp only [and_self, ite_true]
    have hfr := shRes_fits (shr := shr) (k := k) hn hx
    have hx' := hx
    rw [fits_iff] at hx' hfr
    simp only [Bool.false_eq_true, ite_false, Int.reducePow] at hx' hfr
    have hbm : (A64.State.maskWidth .w (evalSymExpr ρ b)).toNat = k := mask_small hb hk
    have core : ∀ a' b' : SymExpr, (evalSymExpr ρ a').setWidth 32 = BitVec.ofInt 32 x →
        (A64.State.maskWidth .w (evalSymExpr ρ b')).toNat = k →
        evalSymExpr ρ (Arith.low (Arith.bin (Arith.shiftOp shr false) .w a' b')) = BitVec.ofInt 64 (shRes shr ⟨false, 32⟩ x k) := by
      intro a' b' ha' hb'
      unfold Arith.shiftOp
      cases shr
      · simp only [Bool.false_eq_true, ite_false]
        have hv := lsl_w ha' hb' hk
        have hnw := norm_wrap (ρ := ρ) (s := false) (e := Arith.bin .lsl .w a' b') hn (Or.inr ⟨rfl, hv⟩)
        unfold Arith.norm at hnw
        rw [ite_eq_left (by omega), eval_simpConst] at hnw
        exact hnw
      · simp only [ite_true, Bool.false_eq_true, ite_false]
        exact low_of_eq (lsr_w ha' hx' hb' hk) hfr
    by_cases h2 : (shr && x86 && cst) = true
    · simp only [h2, ite_true]
      simp only [Bool.and_eq_true] at h2
      obtain ⟨⟨rfl, _⟩, _⟩ := h2
      exact lsr_x ha ⟨hx'.1, by omega⟩ hb hk64
    · simp only [h2, Bool.false_eq_true, ite_false]
      cases x86
      · simp only [Bool.false_eq_true, ite_false]
        refine core _ _ (lowLow (lowOf ha)) ?_
        cases cst
        · simp only [Bool.false_eq_true, ite_false]; rw [mask_low]; exact hbm
        · simp only [ite_true]; exact hbm
      · simp only [ite_true]
        exact core _ _ (lowOf ha) hbm
  · rw [ite_eq_right h1]
    split
    · rename_i h2
      obtain ⟨rfl, _, rfl, _⟩ := h2
      exact norm_wrap hn (Or.inr ⟨rfl, lsl_w (lowOf ha) (mask_small hb hk) hk⟩)
    · exact hE

theorem amount_of {s : Bool} {n : Nat} {y : Int} (hn : Bits n) (hy : -9223372036854775808 ≤ y ∧ y < 18446744073709551616) :
    (Ir.IT.mk s n).amount y =
      if (BitVec.ofInt 64 y).toNat < n then some (BitVec.ofInt 64 y).toNat else none := by
  have hN := hn.or
  unfold Ir.IT.amount
  dsimp only
  by_cases h0 : 0 ≤ y
  · have := toNat_of h0 hy.2
    have e : (BitVec.ofInt 64 y).toNat = y.toNat := by omega
    rw [e]
    by_cases h1 : y.toNat < n
    · rw [ite_eq_left (by omega), ite_eq_left h1]
    · rw [ite_eq_right (by omega), ite_eq_right h1]
  · have := toNat_neg hy.1 (by omega)
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]

def shRun (shr : Bool) (t : Ir.IT) (x y : Int) : Ir.Res :=
  match t.amount y with
  | some k => .ok (shRes shr t x k)
  | none => .trap .overflow

theorem run_shl (t : Ir.IT) (x y : Int) : Ir.Arith.run t .shl x y = shRun false t x y := by
  simp only [Ir.Arith.run, shRun, shRes, Bool.false_eq_true, ite_false]
  cases t.amount y <;> rfl

theorem run_shr (t : Ir.IT) (x y : Int) : Ir.Arith.run t .shr x y = shRun true t x y := by
  simp only [Ir.Arith.run, shRun, shRes, ite_true]
  cases t.amount y <;> rfl

theorem shiftStep_good {ρ : SymEnv} {x86 shr s : Bool} {n : Nat} {a b : SymExpr} {x y : Int} {o : Out} (hn : Bits n)
    (ha : evalSymExpr ρ a = BitVec.ofInt 64 x) (hb : evalSymExpr ρ b = BitVec.ofInt 64 y)
    (hx : (Ir.IT.mk s n).fits x = true) (hy : -9223372036854775808 ≤ y ∧ y < 18446744073709551616)
    (h : Arith.shiftStep x86 shr s n a b = some o) : Good ρ ⟨s, n⟩ (shRun shr ⟨s, n⟩ x y) o := by
  unfold shRun
  rw [amount_of hn hy, ← hb]
  unfold Arith.shiftStep at h
  split at h
  · rename_i c hc
    obtain rfl := litOf_some hc
    have hce : (evalSymExpr ρ (.const c)).toNat = c.toNat := rfl
    split at h
    · rename_i hlt
      cases h
      rw [hce, ite_eq_left hlt]
      refine ⟨rfl, ?_, shRes_fits hn hx⟩
      dsimp only
      split
      · rename_i h0
        subst h0
        rw [show (0#64).toNat = 0 from rfl]
        unfold shRes
        rw [Int.pow_zero, Int.mul_one, Int.ediv_one, wrap_fits hn hx, ite_self]
        exact ha
      · exact shiftVal_eval hn ha hx rfl hlt
    · rename_i hlt
      cases h
      rw [hce, ite_eq_right hlt]
      rfl
  · have hgood : ∀ v, evalSymExpr ρ v = evalSymExpr ρ (Arith.shiftVal x86 shr s false n a b) →
        (evalSymExpr ρ b).toNat < n → evalSymExpr ρ v = BitVec.ofInt 64 (shRes shr ⟨s, n⟩ x (evalSymExpr ρ b).toNat) := by
      intro v hv hlt
      rw [hv]
      exact shiftVal_eval hn ha hx rfl hlt
    dsimp only at h
    split at h
    · rename_i hbel
      cases h
      simp only [Bool.and_eq_true] at hbel
      have hlt := below_sound (ρ := ρ) b hbel.2
      rw [ite_eq_left hlt]
      exact ⟨rfl, hgood _ rfl hlt, shRes_fits hn hx⟩
    · cases h
      have hcond : evalSymCond ρ (.cmp .ule .x (.const (BitVec.ofNat 64 n)) b) = decide (n ≤ (evalSymExpr ρ b).toNat) := by
        simp only [evalSymCond, evalSymCmp, evalSymExpr, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by have := hn.or; omega)]
      by_cases hlt : (evalSymExpr ρ b).toNat < n
      · rw [ite_eq_left hlt]
        refine ⟨?_, hgood _ rfl hlt, shRes_fits hn hx⟩
        simp only [Arith.over, firstTrap, hcond, decide_eq_true_eq]
        rw [ite_eq_right (by omega)]
      · rw [ite_eq_right hlt]
        simp only [Good, Arith.over, firstTrap, hcond, decide_eq_true_eq]
        rw [ite_eq_left (by omega)]

theorem wrap_mod {s : Bool} {n : Nat} {z w : Int} (h : z % (2 ^ n : Nat) = w % (2 ^ n : Nat)) :
    (Ir.IT.mk s n).wrap z = (Ir.IT.mk s n).wrap w := by
  have hr : (Ir.IT.mk s n).rep z = (Ir.IT.mk s n).rep w := by
    change (z % (2 ^ n : Nat)).toNat = (w % (2 ^ n : Nat)).toNat
    rw [h]
  unfold Ir.IT.wrap
  simp only [hr]

theorem neg_w {ρ : SymEnv} {e : SymExpr} {z : Int} (he : evalSymExpr ρ e = BitVec.ofInt 64 z) :
    evalSymExpr ρ (.un .neg .w e) = BitVec.ofInt 64 ((-z) % 4294967296) := by
  simp only [evalSymExpr, evalSymUn, A64.State.maskWidth, he]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofInt, BitVec.toNat_ofNat, Nat.reducePow, Int.cast_ofNat_Int]
  omega

theorem negX64_good {ρ : SymEnv} {n : Nat} {a : SymExpr} {x : Int} (hn' : n = 8 ∨ n = 16 ∨ n = 32) (hn : Bits n)
    (ha : evalSymExpr ρ a = BitVec.ofInt 64 x) (hx : (Ir.IT.mk true n).fits x = true) :
    Good ρ ⟨true, n⟩ ((Ir.IT.mk true n).keep (-x)) (Arith.over (Arith.norm true n (.un .neg .w (Arith.ext false n a)))
      (.cmp .eq .w (Arith.ext false n a) (.const (BitVec.ofNat 64 (2 ^ (n - 1)))))) := by
  have he : evalSymExpr ρ (Arith.ext false n a) = BitVec.ofInt 64 (x % 2 ^ n) := by
    rw [eval_ext]; simp only [Bool.false_eq_true, ite_false]
    rw [ha, zext_ofInt hn']
  refine keep_good ?_ ?_
  · simp only [evalSymCond, evalSymCmp, evalSymExpr, he]
    rw [low_ofInt, Bool.eq_iff_iff]
    simp only [beq_iff_eq, Bool.not_eq_true', ← Bool.not_eq_true, fits_iff, ite_true, ← BitVec.toNat_inj, BitVec.toNat_ofInt,
      BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [fits_iff] at hx
    rcases hn' with rfl | rfl | rfl <;>
      simp only [ite_true, Nat.reduceSub, Int.reducePow, Nat.reducePow, Int.cast_ofNat_Int] at hx ⊢ <;> omega
  · intro hf
    rw [norm_wrap hn (Or.inl (neg_w he)), ← wrap_fits hn hf]
    congr 1
    rw [wrap_fits hn hf]
    refine (wrap_mod ?_).trans (wrap_fits hn hf)
    rcases hn' with rfl | rfl | rfl <;> simp only [Int.reducePow, Nat.reducePow, Int.cast_ofNat_Int] <;> omega

theorem negStep_good {ρ : SymEnv} {x86 s : Bool} {n : Nat} {a : SymExpr} {x : Int} {o : Out} (hn : Bits n)
    (ha : evalSymExpr ρ a = BitVec.ofInt 64 x) (hx : (Ir.IT.mk s n).fits x = true)
    (h : Arith.negStep x86 s n a = some o) : Good ρ ⟨s, n⟩ ((Ir.IT.mk s n).keep (-x)) o := by
  have hz : evalSymExpr ρ Arith.zero = BitVec.ofInt 64 0 := rfl
  unfold Arith.negStep at h
  cases s
  · simp only [Bool.not_false, ite_true] at h; cases h
  cases x86
  rotate_left
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at h
    split at h
    · cases h
    · cases h
      exact negX64_good (by have := hn.or; omega) hn ha hx
  simp only [Bool.false_eq_true, ite_false, Bool.not_true] at h
  have hr : evalSymExpr ρ (Arith.bin .sub .x Arith.zero a) = BitVec.ofInt 64 (-x) := by
    rw [sub_x hz ha]; congr 1; omega
  rw [show -x = 0 - x by omega]
  rw [show -x = 0 - x by omega] at hr
  split at h
  · rename_i h64
    subst h64
    cases h
    exact keep_good (subOv_x hz ha (by decide) hx) (fun _ => hr)
  · split at h
    · rename_i h32
      subst h32
      cases h
      refine keep_good (subOv_w (lowOf hz) (lowLow (lowLow (lowOf ha))) (by decide) hx) ?_
      intro hf
      rw [norm_wrap (z := 0 - x) hn (Or.inr ⟨rfl, ?_⟩), wrap_fits hn hf]
      rw [eval_bin]
      exact low_sub (lowOf hz) (lowLow (lowOf ha))
    · cases h
      have hxr := range64 hn hx
      have hn' : n = 8 ∨ n = 16 ∨ n = 32 := by have := hn.or; omega
      refine keep_good (outArm_eval hn' hr ?_ ?_) (fun _ => hr)
      · omega
      · simp only [ite_true]
        rw [fits_iff] at hx
        rcases hn' with rfl | rfl | rfl <;> simp only [ite_true, Nat.reduceSub, Int.reducePow] at hx <;> omega

theorem pow_cast (j : Nat) : ((2 : Int) ^ j) = ((2 ^ j : Nat) : Int) := by rw [Int.natCast_pow]; rfl

theorem bias_nat : ∀ j, j < 31 → 0 < j → (2 ^ 64 - 1) / 2 ^ (64 - j) = 2 ^ j - 1 ∧ 2 ^ j ≤ 1073741824 := by decide

theorem bias_eval {ρ : SymEnv} {a : SymExpr} {x : Int} {j : Nat} (ha : evalSymExpr ρ a = BitVec.ofInt 64 x)
    (hx : -9223372036854775808 ≤ x ∧ x < 9223372036854775808) (hj : j < 31) (h0 : 0 < j) :
    evalSymExpr ρ (Arith.bin .lsr .x (Arith.bin .asr .x a (.const 63#64)) (.const (BitVec.ofNat 64 (64 - j)))) =
      BitVec.ofInt 64 (if x < 0 then 2 ^ j - 1 else 0) := by
  have h1 := asr_x (k := 63) (b := .const 63#64) ha hx rfl (by decide)
  have hb := bias_nat j hj h0
  rw [eval_bin, h1]
  simp only [evalSymBin, A64.State.maskWidth, evalSymExpr]
  rw [show (BitVec.ofNat 64 (64 - j)).toNat % 64 = 64 - j by rw [BitVec.toNat_ofNat]; omega]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  by_cases hneg : x < 0
  · rw [ite_eq_left hneg, show x / 2 ^ 63 = -1 by simp only [Int.reducePow]; omega,
      show (BitVec.ofInt 64 (-1)).toNat = 2 ^ 64 - 1 from rfl, hb.1, pow_cast]
    have hp := Nat.two_pow_pos j
    have h2 := hb.2
    generalize 2 ^ j = p at hp h2 ⊢
    rw [BitVec.toNat_ofInt]
    simp only [Nat.reducePow, Int.cast_ofNat_Int]
    omega
  · rw [ite_eq_right hneg, show x / 2 ^ 63 = 0 by simp only [Int.reducePow]; omega]
    simp

theorem tdiv_pow {x p : Int} (hp : 1 ≤ p) : (x + if x < 0 then p - 1 else 0) / p = x.tdiv p := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ p by omega)
  by_cases hneg : x < 0
  · obtain ⟨m, rfl⟩ : ∃ m : Nat, x = -(m : Int) := ⟨(-x).toNat, by omega⟩
    rw [ite_eq_left hneg, Int.neg_tdiv, ← Int.ofNat_tdiv]
    have h1 := Nat.div_add_mod m k
    have h2 := Nat.mod_lt m (show 0 < k by omega)
    have e : -(m : Int) + ((k : Int) - 1) = ((k : Int) - 1 - ((m % k : Nat) : Int)) + k * (-((m / k : Nat) : Int)) := by
      have h3 : ((k * (m / k) + m % k : Nat) : Int) = (m : Int) := by rw [h1]
      rw [Int.natCast_add, Int.natCast_mul] at h3
      rw [Int.mul_neg]
      omega
    rw [e, Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega)]
    omega
  · rw [ite_eq_right hneg, Int.add_zero, Int.tdiv_eq_ediv_of_nonneg (by omega)]

theorem and_neg_bit : ∀ j, j < 31 → ∀ i, i < 64 → (BitVec.ofInt 64 (-((2 ^ j : Nat) : Int))).getLsbD i = decide (j ≤ i) := by
  decide

theorem and_neg {ρ : SymEnv} {e : SymExpr} {z : Int} {j : Nat} (he : evalSymExpr ρ e = BitVec.ofInt 64 z)
    (hz : -9223372036854775808 ≤ z ∧ z < 9223372036854775808) (hj : j < 31) :
    evalSymExpr ρ (Arith.bin .and .x e (.const (BitVec.ofInt 64 (-((2 ^ j : Nat) : Int))))) = BitVec.ofInt 64 (z / 2 ^ j * 2 ^ j) := by
  have hc : (evalSymExpr ρ (.const (BitVec.ofNat 64 j))).toNat = j := by simp only [evalSymExpr, BitVec.toNat_ofNat]; omega
  rw [← lsl_x (asr_x he hz hc (by omega)) hc (by omega)]
  rw [eval_bin, eval_bin, eval_bin]
  simp only [evalSymBin, A64.State.maskWidth, hc, Nat.mod_eq_of_lt (show j < 64 by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [evalSymExpr]
  rw [BitVec.getLsbD_and, and_neg_bit j hj i hi, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_sshiftRight]
  by_cases h : j ≤ i
  · simp [h, hi, show ¬ i < j by omega, show ¬ 64 ≤ i - j by omega, show j + (i - j) = i by omega]
  · simp [h, show i < j by omega]

theorem divPow_good {ρ : SymEnv} {x86 rem : Bool} {n : Nat} {a : SymExpr} {c : BitVec 64} {x y : Int} {o : Out} (hn : Bits n)
    (ha : evalSymExpr ρ a = BitVec.ofInt 64 x) (hc : evalSymExpr ρ (.const c) = BitVec.ofInt 64 y)
    (hx : (Ir.IT.mk true n).fits x = true) (hy : (Ir.IT.mk true n).fits y = true)
    (h : Arith.divPow x86 rem a c = some o) : Good ρ ⟨true, n⟩ (divRes ⟨true, n⟩ rem x y) o := by
  have hxr := range64 hn hx
  have hyr := range64 hn hy
  unfold Arith.divPow at h
  dsimp only at h
  have hcy : c = BitVec.ofInt 64 y := hc
  have hyk : c.toNat < 2147483648 → y = ((c.toNat : Nat) : Int) := by
    intro hlt
    have := congrArg BitVec.toNat hcy
    rw [BitVec.toNat_ofInt] at this
    simp only [Nat.reducePow, Int.cast_ofNat_Int] at this
    omega
  have hgood : ∀ v : SymExpr, 0 < y → evalSymExpr ρ v = BitVec.ofInt 64 (if rem then x.tmod y else x.tdiv y) →
      Good ρ ⟨true, n⟩ (divRes ⟨true, n⟩ rem x y) ⟨[], v⟩ := by
    intro v h0 hv
    have hf := tdiv_fits hn hx (show y ≠ 0 by omega)
    rw [show decide (y = -1) = false from decide_eq_false (by omega), Bool.and_false, Bool.not_false] at hf
    unfold divRes
    rw [ite_eq_right (by omega)]
    simp only [hf, ite_true, Good, firstTrap]
    refine ⟨trivial, hv, ?_⟩
    cases rem
    · exact hf
    · exact tmod_fits hx (fun h => by cases h)
  split at h
  · rename_i h1
    cases h
    have hy1 := hyk (by omega)
    rw [h1] at hy1
    subst hy1
    refine hgood _ (by decide) ?_
    cases rem
    · simp only [Bool.false_eq_true, ite_false]
      rw [show ((1 : Nat) : Int) = 1 from rfl, Int.tdiv_one]; exact ha
    · simp only [ite_true]
      rw [show ((1 : Nat) : Int) = 1 from rfl, Int.tmod_one]; rfl
  split at h
  rotate_left
  · cases h
  rename_i hne1 hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  have hs := pow2_spec hp.1
  have hy2 := hyk hp.2
  have hj : c.toNat.log2 < 31 := log_lt hp.1 hp.2
  have hj0 : 0 < c.toNat.log2 := by
    rcases Nat.eq_zero_or_pos c.toNat.log2 with h0 | h0
    · rw [h0] at hs; exact absurd hs.1 hne1
    · exact h0
  cases h
  generalize c.toNat.log2 = j at hs hj hj0 ⊢
  have hy3 : y = 2 ^ j := by rw [hy2, pow_cast, ← hs.1]
  have hb := bias_nat j hj hj0
  have hp0 : (1 : Int) ≤ 2 ^ j ∧ (2 : Int) ^ j ≤ 1073741824 := by
    rw [pow_cast]
    have := Nat.two_pow_pos j
    have := hb.2
    omega
  have hbias := bias_eval ha hxr hj hj0
  generalize Arith.bin .lsr .x (Arith.bin .asr .x a (.const 63#64)) (.const (BitVec.ofNat 64 (64 - j))) = bias at hbias ⊢
  have hsum : evalSymExpr ρ (if x86 = true then Arith.bin .add .x bias a else Arith.bin .add .x a bias) =
      BitVec.ofInt 64 (x + if x < 0 then 2 ^ j - 1 else 0) := by
    cases x86
    · exact add_x ha hbias
    · simp only [ite_true]
      rw [add_x hbias ha, Int.add_comm]
  generalize (if x86 = true then Arith.bin .add .x bias a else Arith.bin .add .x a bias) = sum at hsum ⊢
  have hzr : -9223372036854775808 ≤ (x + if x < 0 then 2 ^ j - 1 else 0) ∧ (x + if x < 0 then 2 ^ j - 1 else 0) < 9223372036854775808 := by
    split <;> omega
  have hcj : (evalSymExpr ρ (.const (BitVec.ofNat 64 j))).toNat = j := by simp only [evalSymExpr, BitVec.toNat_ofNat]; omega
  have hq : evalSymExpr ρ (Arith.bin .asr .x sum (.const (BitVec.ofNat 64 j))) = BitVec.ofInt 64 (x.tdiv y) := by
    rw [asr_x hsum hzr hcj (by omega), hy3, tdiv_pow hp0.1]
  refine hgood _ (by omega) ?_
  cases rem
  · simp only [Bool.false_eq_true, ite_false]
    exact hq
  · simp only [ite_true]
    cases x86
    · simp only [Bool.false_eq_true, ite_false]
      exact msub ha hc hq
    · simp only [ite_true]
      have h1 := and_neg hsum hzr hj
      rw [← hs.1] at h1
      rw [sub_x ha h1, tdiv_pow hp0.1, Int.tmod_def, hy3, Int.mul_comm]

theorem neg_imm {s : Bool} {n : Nat} {c : BitVec 64} {ρ : SymEnv} {y : Int} (hn : Bits n)
    (hb : evalSymExpr ρ (.const c) = BitVec.ofInt 64 y) (hy : (Ir.IT.mk s n).fits y = true)
    (h : Arith.negImm s c = true) :
    s = true ∧ evalSymExpr ρ (.const (-c)) = BitVec.ofInt 64 (-y) ∧
      (Ir.IT.mk s (if n < 32 then 32 else n)).fits (-y) = true := by
  unfold Arith.negImm at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨rfl, hneg⟩, himm⟩ := h
  have hc : c = BitVec.ofInt 64 y := hb
  have hr := range64 hn hy
  rw [hc, toInt_of hr.1 hr.2] at hneg himm
  refine ⟨rfl, ?_, ?_⟩
  · simp only [evalSymExpr]
    rw [hc, BitVec.ofInt_neg]
  · have hlt : (-y).toNat < 2 ^ 24 := by
      unfold Arith.imm12 at himm
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at himm
      rcases himm with h | h
      · exact Nat.lt_trans h (by decide)
      · exact h.2
    rw [fits_iff]
    simp only [ite_true, Nat.reducePow] at hlt ⊢
    rcases hn.or with rfl | rfl | rfl | rfl <;> simp only [Nat.reduceLT, ite_true, ite_false, Nat.reduceSub, Int.reducePow] <;> omega

theorem widen {s : Bool} {n : Nat} {y : Int} (hn : Bits n) (hy : (Ir.IT.mk s n).fits y = true) :
    (Ir.IT.mk s (if n < 32 then 32 else n)).fits y = true := by
  rw [fits_iff] at hy ⊢
  rcases hn.or with rfl | rfl | rfl | rfl <;> cases s <;>
    simp only [Nat.reduceLT, Bool.false_eq_true, ite_true, ite_false, Nat.reduceSub, Int.reducePow] at hy ⊢ <;> omega

end ArithShift

end Leaf
