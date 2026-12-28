import Leaf.ArithBin

set_option autoImplicit false

namespace Leaf

open A64Leaf (SymExpr SymCond SymEnv evalSymExpr evalSymCond evalSymBin evalSymCmp evalSymUn eval_simpConst
  sextBv zextBv evalMulOv)
open ArithInt ArithBin

namespace ArithMul

theorem mulOv_eval {ρ : SymEnv} {s : Bool} {n : Nat} {a b : SymExpr} {x y : Int} (hn : n = 32 ∨ n = 64)
    (ha : evalSymExpr ρ a = BitVec.ofInt 64 x) (hb : evalSymExpr ρ b = BitVec.ofInt 64 y)
    (hx : (Ir.IT.mk s n).fits x = true) (hy : (Ir.IT.mk s n).fits y = true) :
    evalSymCond ρ (.mulOv s n a b) = !(Ir.IT.mk s n).fits (x * y) := by
  have hs : ∀ z : Int, (Ir.IT.mk s n).fits z = true →
      (if s then (sextBv n (BitVec.ofInt 64 z)).toInt else ((zextBv n (BitVec.ofInt 64 z)).toNat : Int)) = z := by
    intro z hz
    rw [fits_iff] at hz
    rcases hn with rfl | rfl <;> cases s
    · simp only [Bool.false_eq_true, ite_false, Int.reducePow] at hz ⊢
      rw [zext_ofInt (by omega), toNat_of (by omega) (by omega)]
      simp only [Int.reducePow]
      omega
    · simp only [ite_true, Nat.reduceSub, Int.reducePow] at hz ⊢
      rw [sext32_low (low_ofInt z) hz.1 hz.2, toInt_of (by omega) (by omega)]
    · simp only [Bool.false_eq_true, ite_false, Int.reducePow] at hz ⊢
      simp only [zextBv, ge_iff_le, Nat.le_refl, ite_true]
      exact toNat_of hz.1 hz.2
    · simp only [ite_true, Nat.reduceSub, Int.reducePow] at hz ⊢
      simp only [sextBv, ge_iff_le, Nat.le_refl, ite_true]
      exact toInt_of hz.1 hz.2
  simp only [evalSymCond, evalMulOv, ha, hb]
  rw [hs x hx, hs y hy]

theorem abs_le {s : Bool} {n : Nat} {z : Int} (hn : Bits n) (hz : (Ir.IT.mk s n).fits z = true) :
    z.natAbs ≤ (if s then 2 ^ (n - 1) else 2 ^ n - 1) := by
  rw [fits_iff] at hz
  rcases hn.or with rfl | rfl | rfl | rfl <;> cases s <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, Nat.reduceSub, Int.reducePow, Nat.reducePow] at hz ⊢ <;> omega

theorem prod_nonneg {n : Nat} {x y : Int} (hx : (Ir.IT.mk false n).fits x = true) (hy : (Ir.IT.mk false n).fits y = true) :
    0 ≤ x * y := by
  rw [fits_iff] at hx hy
  simp only [Bool.false_eq_true, ite_false] at hx hy
  exact Int.mul_nonneg hx.1 hy.1

theorem prod_small {s : Bool} {n : Nat} {x y : Int} (hn : n = 8 ∨ n = 16 ∨ n = 32)
    (hx : (Ir.IT.mk s n).fits x = true) (hy : (Ir.IT.mk s n).fits y = true) :
    -9223372036854775808 ≤ x * y ∧ x * y < (if s then 9223372036854775808 else 18446744073709551616) := by
  have h1 := abs_le ⟨by omega⟩ hx
  have h2 := abs_le ⟨by omega⟩ hy
  have h3 := mul_abs h1 h2
  have h0 : s = false → 0 ≤ x * y := fun hs => by subst hs; exact prod_nonneg hx hy
  rcases hn with rfl | rfl | rfl <;> cases s <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, Nat.reduceSub, Nat.reducePow, Nat.reduceMul, reduceCtorEq, false_implies,
      true_implies] at h3 h0 ⊢ <;> omega

theorem umulh_eval {x y : Int} (hx : (Ir.IT.mk false 64).fits x = true) (hy : (Ir.IT.mk false 64).fits y = true) :
    (evalSymBin .umulh .x (BitVec.ofInt 64 x) (BitVec.ofInt 64 y) != 0#64) = !(Ir.IT.mk false 64).fits (x * y) := by
  have hp := prod_nonneg hx hy
  have h1 := abs_le ⟨by omega⟩ hx
  have h2 := abs_le ⟨by omega⟩ hy
  have h3 := mul_abs h1 h2
  rw [fits_iff] at hx hy
  simp only [Bool.false_eq_true, ite_false, Int.reducePow] at hx hy
  have e1 := toNat_of hx.1 hx.2
  have e2 := toNat_of hy.1 hy.2
  have e3 : (((BitVec.ofInt 64 x).toNat * (BitVec.ofInt 64 y).toNat : Nat) : Int) = x * y := by
    rw [Int.natCast_mul, e1, e2]
  simp only [evalSymBin]
  generalize (BitVec.ofInt 64 x).toNat * (BitVec.ofInt 64 y).toNat = p at e3 ⊢
  generalize x * y = q at e3 hp h3 ⊢
  simp only [Bool.false_eq_true, ite_false, Nat.reducePow, Nat.reduceSub, Nat.reduceMul] at h3
  rw [Bool.eq_iff_iff]
  simp only [bne_iff_ne, ne_eq, Bool.not_eq_true', ← Bool.not_eq_true, fits_iff, Bool.false_eq_true, ite_false, Int.reducePow,
    ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.reducePow, Nat.zero_mod]
  omega

theorem smulh_eval {x y : Int} (hx : (Ir.IT.mk true 64).fits x = true) (hy : (Ir.IT.mk true 64).fits y = true) :
    (evalSymBin .smulh .x (BitVec.ofInt 64 x) (BitVec.ofInt 64 y) !=
      (BitVec.ofInt 64 (x * y)).sshiftRight 63) = !(Ir.IT.mk true 64).fits (x * y) := by
  have h1 := abs_le ⟨by omega⟩ hx
  have h2 := abs_le ⟨by omega⟩ hy
  have h3 := mul_abs h1 h2
  rw [fits_iff] at hx hy
  simp only [ite_true, Nat.reduceSub, Int.reducePow] at hx hy
  simp only [evalSymBin, toInt_of hx.1 hx.2, toInt_of hy.1 hy.2]
  generalize x * y = p at h3 ⊢
  simp only [ite_true, Nat.reduceSub, Nat.reducePow, Nat.reduceMul] at h3
  have hi : (((BitVec.ofInt 128 p).extractLsb' 64 64).toNat : Int) = (p / 18446744073709551616) % 18446744073709551616 := by
    rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, Nat.shiftRight_eq_div_pow]
    simp only [Nat.reducePow, Int.cast_ofNat_Int]
    omega
  have hs : (((BitVec.ofInt 64 p).sshiftRight 63).toInt) = p.bmod 18446744073709551616 / 9223372036854775808 := by
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, BitVec.toInt_ofInt]
    simp only [Nat.reducePow, Int.cast_ofNat_Int]
  rw [Bool.eq_iff_iff]
  simp only [bne_iff_ne, ne_eq, Bool.not_eq_true', ← Bool.not_eq_true, fits_iff, ite_true, Nat.reduceSub, Int.reducePow]
  have key : ((BitVec.ofInt 128 p).extractLsb' 64 64 = (BitVec.ofInt 64 p).sshiftRight 63) ↔
      (-9223372036854775808 ≤ p ∧ p < 9223372036854775808) := by
    rw [← BitVec.toInt_inj, hs, BitVec.toInt_eq_toNat_bmod, hi]
    unfold Int.bmod
    simp only [Nat.reducePow, Int.cast_ofNat_Int]
    omega
  rw [key]

theorem mulArm_good {ρ : SymEnv} {s : Bool} {n : Nat} {a b : SymExpr} {x y : Int} {o : Out} (hn : Bits n)
    (ha : evalSymExpr ρ a = BitVec.ofInt 64 x) (hb : evalSymExpr ρ b = BitVec.ofInt 64 y)
    (hx : (Ir.IT.mk s n).fits x = true) (hy : (Ir.IT.mk s n).fits y = true)
    (h : Arith.mulArm s n a b = some o) : Good ρ ⟨s, n⟩ ((Ir.IT.mk s n).keep (x * y)) o := by
  unfold Arith.mulArm at h
  by_cases h64 : n = 64
  · subst h64
    have hr := mul_x ha hb
    cases s
    · simp only [ite_true, Bool.false_eq_true, ite_false, Option.some.injEq] at h
      subst h
      refine keep_good ?_ (fun _ => hr)
      rw [← umulh_eval hx hy]
      simp only [evalSymCond, evalSymCmp, eval_bin, ha, hb, Arith.zero, evalSymExpr]
    · simp only [ite_true, Option.some.injEq] at h
      subst h
      refine keep_good ?_ (fun _ => hr)
      rw [← smulh_eval hx hy]
      simp only [evalSymCond, evalSymCmp, evalSymExpr, hr]
      rw [eval_bin, ha, hb]
      rfl
  · simp only [h64, ite_false] at h
    have hn' : n = 8 ∨ n = 16 ∨ n = 32 := by have := hn.or; omega
    have hb2 := prod_small hn' hx hy
    by_cases h32 : n = 32
    · subst h32
      simp only [ite_true, Option.some.injEq] at h
      subst h
      have he : ∀ (e : SymExpr) (z : Int), evalSymExpr ρ e = BitVec.ofInt 64 z → (Ir.IT.mk s 32).fits z = true →
          evalSymExpr ρ (Arith.ext s 32 (Arith.low e)) = BitVec.ofInt 64 z := by
        intro e z hez hz
        rw [fits_iff] at hz
        have hl := lowLow (lowOf hez)
        rw [eval_ext]
        cases s
        · simp only [Bool.false_eq_true, ite_false, Int.reducePow] at hz ⊢
          rw [zext32_eq, mask_of_low hl, W_of hz.1 hz.2]
        · simp only [ite_true, Nat.reduceSub, Int.reducePow] at hz ⊢
          exact sext32_low hl hz.1 hz.2
      have hr := mul_x (he a x ha hx) (he b y hb hy)
      exact keep_good (outArm_eval hn' hr hb2.1 hb2.2) (fun _ => hr)
    · simp only [h32, ite_false, Option.some.injEq] at h
      subst h
      have hr := mul_x ha hb
      exact keep_good (outArm_eval hn' hr hb2.1 hb2.2) (fun _ => hr)

theorem pow2_spec {k : Nat} (h : Arith.pow2 k = true) : k = 2 ^ k.log2 ∧ k ≠ 0 := by
  unfold Arith.pow2 at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
  exact ⟨h.2.symm, h.1⟩

theorem log_lt {k m : Nat} (h : Arith.pow2 k = true) (hk : k < 2 ^ m) : k.log2 < m := by
  have h1 := (pow2_spec h).1
  rw [h1] at hk
  exact (Nat.pow_lt_pow_iff_right (by omega)).mp hk

theorem shl_mul (v : BitVec 64) {k : Nat} (hk : k < 64) : v <<< k = v * BitVec.ofNat 64 (2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  have h : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hk
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h, Nat.shiftLeft_eq]

theorem shl_mul32 (v : BitVec 32) {k : Nat} (hk : k < 32) : v <<< k = v * BitVec.ofNat 32 (2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  have h : 2 ^ k < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) hk
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h, Nat.shiftLeft_eq]

theorem lsl_x {ρ : SymEnv} {a b : SymExpr} {x : Int} {k : Nat} (ha : evalSymExpr ρ a = BitVec.ofInt 64 x)
    (hb : (evalSymExpr ρ b).toNat = k) (hk : k < 64) :
    evalSymExpr ρ (Arith.bin .lsl .x a b) = BitVec.ofInt 64 (x * 2 ^ k) := by
  rw [eval_bin]
  simp only [evalSymBin, A64.State.maskWidth, ha, hb]
  rw [Nat.mod_eq_of_lt hk, shl_mul _ hk, BitVec.ofInt_mul]
  refine congrArg (BitVec.ofInt 64 x * ·) ?_
  rw [show ((2 : Int) ^ k) = ((2 ^ k : Nat) : Int) by rw [Int.natCast_pow]; rfl, BitVec.ofInt_natCast]

theorem mask_small {b : BitVec 64} {k : Nat} (hb : b.toNat = k) (hk : k < 32) :
    (A64.State.maskWidth .w b).toNat = k := by
  simp only [A64.State.maskWidth, BitVec.toNat_setWidth]
  omega

theorem lsl_w {ρ : SymEnv} {a b : SymExpr} {x : Int} {k : Nat} (ha : (evalSymExpr ρ a).setWidth 32 = BitVec.ofInt 32 x)
    (hb : (A64.State.maskWidth .w (evalSymExpr ρ b)).toNat = k) (hk : k < 32) :
    (evalSymExpr ρ (Arith.bin .lsl .w a b)).setWidth 32 = BitVec.ofInt 32 (x * 2 ^ k) := by
  rw [eval_bin]
  simp only [evalSymBin, hb]
  rw [low_mask, ha, Nat.mod_eq_of_lt hk, shl_mul32 _ hk, BitVec.ofInt_mul]
  have e : BitVec.ofInt 32 ((2 : Int) ^ k) = BitVec.ofNat 32 (2 ^ k) := by
    rw [show ((2 : Int) ^ k) = ((2 ^ k : Nat) : Int) by rw [Int.natCast_pow]; rfl, BitVec.ofInt_natCast]
  rw [e]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  have := (BitVec.ofInt 32 x * BitVec.ofNat 32 (2 ^ k)).isLt
  simp only [Nat.reducePow] at *
  omega

theorem le_div {m k q : Nat} (hk : 0 < k) : m / k < q ↔ m < q * k := by
  rw [← Nat.not_le, ← Nat.not_le, not_congr]
  exact Nat.le_div_iff_mul_le hk

theorem lit_eval {ρ : SymEnv} {c : BitVec 64} {y : Int} (hc : evalSymExpr ρ (.const c) = BitVec.ofInt 64 y)
    (hy : 0 ≤ y ∧ y < 18446744073709551616) : (c.toNat : Int) = y := by
  have : c = BitVec.ofInt 64 y := hc
  rw [this]; exact toNat_of hy.1 hy.2

theorem mulConst64_good {ρ : SymEnv} {a : SymExpr} {c : BitVec 64} {x y : Int} {o : Out}
    (ha : evalSymExpr ρ a = BitVec.ofInt 64 x) (hc : evalSymExpr ρ (.const c) = BitVec.ofInt 64 y)
    (hx : (Ir.IT.mk false 64).fits x = true) (hy : (Ir.IT.mk false 64).fits y = true)
    (h : Arith.mulConst64 a c = some o) : Good ρ ⟨false, 64⟩ ((Ir.IT.mk false 64).keep (x * y)) o := by
  have hx' := hx
  have hy' := hy
  rw [fits_iff] at hx hy
  simp only [Bool.false_eq_true, ite_false, Int.reducePow] at hx hy
  have ek := lit_eval hc hy
  have ex := toNat_of hx.1 hx.2
  have hax : (evalSymExpr ρ a).toNat = x.toNat := by rw [ha]; omega
  unfold Arith.mulConst64 at h
  dsimp only at h
  split at h
  · rename_i h0
    cases h
    have : y = 0 := by omega
    subst this
    rw [Int.mul_zero]
    exact keep_free (by decide) rfl
  · split at h
    · cases h
      have : y = 1 := by omega
      subst this
      rw [Int.mul_one]
      exact keep_free hx' ha
    · split at h
      · cases h
        have : y = 2 := by omega
        subst this
        rw [show x * 2 = x + x by omega]
        exact keep_good (addCarry_x ha ha hx' hx') (fun _ => add_x ha ha)
      · split at h
        · rename_i hp
          cases h
          have hs := pow2_spec hp
          have hl : c.toNat.log2 < 64 := log_lt hp c.isLt
          have hl1 : 0 < c.toNat.log2 := by
            rcases Nat.eq_zero_or_pos c.toNat.log2 with h0 | h0
            · rw [h0] at hs; omega
            · exact h0
          have hy2 : y = 2 ^ c.toNat.log2 := by
            rw [← ek]
            have := congrArg (fun n : Nat => (n : Int)) hs.1
            simp only [Int.natCast_pow] at this
            exact this
          generalize c.toNat.log2 = j at hl hl1 hy2 hs ⊢
          have hbj : (evalSymExpr ρ (.const (BitVec.ofNat 64 j))).toNat = j := by
            simp only [evalSymExpr, BitVec.toNat_ofNat]; omega
          have hbk : (BitVec.ofNat 64 (64 - j)).toNat = 64 - j := by rw [BitVec.toNat_ofNat]; omega
          have hv := lsl_x (b := .const (BitVec.ofNat 64 j)) ha hbj hl
          rw [hy2]
          refine keep_good ?_ (fun _ => hv)
          rw [Bool.eq_iff_iff]
          simp only [evalSymCond, evalSymCmp, eval_bin, Arith.zero, evalSymExpr, evalSymBin, A64.State.maskWidth, hbk]
          rw [Nat.mod_eq_of_lt (by omega)]
          simp only [bne_iff_ne, ne_eq, Bool.not_eq_true', ← Bool.not_eq_true, fits_iff, Bool.false_eq_true, ite_false, Int.reducePow,
            ← BitVec.toNat_inj, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hax]
          have hpow : 2 ^ (64 - j) * 2 ^ j = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
          have hpos : 0 < 2 ^ (64 - j) := Nat.two_pow_pos _
          have hposj : 0 < 2 ^ j := Nat.two_pow_pos _
          have hq : x.toNat / 2 ^ (64 - j) = 0 ↔ x.toNat < 2 ^ (64 - j) := by
            rw [Nat.div_eq_zero_iff]; omega
          have hm : x.toNat < 2 ^ (64 - j) ↔ x.toNat * 2 ^ j < 2 ^ 64 := by
            rw [← hpow]; exact (Nat.mul_lt_mul_right hposj).symm
          have hcast : ((x.toNat * 2 ^ j : Nat) : Int) = x * 2 ^ j := by
            rw [Int.natCast_mul, Int.natCast_pow, Int.toNat_of_nonneg hx.1]; rfl
          rw [show (0#64).toNat = 0 from rfl, hq, hm]
          simp only [Nat.reducePow]
          generalize x.toNat * 2 ^ j = u at hcast ⊢
          generalize x * 2 ^ j = w at hcast ⊢
          omega
        · split at h
          · cases h
            have hv : evalSymExpr ρ (Arith.bin .mul .x a (.const c)) = BitVec.ofInt 64 (x * y) := mul_x ha hc
            refine keep_good ?_ (fun _ => hv)
            have hd : (evalSymExpr ρ (.const (BitVec.ofNat 64 ((2 ^ 64 - 1) / c.toNat)))).toNat = (2 ^ 64 - 1) / c.toNat := by
              simp only [evalSymExpr, BitVec.toNat_ofNat]
              apply Nat.mod_eq_of_lt
              exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by decide)
            rw [Bool.eq_iff_iff]
            simp only [evalSymCond, evalSymCmp, hd, hax]
            simp only [decide_eq_true_eq, Bool.not_eq_true', ← Bool.not_eq_true, fits_iff, Bool.false_eq_true, ite_false, Int.reducePow]
            rw [le_div (by omega)]
            have hcast : ((x.toNat * c.toNat : Nat) : Int) = x * y := by
              rw [Int.natCast_mul, Int.toNat_of_nonneg hx.1, ek]
            simp only [Nat.reducePow, Nat.reduceSub]
            generalize x.toNat * c.toNat = u at hcast ⊢
            generalize x * y = w at hcast ⊢
            omega
          · cases h

theorem mulConst32_good {ρ : SymEnv} {n : Nat} {a : SymExpr} {c : BitVec 64} {x y : Int} {o : Out}
    (hn : n = 8 ∨ n = 16 ∨ n = 32)
    (ha : evalSymExpr ρ a = BitVec.ofInt 64 x) (hc : evalSymExpr ρ (.const c) = BitVec.ofInt 64 y)
    (hx : (Ir.IT.mk false n).fits x = true) (hy : (Ir.IT.mk false n).fits y = true)
    (h : Arith.mulConst32 n a c = some o) : Good ρ ⟨false, n⟩ ((Ir.IT.mk false n).keep (x * y)) o := by
  have hp0 := prod_nonneg hx hy
  rw [fits_iff] at hx hy
  simp only [Bool.false_eq_true, ite_false] at hx hy
  have hN : (2 : Int) ^ n ≤ 4294967296 := by rcases hn with rfl | rfl | rfl <;> decide
  have hN2 : ((2 ^ n : Nat) : Int) = (2 : Int) ^ n := by rw [Int.natCast_pow]; rfl
  have hN3 : 1 ≤ 2 ^ n := Nat.two_pow_pos n
  have ek := lit_eval hc (by omega)
  have ex := toNat_of (z := x) hx.1 (by omega)
  have hax : (BitVec.ofInt 32 x).toNat = x.toNat := by
    have := toNat32_of (z := x) hx.1 (by omega); omega
  unfold Arith.mulConst32 at h
  dsimp only at h
  split at h
  rotate_left
  · cases h
  rename_i hk
  have hd : ((evalSymExpr ρ (.const (BitVec.ofNat 64 ((2 ^ n - 1) / c.toNat)))).setWidth 32).toNat = (2 ^ n - 1) / c.toNat := by
    have : (2 ^ n - 1) / c.toNat ≤ 2 ^ n - 1 := Nat.div_le_self _ _
    simp only [evalSymExpr, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    generalize (2 ^ n - 1) / c.toNat = q at this ⊢
    simp only [Nat.reducePow]
    omega
  have hcast : ((x.toNat * c.toNat : Nat) : Int) = x * y := by
    rw [Int.natCast_mul, Int.toNat_of_nonneg hx.1, ek]
  have htrap : evalSymCond ρ (.cmp .ult .w (.const (BitVec.ofNat 64 ((2 ^ n - 1) / c.toNat))) a) = !(Ir.IT.mk false n).fits (x * y) := by
    rw [Bool.eq_iff_iff]
    simp only [evalSymCond, evalSymCmp, hd, ha, low_ofInt, hax]
    simp only [decide_eq_true_eq, Bool.not_eq_true', ← Bool.not_eq_true, fits_iff, Bool.false_eq_true, ite_false]
    rw [le_div (by omega)]
    generalize x.toNat * c.toNat = u at hcast ⊢
    generalize x * y = w at hcast hp0 ⊢
    omega
  split at h
  · rename_i hp
    cases h
    refine keep_good htrap ?_
    intro hf
    rw [fits_iff] at hf
    simp only [Bool.false_eq_true, ite_false] at hf
    have hs := pow2_spec hp
    have hl : c.toNat.log2 < 31 := log_lt hp hk.2.1
    have hy2 : y = 2 ^ c.toNat.log2 := by
      rw [← ek]
      have := congrArg (fun n : Nat => (n : Int)) hs.1
      simp only [Int.natCast_pow] at this
      exact this
    generalize c.toNat.log2 = j at hl hy2 hs ⊢
    have hbj : (A64.State.maskWidth .w (evalSymExpr ρ (.const (BitVec.ofNat 64 j)))).toNat = j := by
      apply mask_small (k := j) _ (by omega)
      simp only [evalSymExpr, BitVec.toNat_ofNat]; omega
    have hv := lsl_w (b := .const (BitVec.ofNat 64 j)) (lowOf ha) hbj (by omega)
    rw [eval_low, mask_of_low hv, ← hy2, W_of hf.1 (by omega)]
  · cases h
    refine keep_good htrap ?_
    intro hf
    rw [fits_iff] at hf
    simp only [Bool.false_eq_true, ite_false] at hf
    refine val_w (Or.inr (Or.inr rfl)) ?_ hf.1 (by omega)
    rw [eval_bin]
    exact low_mul (lowOf ha) (lowOf hc)

theorem mulOv_low (ρ : SymEnv) (a b : SymExpr) :
    evalSymCond ρ (.mulOv true 32 (A64Leaf.simpConst (Arith.low a)) (A64Leaf.simpConst (Arith.low b))) = evalSymCond ρ (.mulOv true 32 a b) := by
  have hs : ∀ v : BitVec 64, sextBv 32 (A64.State.maskWidth .w v) = sextBv 32 v := by
    intro v
    simp only [sextBv, show ¬ (32 ≥ 64) by omega, ite_false, low_mask]
  simp only [evalSymCond, A64Leaf.evalMulOv, eval_simpConst, eval_low, ite_true, hs]

theorem mulX64_good {ρ : SymEnv} {s : Bool} {n : Nat} {a b : SymExpr} {x y : Int} {o : Out} (hn : Bits n)
    (ha : evalSymExpr ρ a = BitVec.ofInt 64 x) (hb : evalSymExpr ρ b = BitVec.ofInt 64 y)
    (hx : (Ir.IT.mk s n).fits x = true) (hy : (Ir.IT.mk s n).fits y = true)
    (h : Arith.mulX64 s n a b = some o) : Good ρ ⟨s, n⟩ ((Ir.IT.mk s n).keep (x * y)) o := by
  have hr := mul_x ha hb
  unfold Arith.mulX64 at h
  cases s
  · simp only [Bool.false_eq_true, ite_false] at h
    split at h
    · rename_i o' hpart
      cases h
      cases b <;> simp only [Arith.litOf] at hpart <;> try cases hpart
      by_cases h64 : n = 64
      · subst h64
        simp only [ite_true] at hpart
        exact mulConst64_good ha hb hx hy hpart
      · simp only [h64, ite_false] at hpart
        exact mulConst32_good (by have := hn.or; omega) ha hb hx hy hpart
    · by_cases h64 : n = 64
      · subst h64
        simp only [ite_true, Option.some.injEq] at h
        subst h
        exact keep_good (mulOv_eval (Or.inr rfl) ha hb hx hy) (fun _ => hr)
      · have hn' : n = 8 ∨ n = 16 ∨ n = 32 := by have := hn.or; omega
        have hb2 := prod_small hn' hx hy
        have hp0 := prod_nonneg hx hy
        simp only [h64, ite_false] at h
        by_cases h32 : n = 32
        · subst h32
          simp only [ite_true, Option.some.injEq] at h
          subst h
          exact keep_good (outX64_eval hn' hr hb2.1 hb2.2) (fun _ => hr)
        · simp only [h32, ite_false, Option.some.injEq] at h
          subst h
          refine keep_good ?_ (fun _ => hr)
          have h1 := abs_le hn hx
          have h2 := abs_le hn hy
          have h3 := mul_abs h1 h2
          have hn2 : n = 8 ∨ n = 16 := by omega
          have hbig : x * y < 4294967296 := by
            rcases hn2 with rfl | rfl <;>
              simp only [Bool.false_eq_true, ite_false, Nat.reducePow, Nat.reduceSub, Nat.reduceMul] at h3 <;> omega
          rcases hn2 with rfl | rfl
          all_goals
            rw [ult_w (x := Arith.topOf false _) (lowOf rfl) (by rw [eval_simpConst]; exact lowLow (lowOf hr)) (by simp [Arith.topOf]) ⟨hp0, hbig⟩, Bool.eq_iff_iff]
            simp only [decide_eq_true_eq, Bool.not_eq_true', ← Bool.not_eq_true, fits_iff, Bool.false_eq_true, ite_false, Int.reducePow,
              Arith.topOf]
            omega
  · simp only [ite_true] at h
    by_cases h64 : n = 64
    · subst h64
      simp only [ite_true, Option.some.injEq] at h
      subst h
      exact keep_good (mulOv_eval (Or.inr rfl) ha hb hx hy) (fun _ => hr)
    · simp only [h64, ite_false] at h
      by_cases h32 : n = 32
      · subst h32
        simp only [ite_true, Option.some.injEq] at h
        subst h
        refine keep_good (by rw [mulOv_low]; exact mulOv_eval (Or.inl rfl) ha hb hx hy) ?_
        intro hf
        rw [norm_wrap (z := x * y) hn (Or.inr ⟨rfl, ?_⟩), wrap_fits hn hf]
        rw [eval_bin]
        exact low_mul (lowOf ha) (lowOf hb)
      · simp only [h32, ite_false, Option.some.injEq] at h
        subst h
        have hn' : n = 8 ∨ n = 16 ∨ n = 32 := by have := hn.or; omega
        have hb2 := prod_small hn' hx hy
        exact keep_good (outX64_eval hn' hr hb2.1 hb2.2) (fun _ => hr)

end ArithMul

end Leaf
