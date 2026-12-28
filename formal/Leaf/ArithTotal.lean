import Leaf.ArithShift
import Leaf.ArithMem
import Leaf.ArithBits
import Leaf.ArithSat

set_option autoImplicit false

namespace Leaf

open A64Leaf (SymExpr SymCond SymEnv evalSymExpr evalSymCond evalSymBin evalSymCmp evalSymUn eval_simpConst
  sextBv zextBv int_wrap_fits exprMemLe condMemLe exprMemLe_const exprMemLe_ite condMemLe_cmp)
open ArithInt ArithBin ArithDiv

namespace ArithTotal

def runInt (o : Ir.Total) (t : Ir.IT) (x y : Int) : Int := o.int t x y

theorem word {n : Nat} {ρ : SymEnv} {op : A64Leaf.SymBin} {a b : SymExpr} {x y z : Int} (hn : Bits n) {s : Bool}
    (hx : evalSymExpr ρ (Arith.bin op .x a b) = BitVec.ofInt 64 z)
    (hw : (evalSymExpr ρ (Arith.bin op .w a b)).setWidth 32 = BitVec.ofInt 32 z) :
    evalSymExpr ρ (Arith.norm s n (Arith.bin op (if n = 32 then .w else .x) a b)) = BitVec.ofInt 64 ((Ir.IT.mk s n).wrap z) := by
  by_cases h : n = 32
  · rw [ite_eq_left h]; exact norm_wrap hn (Or.inr ⟨h, hw⟩)
  · rw [ite_eq_right h]; exact norm_wrap hn (Or.inl hx)

theorem addSub_word {n : Nat} {ρ : SymEnv} {sub s : Bool} {a b : SymExpr} {x y : Int} (hn : Bits n)
    (ha : evalSymExpr ρ a = BitVec.ofInt 64 x) (hb : evalSymExpr ρ b = BitVec.ofInt 64 y) :
    evalSymExpr ρ (Arith.norm s n (Arith.bin (if sub then .sub else .add) (if n = 32 then .w else .x) a b)) =
      BitVec.ofInt 64 ((Ir.IT.mk s n).wrap (opOf sub x y)) := by
  refine word (x := x) (y := y) hn ?_ ?_
  · cases sub
    · exact add_x ha hb
    · exact sub_x ha hb
  · rw [eval_bin]
    cases sub
    · exact low_add (lowOf ha) (lowOf hb)
    · exact low_sub (lowOf ha) (lowOf hb)

theorem wrapBin_eval {n : Nat} {ρ : SymEnv} {x86 sub s : Bool} {a b e : SymExpr} {x y : Int} (hn : Bits n)
    (ha : evalSymExpr ρ a = BitVec.ofInt 64 x) (hb : evalSymExpr ρ b = BitVec.ofInt 64 y)
    (hy : (Ir.IT.mk s n).fits y = true)
    (h : Arith.wrapBin x86 sub s n a b = some e) :
    evalSymExpr ρ e = BitVec.ofInt 64 ((Ir.IT.mk s n).wrap (opOf sub x y)) := by
  unfold Arith.wrapBin at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · rename_i c hc
      obtain rfl := litOf_some hc
      split at h
      · rename_i hi
        simp only [Bool.and_eq_true] at hi
        obtain ⟨_, h1, _⟩ := ArithShift.neg_imm hn hb hy hi.2
        cases h
        rw [addSub_word (sub := !sub) hn ha h1]
        congr 2
        cases sub <;> simp only [opOf, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] <;> omega
      · cases h; exact addSub_word hn ha hb
    · cases h; exact addSub_word hn ha hb

theorem clamp_fits {s : Bool} {n : Nat} {z : Int} (hn : Bits n) :
    (Ir.IT.mk s n).fits ((Ir.IT.mk s n).clamp z) = true := by
  rw [fits_iff]
  unfold Ir.IT.clamp Ir.IT.lo Ir.IT.hi
  rcases hn.or with rfl | rfl | rfl | rfl <;> cases s <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, Nat.reduceSub, Int.reducePow] <;> omega

theorem eval_ite (ρ : SymEnv) (c : SymCond) (t f : SymExpr) :
    evalSymExpr ρ (.ite c t f) = if evalSymCond ρ c = true then evalSymExpr ρ t else evalSymExpr ρ f := by
  simp only [evalSymExpr]

theorem slt_x {ρ : SymEnv} {a b : SymExpr} {x y : Int} (ha : evalSymExpr ρ a = BitVec.ofInt 64 x)
    (hb : evalSymExpr ρ b = BitVec.ofInt 64 y) (hx : -9223372036854775808 ≤ x ∧ x < 9223372036854775808)
    (hy : -9223372036854775808 ≤ y ∧ y < 9223372036854775808) :
    evalSymCond ρ (.cmp .slt .x a b) = decide (x < y) := by
  simp only [evalSymCond, evalSymCmp, ha, hb, toInt_of hx.1 hx.2, toInt_of hy.1 hy.2]

theorem sle_x {ρ : SymEnv} {a b : SymExpr} {x y : Int} (ha : evalSymExpr ρ a = BitVec.ofInt 64 x)
    (hb : evalSymExpr ρ b = BitVec.ofInt 64 y) (hx : -9223372036854775808 ≤ x ∧ x < 9223372036854775808)
    (hy : -9223372036854775808 ≤ y ∧ y < 9223372036854775808) :
    evalSymCond ρ (.cmp .sle .x a b) = decide (x ≤ y) := by
  simp only [evalSymCond, evalSymCmp, ha, hb, toInt_of hx.1 hx.2, toInt_of hy.1 hy.2]

theorem ule_x {ρ : SymEnv} {a b : SymExpr} {x y : Int} (ha : evalSymExpr ρ a = BitVec.ofInt 64 x)
    (hb : evalSymExpr ρ b = BitVec.ofInt 64 y) (hx : 0 ≤ x ∧ x < 18446744073709551616)
    (hy : 0 ≤ y ∧ y < 18446744073709551616) : evalSymCond ρ (.cmp .ule .x a b) = decide (x ≤ y) := by
  have e1 := toNat_of hx.1 hx.2
  have e2 := toNat_of hy.1 hy.2
  simp only [evalSymCond, evalSymCmp, ha, hb]
  rw [decide_eq_decide]
  omega

theorem lit_x (ρ : SymEnv) (z : Int) : evalSymExpr ρ (Arith.lit z) = BitVec.ofInt 64 z := rfl

theorem hi_eval {ρ : SymEnv} {s : Bool} {n : Nat} {r : SymExpr} {z : Int} (hn : n = 8 ∨ n = 16 ∨ n = 32)
    (hr : evalSymExpr ρ r = BitVec.ofInt 64 z)
    (hz : if s then -9223372036854775808 ≤ z ∧ z < 9223372036854775808 else 0 ≤ z ∧ z < 18446744073709551616) :
    evalSymExpr ρ (Arith.clampHi s n r) = BitVec.ofInt 64 (min (Arith.topOf s n) z) := by
  unfold Arith.clampHi
  rw [eval_ite]
  have hc : evalSymCond ρ (.cmp (if s then .slt else .ult) .x (Arith.lit (Arith.topOf s n)) r) = decide (Arith.topOf s n < z) := by
    cases s
    · simp only [Bool.false_eq_true, ite_false] at hz ⊢
      exact ult_x (lit_x ρ _) hr (by rcases hn with rfl | rfl | rfl <;> decide) hz
    · simp only [ite_true] at hz ⊢
      exact slt_x (lit_x ρ _) hr (by rcases hn with rfl | rfl | rfl <;> decide) hz
  rw [hc, lit_x, hr]
  by_cases h : Arith.topOf s n < z
  · rw [ite_eq_left (by simpa using h), Int.min_eq_left (by omega)]
  · rw [ite_eq_right (by simpa using h), Int.min_eq_right (by omega)]

theorem lo_eval {ρ : SymEnv} {s : Bool} {n : Nat} {r : SymExpr} {z : Int} (hn : n = 8 ∨ n = 16 ∨ n = 32)
    (hr : evalSymExpr ρ r = BitVec.ofInt 64 z) (hz : -9223372036854775808 ≤ z ∧ z < 9223372036854775808) :
    evalSymExpr ρ (Arith.clampLo s n r) = BitVec.ofInt 64 (max (Arith.botOf s n) z) := by
  unfold Arith.clampLo
  rw [eval_ite, slt_x hr (lit_x ρ _) hz (by rcases hn with rfl | rfl | rfl <;> cases s <;> decide), lit_x, hr]
  by_cases h : z < Arith.botOf s n
  · rw [ite_eq_left (by simpa using h), Int.max_eq_left (by omega)]
  · rw [ite_eq_right (by simpa using h), Int.max_eq_right (by omega)]

theorem satBin_eval {n : Nat} {ρ : SymEnv} {x86 sub s : Bool} {op : A64Leaf.SymBin} {a b e : SymExpr} {x y z : Int} (hn : Bits n)
    (ha : evalSymExpr ρ a = BitVec.ofInt 64 x) (hb : evalSymExpr ρ b = BitVec.ofInt 64 y)
    (hx : (Ir.IT.mk s n).fits x = true) (hy : (Ir.IT.mk s n).fits y = true)
    (hr : evalSymExpr ρ (Arith.bin op .x a b) = BitVec.ofInt 64 z)
    (hz : n ≤ 32 → -9223372036854775808 ≤ z ∧ z < (if s then 9223372036854775808 else 18446744073709551616))
    (hsub : sub = true → z = x - y) (hpos : sub = false → s = false → 0 ≤ z)
    (h : Arith.satBin x86 sub s n op a b = some e) :
    evalSymExpr ρ e = BitVec.ofInt 64 ((Ir.IT.mk s n).clamp z) := by
  unfold Arith.satBin at h
  split at h
  · cases h
  rename_i h64
  have hn' : n = 8 ∨ n = 16 ∨ n = 32 := by have := hn.or; omega
  have hz' := hz (by omega)
  have hcl : ∀ w, (Ir.IT.mk s n).clamp w = max (Arith.botOf s n) (min (Arith.topOf s n) w) := by
    intro w; unfold Ir.IT.clamp Ir.IT.lo Ir.IT.hi Arith.botOf Arith.topOf; cases s <;> rfl
  rw [hcl]
  cases s
  · simp only [Bool.false_eq_true, ite_false] at h hz'
    have hb0 : Arith.botOf false n = 0 := rfl
    rw [hb0]
    have hxr := (fits_iff.mp hx)
    have hyr := (fits_iff.mp hy)
    cases sub
    · simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at h
      subst h
      have h0 := hpos rfl rfl
      rw [hi_eval hn' hr (by simp only [Bool.false_eq_true, ite_false]; omega)]
      congr 1
      have : 0 ≤ Arith.topOf false n := by rcases hn' with rfl | rfl | rfl <;> decide
      omega
    · have hzs := hsub rfl
      have hsm : x - y ≤ Arith.topOf false n ∧ -9223372036854775808 ≤ x - y ∧ x - y < 9223372036854775808 := by
        rcases hn' with rfl | rfl | rfl <;>
          simp only [Bool.false_eq_true, ite_false, Int.reducePow, Arith.topOf] at hxr hyr ⊢ <;> omega
      simp only [ite_true] at h
      split at h
      · cases h
        rw [lo_eval hn' hr (by omega), hb0]
        congr 1; omega
      · cases h
        rw [eval_ite, ult_x ha hb (by rcases hn' with rfl | rfl | rfl <;>
            simp only [Bool.false_eq_true, ite_false, Int.reducePow] at hxr <;> omega) (by rcases hn' with rfl | rfl | rfl <;>
            simp only [Bool.false_eq_true, ite_false, Int.reducePow] at hyr <;> omega), hr]
        by_cases hlt : x < y
        · rw [ite_eq_left (by simpa using hlt)]
          rw [show max 0 (min (Arith.topOf false n) z) = 0 by omega]; rfl
        · rw [ite_eq_right (by simpa using hlt)]
          congr 1; omega
  · simp only [ite_true, Option.some.injEq] at h hz'
    subst h
    have h1 := hi_eval (s := true) hn' hr (by simp only [ite_true]; exact hz')
    have ht : -9223372036854775808 ≤ Arith.topOf true n := by rcases hn' with rfl | rfl | rfl <;> decide
    exact lo_eval hn' h1 (by omega)

theorem mul_small {s : Bool} {n : Nat} {x y : Int} (hn : Bits n) (h : n ≤ 32)
    (hx : (Ir.IT.mk s n).fits x = true) (hy : (Ir.IT.mk s n).fits y = true) :
    -9223372036854775808 ≤ x * y ∧ x * y < (if s then 9223372036854775808 else 18446744073709551616) :=
  ArithMul.prod_small (by have := hn.or; omega) hx hy

theorem add_small {s sub : Bool} {n : Nat} {x y : Int} (hn : Bits n) (h : n ≤ 32)
    (hx : (Ir.IT.mk s n).fits x = true) (hy : (Ir.IT.mk s n).fits y = true) :
    -9223372036854775808 ≤ opOf sub x y ∧ opOf sub x y < (if s then 9223372036854775808 else 18446744073709551616) := by
  rw [fits_iff] at hx hy
  have hn' : n = 8 ∨ n = 16 ∨ n = 32 := by have := hn.or; omega
  rcases hn' with rfl | rfl | rfl <;> cases s <;> cases sub <;>
    simp only [opOf, Bool.false_eq_true, ite_false, ite_true, Nat.reduceSub, Int.reducePow] at hx hy ⊢ <;> omega

theorem masked_nat {y : Int} {n : Nat} (hn : n = 8 ∨ n = 16) :
    (BitVec.ofInt 64 y).toNat % n = (y % (n : Int)).toNat ∧ (BitVec.ofInt 64 y).toNat % 4294967296 % n = (y % (n : Int)).toNat := by
  rw [BitVec.toNat_ofInt]
  rcases hn with rfl | rfl <;> simp only [Nat.reducePow, Int.cast_ofNat_Int] <;> omega

theorem and_mask {n : Nat} (hn : n = 8 ∨ n = 16) (v : Nat) : v &&& (BitVec.ofNat 64 (n - 1)).toNat = v % n := by
  rcases hn with rfl | rfl
  · exact Nat.and_two_pow_sub_one_eq_mod v 3
  · exact Nat.and_two_pow_sub_one_eq_mod v 4

theorem wrapShift_eval {n : Nat} {ρ : SymEnv} {x86 shr s : Bool} {a b e : SymExpr} {x y : Int} (hn : Bits n)
    (ha : evalSymExpr ρ a = BitVec.ofInt 64 x) (hb : evalSymExpr ρ b = BitVec.ofInt 64 y)
    (hx : (Ir.IT.mk s n).fits x = true) (h : Arith.wrapShift x86 shr s n a b = some e) :
    evalSymExpr ρ e = BitVec.ofInt 64 (ArithShift.shRes shr ⟨s, n⟩ x ((Ir.IT.mk s n).masked y)) := by
  unfold Arith.wrapShift at h
  split at h
  · cases h
  rename_i h32
  have hn' : n = 8 ∨ n = 16 := by have := hn.or; omega
  have hm := masked_nat (y := y) hn'
  have hlt : (y % (n : Int)).toNat < n := by rcases hn' with h | h <;> subst h <;> omega
  change _ = BitVec.ofInt 64 (ArithShift.shRes shr ⟨s, n⟩ x (y % (n : Int)).toNat)
  split at h
  · rename_i c hc
    obtain rfl := litOf_some hc
    have hk : (c &&& BitVec.ofNat 64 (n - 1)).toNat = (y % (n : Int)).toNat := by
      rw [BitVec.toNat_and, and_mask hn', ← hm.1, ← hb]; rfl
    cases h
    split
    · rename_i h0
      rw [h0] at hk
      rw [← hk, show (0#64).toNat = 0 from rfl]
      unfold ArithShift.shRes
      rw [Int.pow_zero, Int.mul_one, Int.ediv_one, wrap_fits hn hx, ite_self]
      exact ha
    · exact ArithShift.shiftE_eval hn ha hx hk hlt
  · cases h
    refine ArithShift.shiftE_eval hn ha hx ?_ hlt
    rw [eval_bin, hb]
    cases x86
    · simp only [Bool.false_eq_true, ite_false, evalSymBin, A64.State.maskWidth, evalSymExpr]
      rw [BitVec.toNat_and, and_mask hn', hm.1]
    · simp only [ite_true, evalSymBin, evalSymExpr]
      rw [show A64.State.maskWidth .w (BitVec.ofNat 64 (n - 1)) = BitVec.ofNat 64 (n - 1) by rcases hn' with rfl | rfl <;> rfl]
      simp only [A64.State.maskWidth, BitVec.toNat_setWidth, BitVec.toNat_and]
      rw [and_mask hn']
      rw [show (BitVec.ofInt 64 y).toNat % 2 ^ 32 % 2 ^ 64 = (BitVec.ofInt 64 y).toNat % 4294967296 by omega, hm.2]
      omega

theorem wrap_case {n : Nat} {ρ : SymEnv} {s : Bool} {e : SymExpr} {z w : Int} (hn : Bits n) (hz : z = w)
    (h : evalSymExpr ρ e = BitVec.ofInt 64 ((Ir.IT.mk s n).wrap z)) :
    evalSymExpr ρ e = BitVec.ofInt 64 ((Ir.IT.mk s n).wrap w) ∧ (Ir.IT.mk s n).fits ((Ir.IT.mk s n).wrap w) = true := by
  subst hz
  exact ⟨h, int_wrap_fits _ (Bits.pos hn) _⟩

theorem sat_case {n : Nat} {ρ : SymEnv} {s : Bool} {e : SymExpr} {z : Int} (hn : Bits n)
    (h : evalSymExpr ρ e = BitVec.ofInt 64 ((Ir.IT.mk s n).clamp z)) :
    evalSymExpr ρ e = BitVec.ofInt 64 ((Ir.IT.mk s n).clamp z) ∧ (Ir.IT.mk s n).fits ((Ir.IT.mk s n).clamp z) = true :=
  ⟨h, clamp_fits hn⟩

theorem op_add (x y : Int) : opOf false x y = x + y := rfl

theorem op_sub (x y : Int) : opOf true x y = x - y := rfl

theorem totalOf_eval {n : Nat} {ρ : SymEnv} {x86 s : Bool} {o : Ir.Total} {a b e : SymExpr} {x y : Int} (hn : Bits n)
    (ha : evalSymExpr ρ a = BitVec.ofInt 64 x) (hb : evalSymExpr ρ b = BitVec.ofInt 64 y)
    (hx : (Ir.IT.mk s n).fits x = true) (hy : (Ir.IT.mk s n).fits y = true)
    (h : Arith.totalOf x86 o s n a b = some e) :
    evalSymExpr ρ e = BitVec.ofInt 64 (o.int ⟨s, n⟩ x y) ∧ (Ir.IT.mk s n).fits (o.int ⟨s, n⟩ x y) = true := by
  cases o <;> simp only [Arith.totalOf, reduceCtorEq] at h <;> simp only [Ir.Total.int]
  case addWrap =>
    split at h
    · exact wrap_case hn (by rw [op_add, Int.add_comm]) (wrapBin_eval hn hb ha hx h)
    · exact wrap_case hn (op_add x y) (wrapBin_eval hn ha hb hy h)
  case subWrap => exact wrap_case hn (op_sub x y) (wrapBin_eval hn ha hb hy h)
  case mulWrap =>
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      exact wrap_case hn rfl (norm_wrap hn (Or.inl (mul_x ha hb)))
    · cases h
  case addSat =>
    split at h
    · rename_i h64
      subst h64
      have h' := ArithSat.sat64_eval ha hb hx hy h
      simp only [ArithSat.satOf] at h'
      exact sat_case hn h'
    refine sat_case hn (satBin_eval (z := x + y) hn ha hb hx hy (add_x ha hb) ?_ (fun h => by cases h) ?_ h)
    · intro h32
      have := add_small (sub := false) hn h32 hx hy
      rwa [op_add] at this
    · intro _ hs
      subst hs
      rw [fits_iff] at hx hy
      simp only [Bool.false_eq_true, ite_false] at hx hy
      omega
  case subSat =>
    split at h
    · rename_i h64
      subst h64
      have h' := ArithSat.sat64_eval ha hb hx hy h
      simp only [ArithSat.satOf] at h'
      exact sat_case hn h'
    refine sat_case hn (satBin_eval (z := x - y) hn ha hb hx hy (sub_x ha hb) ?_ (fun _ => rfl) (fun h => by cases h) h)
    intro h32
    have := add_small (sub := true) hn h32 hx hy
    rwa [op_sub] at this
  case shlWrap =>
    exact ⟨wrapShift_eval hn ha hb hx h, ArithShift.shRes_fits (shr := false) hn hx⟩
  case shrWrap =>
    exact ⟨wrapShift_eval hn ha hb hx h, ArithShift.shRes_fits (shr := true) hn hx⟩
  case mulSat =>
    split at h
    · rename_i h64
      subst h64
      have h' := ArithSat.sat64_eval ha hb hx hy h
      simp only [ArithSat.satOf] at h'
      exact sat_case hn h'
    refine sat_case hn (satBin_eval (z := x * y) hn ha hb hx hy (mul_x ha hb) (fun h => mul_small hn h hx hy) (fun h => by cases h) ?_ h)
    intro _ hs
    subst hs
    exact ArithMul.prod_nonneg hx hy

def rangeOf (s : Bool) (z : Int) : Prop :=
  if s then -9223372036854775808 ≤ z ∧ z < 9223372036854775808 else 0 ≤ z ∧ z < 18446744073709551616

theorem eq_x {ρ : SymEnv} {s : Bool} {a b : SymExpr} {x y : Int} (ha : evalSymExpr ρ a = BitVec.ofInt 64 x)
    (hb : evalSymExpr ρ b = BitVec.ofInt 64 y) (hx : rangeOf s x) (hy : rangeOf s y) :
    evalSymCond ρ (.cmp .eq .x a b) = decide (x = y) := by
  simp only [evalSymCond, evalSymCmp, ha, hb]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  cases s
  · simp only [rangeOf, Bool.false_eq_true, ite_false] at hx hy
    exact ofInt_injU hx.1 hx.2 hy.1 hy.2
  · simp only [rangeOf, ite_true] at hx hy
    exact ofInt_inj hx.1 hx.2 hy.1 hy.2

def cmpRun (o : Ir.Total) (x y : Int) : Bool :=
  match o with
  | .eq => decide (x = y)
  | .ne => !decide (x = y)
  | .lt => decide (x < y)
  | .le => decide (x ≤ y)
  | .gt => decide (y < x)
  | .ge => decide (y ≤ x)
  | _ => false

theorem cmpOf_eval {ρ : SymEnv} {s : Bool} {o : Ir.Total} {a b : SymExpr} {c : SymCond} {x y : Int}
    (ha : evalSymExpr ρ a = BitVec.ofInt 64 x) (hb : evalSymExpr ρ b = BitVec.ofInt 64 y)
    (hx : rangeOf s x) (hy : rangeOf s y) (h : Arith.cmpOf o s a b = some c) :
    evalSymCond ρ c = cmpRun o x y := by
  have hlt : ∀ {a b : SymExpr} {x y : Int}, evalSymExpr ρ a = BitVec.ofInt 64 x → evalSymExpr ρ b = BitVec.ofInt 64 y →
      rangeOf s x → rangeOf s y → evalSymCond ρ (.cmp (if s then .slt else .ult) .x a b) = decide (x < y) := by
    intro a b x y ha hb hx hy
    cases s
    · simp only [rangeOf, Bool.false_eq_true, ite_false] at hx hy ⊢; exact ult_x ha hb hx hy
    · simp only [rangeOf, ite_true] at hx hy ⊢; exact slt_x ha hb hx hy
  have hle : ∀ {a b : SymExpr} {x y : Int}, evalSymExpr ρ a = BitVec.ofInt 64 x → evalSymExpr ρ b = BitVec.ofInt 64 y →
      rangeOf s x → rangeOf s y → evalSymCond ρ (.cmp (if s then .sle else .ule) .x a b) = decide (x ≤ y) := by
    intro a b x y ha hb hx hy
    cases s
    · simp only [rangeOf, Bool.false_eq_true, ite_false] at hx hy ⊢; exact ule_x ha hb hx hy
    · simp only [rangeOf, ite_true] at hx hy ⊢; exact sle_x ha hb hx hy
  unfold Arith.cmpOf at h
  cases o <;> simp only [reduceCtorEq, Option.some.injEq] at h <;> subst h
  · exact eq_x ha hb hx hy
  · have := eq_x ha hb hx hy
    simp only [cmpRun, ← this]
    simp only [evalSymCond, evalSymCmp, bne]
  · exact hlt ha hb hx hy
  · exact hle ha hb hx hy
  · exact hlt hb ha hy hx
  · exact hle hb ha hy hx

section Mem

variable {m : Nat} {a b e : SymExpr}

theorem clampHi_le (s : Bool) (n : Nat) (ha : exprMemLe m a) : exprMemLe m (Arith.clampHi s n a) :=
  exprMemLe_ite (condMemLe_cmp _ _ (exprMemLe_const _) ha) (exprMemLe_const _) ha

theorem clampLo_le (s : Bool) (n : Nat) (ha : exprMemLe m a) : exprMemLe m (Arith.clampLo s n a) :=
  exprMemLe_ite (condMemLe_cmp _ _ ha (exprMemLe_const _)) (exprMemLe_const _) ha

theorem wrapBin_le {x86 sub s : Bool} {n : Nat} (ha : exprMemLe m a) (hb : exprMemLe m b)
    (h : Arith.wrapBin x86 sub s n a b = some e) : exprMemLe m e := by
  unfold Arith.wrapBin at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact ArithMem.norm_le _ _ (ArithMem.bin_le _ _ ha (exprMemLe_const _)))
    | (cases h; exact ArithMem.norm_le _ _ (ArithMem.bin_le _ _ ha hb))

theorem satBin_le {x86 sub s : Bool} {n : Nat} {op : A64Leaf.SymBin} (ha : exprMemLe m a) (hb : exprMemLe m b)
    (h : Arith.satBin x86 sub s n op a b = some e) : exprMemLe m e := by
  have hr := ArithMem.bin_le op .x ha hb
  unfold Arith.satBin at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact clampLo_le _ _ (clampHi_le _ _ hr))
    | (cases h; exact clampLo_le _ _ hr)
    | (cases h; exact clampHi_le _ _ hr)
    | (cases h; exact exprMemLe_ite (condMemLe_cmp _ _ ha hb) (exprMemLe_const _) hr)

theorem wrapShift_le {x86 shr s : Bool} {n : Nat} (ha : exprMemLe m a) (hb : exprMemLe m b)
    (h : Arith.wrapShift x86 shr s n a b = some e) : exprMemLe m e := by
  unfold Arith.wrapShift at h
  split at h
  · cases h
  · split at h
    · cases h
      split
      · exact ha
      · exact ArithMem.shiftE_le _ _ _ ha (exprMemLe_const _)
    · cases h
      exact ArithMem.shiftE_le _ _ _ ha (ArithMem.bin_le _ _ hb (exprMemLe_const _))

theorem totalOf_le {x86 s : Bool} {n : Nat} {o : Ir.Total} (ha : exprMemLe m a) (hb : exprMemLe m b)
    (h : Arith.totalOf x86 o s n a b = some e) : exprMemLe m e := by
  cases o <;> simp only [Arith.totalOf, reduceCtorEq] at h
  case addWrap =>
    split at h
    · exact wrapBin_le hb ha h
    · exact wrapBin_le ha hb h
  case subWrap => exact wrapBin_le ha hb h
  case mulWrap =>
    split at h
    · cases h; exact ArithMem.norm_le _ _ (ArithMem.bin_le _ _ ha hb)
    · cases h
  case addSat =>
    split at h
    · exact ArithSat.sat64_le ha hb h
    · exact satBin_le ha hb h
  case subSat =>
    split at h
    · exact ArithSat.sat64_le ha hb h
    · exact satBin_le ha hb h
  case mulSat =>
    split at h
    · exact ArithSat.sat64_le ha hb h
    · exact satBin_le ha hb h
  case shlWrap => exact wrapShift_le ha hb h
  case shrWrap => exact wrapShift_le ha hb h

theorem cmpOf_le {s : Bool} {o : Ir.Total} {c : SymCond} (ha : exprMemLe m a) (hb : exprMemLe m b)
    (h : Arith.cmpOf o s a b = some c) : condMemLe m c := by
  unfold Arith.cmpOf at h
  cases o <;> simp only [reduceCtorEq, Option.some.injEq] at h <;> subst h <;>
    first | exact condMemLe_cmp _ _ ha hb | exact condMemLe_cmp _ _ hb ha

end Mem

end ArithTotal

end Leaf
