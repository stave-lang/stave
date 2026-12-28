import Leaf.ArithShift
import Leaf.ArithMem

set_option autoImplicit false

namespace Leaf

open A64Leaf (SymExpr SymCond SymEnv evalSymExpr evalSymCond evalSymBin evalSymCmp evalSymUn eval_simpConst
  rbitBv clzBv onesBv it_rep_mod_bv exprMemLe exprMemLe_const exprMemLe_bin exprMemLe_un)
open ArithInt ArithBin ArithDiv

namespace ArithBits

def run (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => if f 0 then 0 else run (fun i => f (i + 1)) n + 1

theorem run_succ (f : Nat → Bool) (n : Nat) : run f (n + 1) = if f 0 then 0 else run (fun i => f (i + 1)) n + 1 := rfl

theorem run_congr : ∀ (n : Nat) (f g : Nat → Bool), (∀ j, j < n → f j = g j) → run f n = run g n
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    unfold run
    rw [h 0 (by omega), run_congr n (fun i => f (i + 1)) (fun i => g (i + 1)) (fun j hj => h (j + 1) (by omega))]

theorem run_le : ∀ (n : Nat) (f : Nat → Bool), run f n ≤ n
  | 0, _ => Nat.le_refl _
  | n + 1, f => by
    unfold run
    split
    · omega
    · have := run_le n (fun i => f (i + 1)); omega

theorem run_take : ∀ (n : Nat) (f : Nat → Bool), (((List.range n).map f).takeWhile (!·)).length = run f n
  | 0, _ => rfl
  | n + 1, f => by
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map]
    unfold run
    cases h : f 0
    · simp only [Bool.not_false, List.takeWhile_cons_of_pos, List.length_cons, Bool.false_eq_true, ite_false]
      rw [← run_take n (fun i => f (i + 1))]
      rfl
    · simp

theorem run_skip : ∀ (m n : Nat) (f : Nat → Bool), (∀ j, j < m → f j = false) → run f (m + n) = m + run (fun j => f (m + j)) n
  | 0, n, f, _ => by
    rw [Nat.zero_add, Nat.zero_add]
    exact run_congr n _ _ (fun j _ => by rw [Nat.zero_add])
  | m + 1, n, f, h => by
    rw [show m + 1 + n = (m + n) + 1 by omega, run_succ, h 0 (by omega)]
    simp only [Bool.false_eq_true, ite_false]
    rw [run_skip m n (fun i => f (i + 1)) (fun j hj => h (j + 1) (by omega))]
    rw [run_congr n (fun j => f (m + j + 1)) (fun j => f (m + 1 + j)) (fun j _ => by congr 1; omega)]
    omega

theorem run_stop : ∀ (n m : Nat) (f : Nat → Bool), f n = true → n < m → run f m = run f n
  | 0, m + 1, f, h, _ => by unfold run; rw [h]; rfl
  | n + 1, m + 1, f, h, hm => by
    unfold run
    rw [run_stop n m (fun i => f (i + 1)) h (by omega)]

theorem clz_go (v : BitVec 64) (bits : Nat) : ∀ (k i acc : Nat), bits - i ≤ k → i ≤ bits →
    clzBv.go v bits i acc = acc + run (fun j => v.getLsbD (bits - 1 - (i + j))) (bits - i)
  | 0, i, acc, h, hi => by
    unfold clzBv.go
    rw [ite_eq_left (by omega), show bits - i = 0 by omega]; rfl
  | k + 1, i, acc, h, hi => by
    unfold clzBv.go
    split
    · rw [show bits - i = 0 by omega]; rfl
    · rw [show bits - i = (bits - (i + 1)) + 1 by omega]
      rw [run_succ]
      simp only [Nat.add_zero]
      split
      · rfl
      · rw [clz_go v bits k (i + 1) (acc + 1) (by omega) (by omega),
          run_congr _ (fun j => v.getLsbD (bits - 1 - (i + 1 + j))) (fun j => v.getLsbD (bits - 1 - (i + (j + 1))))
            (fun j _ => by congr 1; omega)]
        omega

theorem clz_run (v : BitVec 64) (bits : Nat) : clzBv v bits = run (fun j => v.getLsbD (bits - 1 - j)) bits := by
  unfold clzBv
  rw [clz_go v bits bits 0 0 (by omega) (by omega), Nat.zero_add, Nat.sub_zero]
  exact run_congr _ _ _ (fun j _ => by rw [Nat.zero_add])

theorem rbit_go (v : BitVec 64) (bits : Nat) (hb : bits ≤ 64) : ∀ (k i : Nat) (acc : BitVec 64), bits - i ≤ k → i ≤ bits →
    ∀ q, q < bits → (rbitBv.go v bits i acc).getLsbD q =
      (acc.getLsbD q || (decide (i ≤ bits - 1 - q) && v.getLsbD (bits - 1 - q)))
  | 0, i, acc, h, hi, q, hq => by
    unfold rbitBv.go
    rw [ite_eq_left (by omega), show decide (i ≤ bits - 1 - q) = false from decide_eq_false (by omega)]
    simp
  | k + 1, i, acc, h, hi, q, hq => by
    unfold rbitBv.go
    split
    · rw [show decide (i ≤ bits - 1 - q) = false from decide_eq_false (by omega)]; simp
    · dsimp only
      rw [rbit_go v bits hb k (i + 1) _ (by omega) (by omega) q hq, BitVec.getLsbD_or]
      by_cases he : i = bits - 1 - q
      · subst he
        rw [show decide (bits - 1 - q + 1 ≤ bits - 1 - q) = false from decide_eq_false (by omega)]
        cases hv : v.getLsbD (bits - 1 - q)
        · simp
        · simp only [ite_true, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
          rw [show bits - 1 - (bits - 1 - q) = q by omega]
          simp [show q < 64 by omega]
      · have hz : (if v.getLsbD i = true then 1#64 <<< (bits - 1 - i) else 0#64).getLsbD q = false := by
          split
          · rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
            by_cases h1 : q < bits - 1 - i
            · simp [h1]
            · rw [show decide (q - (bits - 1 - i) = 0) = false from decide_eq_false (by omega)]; simp
          · simp
        rw [hz, Bool.or_false]
        congr 2
        rw [decide_eq_decide]; omega

theorem rbit_bit (v : BitVec 64) (bits : Nat) (hb : bits ≤ 64) (q : Nat) (hq : q < bits) :
    (rbitBv v bits).getLsbD q = v.getLsbD (bits - 1 - q) := by
  unfold rbitBv
  rw [rbit_go v bits hb bits 0 _ (by omega) (by omega) q hq]
  simp

theorem ctz_run (v : BitVec 64) (bits : Nat) (hb : bits ≤ 64) : clzBv (rbitBv v bits) bits = run (fun j => v.getLsbD j) bits := by
  rw [clz_run]
  apply run_congr
  intro j hj
  rw [rbit_bit v bits hb _ (by omega)]
  congr 1; omega

theorem ir_ctz (n x : Nat) : ((Ir.bitsOf n x).takeWhile (!·)).length = run x.testBit n := run_take n _

theorem ir_clz (n x : Nat) : ((Ir.bitsOf n x).reverse.takeWhile (!·)).length = run (fun j => x.testBit (n - 1 - j)) n := by
  have h : (Ir.bitsOf n x).reverse = (List.range n).map (fun j => x.testBit (n - 1 - j)) := by
    unfold Ir.bitsOf
    rw [← List.map_reverse]
    have hr : (List.range n).reverse = (List.range n).map (fun j => n - 1 - j) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_reverse, List.length_range, List.getElem_range, List.getElem_map]
    rw [hr, List.map_map]; rfl
  rw [h]
  exact run_take n _

theorem rep_bit {s : Bool} {n : Nat} {x : Int} (hn : n ≤ 64) (j : Nat) (hj : j < n) :
    ((Ir.IT.mk s n).rep x).testBit j = (BitVec.ofInt 64 x).getLsbD j := by
  rw [← it_rep_mod_bv s n hn, Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and]; rfl

theorem small_eval {k : Nat} (h : k ≤ 64) : BitVec.ofNat 64 k = BitVec.ofInt 64 (k : Int) := (BitVec.ofInt_natCast 64 k).symm

theorem low_small {ρ : SymEnv} {e : SymExpr} {k : Nat} (h : evalSymExpr ρ e = BitVec.ofNat 64 k) (hk : k ≤ 64) :
    evalSymExpr ρ (Arith.low e) = BitVec.ofNat 64 k := by
  rw [eval_low, h]
  apply BitVec.eq_of_toNat_eq
  simp only [A64.State.maskWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem low_bit (ρ : SymEnv) (e : SymExpr) (j : Nat) (hj : j < 32) :
    (evalSymExpr ρ (Arith.low e)).getLsbD j = (evalSymExpr ρ e).getLsbD j := by
  rw [eval_low]
  simp only [A64.State.maskWidth, BitVec.getLsbD_setWidth]
  simp [hj, show j < 64 by omega]

theorem mask_bit (v : BitVec 64) (j : Nat) (hj : j < 32) : (A64.State.maskWidth .w v).getLsbD j = v.getLsbD j := by
  simp only [A64.State.maskWidth, BitVec.getLsbD_setWidth]
  simp [hj, show j < 64 by omega]

theorem ones_bit (n j : Nat) (hj : j < 64) : (BitVec.ofNat 64 (2 ^ n - 1)).getLsbD j = decide (j < n) := by
  simp only [BitVec.getLsbD, BitVec.toNat_ofNat]
  rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one]
  simp [hj]

theorem one_bit (n j : Nat) (hj : j < 64) : (BitVec.ofNat 64 (2 ^ n)).getLsbD j = decide (n = j) := by
  simp only [BitVec.getLsbD, BitVec.toNat_ofNat]
  rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
  simp [hj]

theorem clz_w {ρ : SymEnv} {e : SymExpr} : evalSymExpr ρ (.un .clz .w e) = BitVec.ofNat 64 (clzBv (evalSymExpr ρ e) 32) := rfl

theorem clz_x {ρ : SymEnv} {e : SymExpr} : evalSymExpr ρ (.un .clz .x e) = BitVec.ofNat 64 (clzBv (evalSymExpr ρ e) 64) := rfl

theorem rbit_w {ρ : SymEnv} {e : SymExpr} :
    evalSymExpr ρ (.un .rbit .w e) = rbitBv (A64.State.maskWidth .w (evalSymExpr ρ e)) 32 := rfl

theorem rbit_x {ρ : SymEnv} {e : SymExpr} : evalSymExpr ρ (.un .rbit .x e) = rbitBv (evalSymExpr ρ e) 64 := rfl

theorem ctz32 {ρ : SymEnv} {e : SymExpr} :
    evalSymExpr ρ (Arith.low (.un .clz .w (Arith.low (.un .rbit .w e)))) =
      BitVec.ofNat 64 (run (fun j => (evalSymExpr ρ e).getLsbD j) 32) := by
  refine low_small ?_ (Nat.le_trans (run_le _ _) (by omega))
  rw [clz_w, clz_run]
  congr 1
  apply run_congr
  intro j hj
  rw [low_bit ρ _ _ (by omega), rbit_w, rbit_bit _ 32 (by omega) _ (by omega), mask_bit _ _ (by omega)]
  congr 1; omega

theorem count_fits {s : Bool} {n k : Nat} (hn : Bits n) (hk : k ≤ n) : (Ir.IT.mk s n).fits (k : Int) = true := by
  rw [fits_iff]
  rcases hn.or with rfl | rfl | rfl | rfl <;> cases s <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, Nat.reduceSub, Int.reducePow] <;> omega

def ones (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => ones f n + (f n).toNat

theorem ones_congr : ∀ (n : Nat) (f g : Nat → Bool), (∀ j, j < n → f j = g j) → ones f n = ones g n
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    unfold ones
    rw [h n (by omega), ones_congr n f g (fun j hj => h j (by omega))]

theorem ones_le : ∀ (n : Nat) (f : Nat → Bool), ones f n ≤ n
  | 0, _ => Nat.le_refl _
  | n + 1, f => by
    unfold ones
    have := ones_le n f
    cases f n <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

theorem ones_skip (f : Nat → Bool) (n : Nat) : ∀ m, n ≤ m → (∀ j, n ≤ j → j < m → f j = false) → ones f m = ones f n
  | 0, h, _ => by rw [show n = 0 by omega]
  | m + 1, h, hz => by
    by_cases he : n = m + 1
    · rw [he]
    · show ones f m + (f m).toNat = ones f n
      rw [hz m (by omega) (by omega), ones_skip f n m (by omega) (fun j h1 h2 => hz j h1 (by omega))]
      rfl

theorem ones_run (v : BitVec 64) : ∀ n, onesBv v n = ones v.getLsbD n
  | 0 => rfl
  | n + 1 => by unfold onesBv ones; rw [ones_run v n]

theorem ir_ones (x : Nat) : ∀ n, ((Ir.bitsOf n x).filter id).length = ones x.testBit n
  | 0 => rfl
  | n + 1 => by
    have ih := ir_ones x n
    unfold Ir.bitsOf at ih ⊢
    unfold ones
    rw [List.range_succ, List.map_append, List.filter_append, List.length_append, ih]
    cases h : x.testBit n <;> simp [h]

theorem run_all : ∀ (n : Nat) (f : Nat → Bool), (∀ j, j < n → f j = false) → run f n = n
  | 0, _, _ => rfl
  | n + 1, f, h => by
    rw [run_succ, h 0 (by omega), run_all n _ (fun j hj => h (j + 1) (by omega))]
    rfl

theorem run_short : ∀ (n m : Nat) (f : Nat → Bool), (∃ j, j < n ∧ f j = true) → n ≤ m → run f m = run f n
  | 0, _, _, h, _ => by obtain ⟨j, hj, _⟩ := h; omega
  | n + 1, 0, _, _, h => by omega
  | n + 1, m + 1, f, h, hm => by
    rw [run_succ, run_succ]
    cases h0 : f 0
    · obtain ⟨j, hj, hf⟩ := h
      rw [run_short n m (fun i => f (i + 1)) ?_ (by omega)]
      cases j with
      | zero => rw [h0] at hf; cases hf
      | succ j => exact ⟨j, by omega, hf⟩
    · rfl

theorem only_bits {n : Nat} {ρ : SymEnv} {s : Bool} {a : SymExpr} {x : Int} (hn : Bits n)
    (ha : evalSymExpr ρ a = BitVec.ofInt 64 x) (hx : (Ir.IT.mk s n).fits x = true) (j : Nat) :
    (evalSymExpr ρ (Arith.onlyBits s n a)).getLsbD j = (decide (j < n) && ((Ir.IT.mk s n).rep x).testBit j) := by
  have hn64 : n ≤ 64 := by rcases hn.or with h | h | h | h <;> omega
  have hbig : ¬ j < n → (evalSymExpr ρ (Arith.onlyBits s n a)).getLsbD j = false := by
    intro hj
    unfold Arith.onlyBits
    split
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      rw [eval_simpConst]
      simp only [evalSymExpr, evalSymUn, A64.State.maskWidth, A64Leaf.zextBv]
      rw [ite_eq_right (by omega), BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, decide_eq_false hj]
      simp
    · rename_i hc
      by_cases h64 : n = 64
      · exact BitVec.getLsbD_of_ge _ _ (by omega)
      · have hs : s = false := by
          cases s
          · rfl
          · exact absurd (by simp only [Bool.true_and, decide_eq_true_eq]; omega) hc
        subst hs
        obtain ⟨m, rfl, hm, _⟩ := nat_of hn hx
        rw [ha, BitVec.ofInt_natCast, BitVec.getLsbD_ofNat]
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))]
        simp
  by_cases hj : j < n
  · rw [decide_eq_true hj, Bool.true_and, rep_bit hn64 j hj]
    unfold Arith.onlyBits
    split
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      rw [eval_simpConst]
      simp only [evalSymExpr, evalSymUn, A64.State.maskWidth, A64Leaf.zextBv]
      rw [ite_eq_right (by omega), BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, decide_eq_true hj, ha]
      simp [show j < 64 by omega]
    · rw [ha]
  · rw [hbig hj, decide_eq_false hj, Bool.false_and]

theorem zero_test {ρ : SymEnv} {z t f : SymExpr} : evalSymExpr ρ (.ite (.cmp .eq .x z Arith.zero) t f) =
    if evalSymExpr ρ z = 0#64 then evalSymExpr ρ t else evalSymExpr ρ f := by
  simp only [evalSymExpr, evalSymCond, evalSymCmp, Arith.zero, beq_iff_eq]

theorem no_bits {n : Nat} {v : BitVec 64} {f : Nat → Bool} (hv : ∀ j, v.getLsbD j = (decide (j < n) && f j)) :
    v = 0#64 ∧ (∀ j, j < n → f j = false) ∨ v ≠ 0#64 ∧ ∃ j, j < n ∧ f j = true := by
  by_cases h : ∃ j, j < n ∧ f j = true
  · refine Or.inr ⟨?_, h⟩
    obtain ⟨j, hj, hf⟩ := h
    intro h0
    have := hv j
    rw [h0, decide_eq_true hj, hf] at this
    simp at this
  · have hall : ∀ j, j < n → f j = false := by
      intro j hj
      cases hf : f j
      · rfl
      · exact absurd ⟨j, hj, hf⟩ h
    refine Or.inl ⟨?_, hall⟩
    apply BitVec.eq_of_getLsbD_eq
    intro j _
    rw [hv j]
    by_cases hj : j < n
    · rw [hall j hj]; simp
    · rw [decide_eq_false hj]; simp

theorem clz_x86 {n : Nat} {ρ : SymEnv} {z : SymExpr} {f : Nat → Bool} (h0 : 0 < n) (hn : n ≤ 64)
    (hz : ∀ j, (evalSymExpr ρ z).getLsbD j = (decide (j < n) && f j)) :
    evalSymExpr ρ (Arith.bin .sub .x (.const (BitVec.ofNat 64 (n - 1)))
      (.ite (.cmp .eq .x z Arith.zero) (.const (-1#64)) (.bin .sub .x (.const 63#64) (.un .clz .x z)))) =
      BitVec.ofNat 64 (run (fun j => f (n - 1 - j)) n) := by
  have hr := run_le n (fun j => f (n - 1 - j))
  rw [eval_bin, zero_test]
  rcases no_bits hz with ⟨h, hall⟩ | ⟨h, hsome⟩
  · rw [ite_eq_left h, run_all n _ (fun j hj => hall _ (by omega))]
    simp only [evalSymExpr, evalSymBin, A64.State.maskWidth]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_neg]
    omega
  · rw [ite_eq_right h]
    have hc : evalSymExpr ρ (.un .clz .x z) = BitVec.ofNat 64 ((64 - n) + run (fun j => f (n - 1 - j)) n) := by
      rw [clz_x, clz_run]
      have hs := run_skip (64 - n) n (fun j => (evalSymExpr ρ z).getLsbD (64 - 1 - j)) (fun j hj => by
        show (evalSymExpr ρ z).getLsbD (64 - 1 - j) = false
        rw [hz, decide_eq_false (by omega), Bool.false_and])
      rw [show 64 - n + n = 64 by omega] at hs
      rw [hs]
      congr 2
      apply run_congr
      intro j hj
      show (evalSymExpr ρ z).getLsbD (64 - 1 - (64 - n + j)) = _
      rw [hz, decide_eq_true (by omega), Bool.true_and]
      congr 1; omega
    generalize run (fun j => f (n - 1 - j)) n = k at hc hr ⊢
    show evalSymBin .sub .x (BitVec.ofNat 64 (n - 1)) (evalSymBin .sub .x 63#64 (evalSymExpr ρ (.un .clz .x z))) = _
    rw [hc]
    simp only [evalSymBin, A64.State.maskWidth]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega

theorem ctz_x86 {n : Nat} {ρ : SymEnv} {z : SymExpr} {f : Nat → Bool} (hn : n ≤ 64)
    (hz : ∀ j, (evalSymExpr ρ z).getLsbD j = (decide (j < n) && f j)) :
    evalSymExpr ρ (.ite (.cmp .eq .x z Arith.zero) (.const (BitVec.ofNat 64 n)) (.un .clz .x (.un .rbit .x z))) =
      BitVec.ofNat 64 (run f n) := by
  rw [zero_test]
  rcases no_bits hz with ⟨h, hall⟩ | ⟨h, j, hj, hf⟩
  · rw [ite_eq_left h, run_all n _ hall]; rfl
  · rw [ite_eq_right h, clz_x, rbit_x, ctz_run _ 64 (by omega)]
    have hz' : ∀ j, j < n → (evalSymExpr ρ z).getLsbD j = f j := fun j hj => by rw [hz, decide_eq_true hj, Bool.true_and]
    rw [run_short n 64 _ ⟨j, hj, by rw [hz' j hj]; exact hf⟩ hn]
    congr 1
    exact run_congr _ _ _ hz'

theorem countOf_eval {n : Nat} {ρ : SymEnv} {x86 s : Bool} {o : Ir.Total} {a e : SymExpr} {x y : Int} (hn : Bits n)
    (ha : evalSymExpr ρ a = BitVec.ofInt 64 x) (hx : (Ir.IT.mk s n).fits x = true) (h : Arith.countOf x86 o s n a = some e) :
    evalSymExpr ρ e = BitVec.ofInt 64 (o.int ⟨s, n⟩ x y) ∧ (Ir.IT.mk s n).fits (o.int ⟨s, n⟩ x y) = true := by
  have hN := hn.or
  have hn64 : n ≤ 64 := by omega
  have hz := only_bits hn ha hx
  cases o <;> simp only [Arith.countOf, reduceCtorEq] at h
  case popcount =>
    simp only [Ir.Total.int]
    rw [ir_ones]
    refine ⟨?_, count_fits hn (ones_le _ _)⟩
    rw [← small_eval (Nat.le_trans (ones_le _ _) hn64)]
    split at h
    · cases h
      show BitVec.ofNat 64 (onesBv _ 64) = _
      rw [ones_run, ones_skip _ n 64 hn64 (fun j h1 _ => by rw [hz, decide_eq_false (by omega), Bool.false_and])]
      congr 1
      exact ones_congr _ _ _ (fun j hj => by rw [hz, decide_eq_true hj, Bool.true_and])
    · split at h
      · rename_i h32
        cases h
        show BitVec.ofNat 64 (onesBv _ 32) = _
        rw [ones_run, h32]
        congr 1
        exact ones_congr _ _ _ (fun j hj => by rw [rep_bit (by omega) _ (by omega), ha])
      · cases h
        show BitVec.ofNat 64 (onesBv _ 64) = _
        have hb : ∀ j, j < 64 → (evalSymExpr ρ (Arith.bin .and .x a (.const (BitVec.ofNat 64 (2 ^ n - 1))))).getLsbD j =
            ((BitVec.ofInt 64 x).getLsbD j && decide (j < n)) := by
          intro j hj
          rw [eval_bin]
          simp only [evalSymBin, A64.State.maskWidth, evalSymExpr]
          rw [BitVec.getLsbD_and, ha, ones_bit n j hj]
        rw [ones_run, ones_skip _ n 64 hn64 (fun j h1 h2 => by rw [hb j h2, decide_eq_false (by omega), Bool.and_false])]
        congr 1
        exact ones_congr _ _ _ (fun j hj => by
          rw [hb j (by omega), decide_eq_true hj, Bool.and_true, rep_bit hn64 _ hj])
  case clz =>
    simp only [Ir.Total.int]
    rw [ir_clz]
    refine ⟨?_, count_fits hn (run_le _ _)⟩
    rw [← small_eval (Nat.le_trans (run_le _ _) (by omega))]
    split at h
    · cases h
      exact clz_x86 (Bits.pos hn) hn64 hz
    · split at h
      · rename_i h64
        cases h
        rw [clz_x, clz_run, h64]
        congr 1
        apply run_congr
        intro j hj
        rw [rep_bit (by omega) _ (by omega), ha]
      · split at h
        · rename_i h32
          cases h
          rw [h32]
          refine low_small ?_ (Nat.le_trans (run_le _ _) (by omega))
          rw [clz_w, clz_run]
          congr 1
          apply run_congr
          intro j hj
          rw [low_bit ρ _ _ (by omega), rep_bit (by omega) _ (by omega), ha]
        · rename_i h64 h32
          cases h
          have hn32 : n < 32 := by omega
          refine low_small ?_ (Nat.le_trans (run_le _ _) (by omega))
          have hc : evalSymExpr ρ (Arith.low (.un .clz .w (Arith.low (Arith.bin .and .x a (.const (BitVec.ofNat 64 (2 ^ n - 1))))))) =
              BitVec.ofNat 64 ((32 - n) + run (fun j => ((Ir.IT.mk s n).rep x).testBit (n - 1 - j)) n) := by
            have hr := run_le n (fun j => ((Ir.IT.mk s n).rep x).testBit (n - 1 - j))
            refine low_small ?_ (by omega)
            rw [clz_w, clz_run]
            congr 1
            have hbit : ∀ j, j < 32 → (evalSymExpr ρ (Arith.low (Arith.bin .and .x a (.const (BitVec.ofNat 64 (2 ^ n - 1)))))).getLsbD j =
                ((BitVec.ofInt 64 x).getLsbD j && decide (j < n)) := by
              intro j hj
              rw [low_bit ρ _ _ hj, eval_bin]
              simp only [evalSymBin, A64.State.maskWidth, evalSymExpr]
              rw [BitVec.getLsbD_and, ha, ones_bit n j (by omega)]
            have hs := run_skip (32 - n) n (fun j => (evalSymExpr ρ (Arith.low (Arith.bin .and .x a (.const (BitVec.ofNat 64 (2 ^ n - 1)))))).getLsbD (32 - 1 - j))
              (fun j hj => by
                show (evalSymExpr ρ _).getLsbD (32 - 1 - j) = false
                rw [hbit _ (by omega), decide_eq_false (by omega : ¬ (32 - 1 - j < n)), Bool.and_false])
            rw [show 32 - n + n = 32 by omega] at hs
            rw [hs]
            congr 1
            apply run_congr
            intro j hj
            rw [hbit _ (by omega), decide_eq_true (by omega : 32 - 1 - (32 - n + j) < n), Bool.and_true, rep_bit (by omega) _ (by omega)]
            congr 1; omega
          have hr := run_le n (fun j => ((Ir.IT.mk s n).rep x).testBit (n - 1 - j))
          generalize run (fun j => ((Ir.IT.mk s n).rep x).testBit (n - 1 - j)) n = k at hc hr ⊢
          rw [eval_bin, hc]
          apply BitVec.eq_of_toNat_eq
          simp only [evalSymBin, A64.State.maskWidth, evalSymExpr, BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
          omega
  case ctz =>
    simp only [Ir.Total.int]
    rw [ir_ctz]
    refine ⟨?_, count_fits hn (run_le _ _)⟩
    rw [← small_eval (Nat.le_trans (run_le _ _) (by omega))]
    split at h
    · cases h
      exact ctz_x86 hn64 hz
    split at h
    · rename_i h64
      cases h
      rw [clz_x, rbit_x, ctz_run _ 64 (by omega), h64]
      congr 1
      apply run_congr
      intro j hj
      rw [rep_bit (by omega) _ (by omega), ha]
    · split at h
      · rename_i h32
        cases h
        rw [ctz32, h32]
        congr 1
        apply run_congr
        intro j hj
        rw [low_bit ρ _ _ (by omega), rep_bit (by omega) _ (by omega), ha]
      · rename_i h64 h32
        cases h
        rw [ctz32]
        congr 1
        have hbit : ∀ j, j < 32 → (evalSymExpr ρ (Arith.low (Arith.bin .or .w (Arith.low a) (.const (BitVec.ofNat 64 (2 ^ n)))))).getLsbD j =
            ((BitVec.ofInt 64 x).getLsbD j || decide (n = j)) := by
          intro j hj
          rw [low_bit ρ _ _ hj, eval_bin]
          simp only [evalSymBin]
          rw [mask_bit _ _ hj, BitVec.getLsbD_or, mask_bit _ _ hj, mask_bit _ _ hj, low_bit ρ _ _ hj, ha]
          simp only [evalSymExpr]
          rw [one_bit n j (by omega)]
        rw [run_stop n 32 _ (by show (evalSymExpr ρ _).getLsbD n = true; rw [hbit _ (by omega)]; simp) (by omega)]
        apply run_congr
        intro j hj
        show (evalSymExpr ρ _).getLsbD j = _
        rw [hbit _ (by omega), rep_bit (by omega) _ (by omega), decide_eq_false (by omega : ¬ n = j), Bool.or_false]

theorem onlyBits_le {m n : Nat} {s : Bool} {a : SymExpr} (ha : exprMemLe m a) : exprMemLe m (Arith.onlyBits s n a) := by
  unfold Arith.onlyBits
  split
  · exact A64Leaf.exprMemLe_simpConst (exprMemLe_un _ _ ha)
  · exact ha

theorem countOf_le {m : Nat} {x86 s : Bool} {o : Ir.Total} {n : Nat} {a e : SymExpr} (ha : exprMemLe m a)
    (h : Arith.countOf x86 o s n a = some e) : exprMemLe m e := by
  have hu : ∀ (op : A64Leaf.SymUn) (wd : A64.Width) (b : SymExpr), exprMemLe m b → exprMemLe m (.un op wd b) :=
    fun op wd b hb => exprMemLe_un op wd hb
  have hz := onlyBits_le (s := s) (n := n) ha
  have hc := fun v => exprMemLe_const (bound := m) v
  have hq := A64Leaf.condMemLe_cmp .eq .x hz (hc 0#64)
  cases o <;> simp only [Arith.countOf, reduceCtorEq] at h
  case popcount =>
    split at h
    · cases h; exact hu _ _ _ hz
    · split at h
      · cases h; exact hu _ _ _ ha
      · cases h; exact hu _ _ _ (ArithMem.bin_le _ _ ha (hc _))
  case clz =>
    split at h
    · cases h
      exact ArithMem.bin_le _ _ (hc _) (A64Leaf.exprMemLe_ite hq (hc _) (exprMemLe_bin _ _ (hc _) (hu _ _ _ hz)))
    · split at h
      · cases h; exact hu _ _ _ ha
      · split at h
        · cases h; exact ArithMem.low_le (hu _ _ _ (ArithMem.low_le ha))
        · cases h
          exact ArithMem.low_le (ArithMem.bin_le _ _ (ArithMem.low_le (hu _ _ _ (ArithMem.low_le (ArithMem.bin_le _ _ ha (exprMemLe_const _))))) (exprMemLe_const _))
  case ctz =>
    split at h
    · cases h; exact A64Leaf.exprMemLe_ite hq (hc _) (hu _ _ _ (hu _ _ _ hz))
    split at h
    · cases h; exact hu _ _ _ (hu _ _ _ ha)
    · split at h
      · cases h; exact ArithMem.low_le (hu _ _ _ (ArithMem.low_le (hu _ _ _ (ArithMem.low_le ha))))
      · cases h
        exact ArithMem.low_le (hu _ _ _ (ArithMem.low_le (hu _ _ _ (ArithMem.low_le (ArithMem.bin_le _ _ (ArithMem.low_le ha) (exprMemLe_const _))))))

end ArithBits

end Leaf
