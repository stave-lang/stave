import Leaf.ArithShift
import Leaf.ArithMem

set_option autoImplicit false

namespace Leaf

open A64Leaf (SymExpr SymCond SymEnv evalSymExpr evalSymCond evalSymBin evalSymCmp evalSymUn eval_simpConst
  rbitBv clzBv it_rep_mod_bv exprMemLe exprMemLe_const exprMemLe_bin exprMemLe_un)
open ArithInt ArithBin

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

theorem countOf_eval {n : Nat} {ρ : SymEnv} {x86 s : Bool} {o : Ir.Total} {a e : SymExpr} {x y : Int} (hn : Bits n)
    (ha : evalSymExpr ρ a = BitVec.ofInt 64 x) (h : Arith.countOf x86 o n a = some e) :
    evalSymExpr ρ e = BitVec.ofInt 64 (o.int ⟨s, n⟩ x y) ∧ (Ir.IT.mk s n).fits (o.int ⟨s, n⟩ x y) = true := by
  have hN := hn.or
  cases o <;> simp only [Arith.countOf, reduceCtorEq] at h
  case clz =>
    simp only [Ir.Total.int]
    rw [ir_clz]
    refine ⟨?_, count_fits hn (run_le _ _)⟩
    rw [← small_eval (Nat.le_trans (run_le _ _) (by omega))]
    split at h
    · cases h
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

theorem countOf_le {m : Nat} {x86 : Bool} {o : Ir.Total} {n : Nat} {a e : SymExpr} (ha : exprMemLe m a)
    (h : Arith.countOf x86 o n a = some e) : exprMemLe m e := by
  have hu : ∀ (op : A64Leaf.SymUn) (wd : A64.Width) (b : SymExpr), exprMemLe m b → exprMemLe m (.un op wd b) :=
    fun op wd b hb => exprMemLe_un op wd hb
  cases o <;> simp only [Arith.countOf, reduceCtorEq] at h
  case clz =>
    split at h
    · cases h
    · split at h
      · cases h; exact hu _ _ _ ha
      · split at h
        · cases h; exact ArithMem.low_le (hu _ _ _ (ArithMem.low_le ha))
        · cases h
          exact ArithMem.low_le (ArithMem.bin_le _ _ (ArithMem.low_le (hu _ _ _ (ArithMem.low_le (ArithMem.bin_le _ _ ha (exprMemLe_const _))))) (exprMemLe_const _))
  case ctz =>
    split at h
    · cases h; exact hu _ _ _ (hu _ _ _ ha)
    · split at h
      · cases h; exact ArithMem.low_le (hu _ _ _ (ArithMem.low_le (hu _ _ _ (ArithMem.low_le ha))))
      · cases h
        exact ArithMem.low_le (hu _ _ _ (ArithMem.low_le (hu _ _ _ (ArithMem.low_le (ArithMem.bin_le _ _ (ArithMem.low_le ha) (exprMemLe_const _))))))

end ArithBits

end Leaf
