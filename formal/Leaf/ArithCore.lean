import Leaf.ArithMagic

set_option autoImplicit false

namespace Leaf

open A64Leaf (SymExpr SymCond SymEnv evalSymExpr evalSymCond evalSymBin evalSymCmp evalSymUn eval_simpConst
  sextBv zextBv int_wrap_fits)
open ArithInt ArithBin ArithMul ArithDiv

namespace ArithShift

theorem divRem_good {ρ : SymEnv} {x86 rem s : Bool} {n : Nat} {a b : SymExpr} {x y : Int} {o : Out} (hn : Bits n)
    (ha : evalSymExpr ρ a = BitVec.ofInt 64 x) (hb : evalSymExpr ρ b = BitVec.ofInt 64 y)
    (hx : (Ir.IT.mk s n).fits x = true) (hy : (Ir.IT.mk s n).fits y = true)
    (h : Arith.divRem x86 rem s n a b = some o) : Good ρ ⟨s, n⟩ (divRes ⟨s, n⟩ rem x y) o := by
  unfold Arith.divRem at h
  split at h
  · rename_i c hc
    obtain rfl := litOf_some hc
    split at h
    · rename_i o' ho
      cases h
      cases s
      · simp only [Bool.false_eq_true, ite_false] at ho
        exact divConst_good hn ha hb hx hy ho
      · simp only [ite_true] at ho
        exact divPow_good hn ha hb hx hy ho
    · split at h
      · cases h
      · exact ArithMagic.divMagic_good hn ha hb hx hy h
  · exact divVar_good hn ha hb hx hy h

theorem arithCore_good {ρ : SymEnv} {x86 s : Bool} {op : Ir.Arith} {n : Nat} {a b : SymExpr} {x y : Int} {o : Out} (hn : Bits n)
    (ha : evalSymExpr ρ a = BitVec.ofInt 64 x) (hx : (Ir.IT.mk s n).fits x = true)
    (hb : op ≠ .neg → evalSymExpr ρ b = BitVec.ofInt 64 y)
    (hy : op ≠ .neg → if Arith.isShift op then -9223372036854775808 ≤ y ∧ y < 18446744073709551616 else (Ir.IT.mk s n).fits y = true)
    (h : Arith.arithCore x86 op s n a b = some o) : Good ρ ⟨s, n⟩ (op.run ⟨s, n⟩ x y) o := by
  cases op with
  | neg => exact negStep_good hn ha hx h
  | shl =>
    rw [run_shl]
    exact shiftStep_good hn ha (hb (by decide)) hx (hy (by decide)) h
  | shr =>
    rw [run_shr]
    exact shiftStep_good hn ha (hb (by decide)) hx (hy (by decide)) h
  | rem =>
    rw [run_rem]
    exact divRem_good hn ha (hb (by decide)) hx (hy (by decide)) h
  | div =>
    rw [run_div]
    simp only [Arith.arithCore] at h
    split at h
    · cases h
    · exact divRem_good hn ha (hb (by decide)) hx (hy (by decide)) h
  | mul =>
    simp only [Arith.arithCore] at h
    cases x86
    · exact mulArm_good hn ha (hb (by decide)) hx (hy (by decide)) h
    · exact mulX64_good hn ha (hb (by decide)) hx (hy (by decide)) h
  | add =>
    have hb' := hb (by decide)
    have hy' : (Ir.IT.mk s n).fits y = true := hy (by decide)
    simp only [Arith.arithCore] at h
    cases x86
    rotate_left
    · exact addSubX64_good (sub := false) hn ha hb' hx hy' h
    simp only [Bool.false_eq_true, ite_false] at h
    split at h
    · rename_i c hc
      obtain rfl := litOf_some hc
      split at h
      · rename_i hi
        obtain ⟨_, h1, h2⟩ := neg_imm hn hb' hy' hi
        have := addSubArm_good (sub := true) hn ha h1 hx h2 h
        rw [show opOf true x (-y) = x + y by unfold opOf; simp only [ite_true]; omega] at this
        exact this
      · exact addSubArm_good (sub := false) hn ha hb' hx (widen hn hy') h
    · exact addSubArm_good (sub := false) hn ha hb' hx (widen hn hy') h
  | sub =>
    have hb' := hb (by decide)
    have hy' : (Ir.IT.mk s n).fits y = true := hy (by decide)
    simp only [Arith.arithCore] at h
    cases x86
    rotate_left
    · exact addSubX64_good (sub := true) hn ha hb' hx hy' h
    simp only [Bool.false_eq_true, ite_false] at h
    split at h
    · rename_i c hc
      obtain rfl := litOf_some hc
      split at h
      · rename_i hi
        obtain ⟨_, h1, h2⟩ := neg_imm hn hb' hy' hi
        have := addSubArm_good (sub := false) hn ha h1 hx h2 h
        rw [show opOf false x (-y) = x - y by unfold opOf; simp only [Bool.false_eq_true, ite_false]; omega] at this
        exact this
      · exact addSubArm_good (sub := true) hn ha hb' hx (widen hn hy') h
    · exact addSubArm_good (sub := true) hn ha hb' hx (widen hn hy') h

theorem arith_good {ρ : SymEnv} {x86 s : Bool} {op : Ir.Arith} {n : Nat} {a b : SymExpr} {x y : Int} {o : Out} (hn : Bits n)
    (ha : evalSymExpr ρ a = BitVec.ofInt 64 x) (hx : (Ir.IT.mk s n).fits x = true)
    (hb : op ≠ .neg → evalSymExpr ρ b = BitVec.ofInt 64 y)
    (hy : op ≠ .neg → if Arith.isShift op then -9223372036854775808 ≤ y ∧ y < 18446744073709551616 else (Ir.IT.mk s n).fits y = true)
    (h : Arith.arith x86 op s n a b = some o) : Good ρ ⟨s, n⟩ (op.run ⟨s, n⟩ x y) o := by
  unfold Arith.arith at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    have hcomm : op = .add ∨ op = .mul := by
      cases op <;> simp [Arith.commute] at hc <;> simp
    have hrun : op.run ⟨s, n⟩ x y = op.run ⟨s, n⟩ y x := by
      rcases hcomm with rfl | rfl
      · simp only [Ir.Arith.run, Int.add_comm]
      · simp only [Ir.Arith.run, Int.mul_comm]
    have hne : op ≠ .neg := by rcases hcomm with rfl | rfl <;> decide
    have hsh : Arith.isShift op = false := by rcases hcomm with rfl | rfl <;> rfl
    have hy' := hy hne
    simp only [hsh, Bool.false_eq_true, ite_false] at hy'
    rw [hrun]
    refine arithCore_good hn (hb hne) hy' (fun _ => ha) (fun _ => ?_) h
    simp only [hsh, Bool.false_eq_true, ite_false]
    exact hx
  · exact arithCore_good hn ha hx hb hy h

end ArithShift

namespace ArithMem

open A64Leaf (exprMemLe exprMemLe_const)

variable {m : Nat} {a b : SymExpr} {o : Out}

theorem divRem_le {x86 rem s : Bool} {n : Nat} (ha : exprMemLe m a) (hb : exprMemLe m b)
    (h : Arith.divRem x86 rem s n a b = some o) : OutLe m o := by
  unfold Arith.divRem at h
  split at h
  · split at h
    · rename_i o' ho
      cases h
      split at ho
      · exact divPow_le ha ho
      · exact divConst_le ha ho
    · split at h
      · cases h
      · exact ArithMagic.divMagic_le ha h
  · exact divVar_le ha hb h

theorem arithCore_le {x86 s : Bool} {op : Ir.Arith} {n : Nat} (ha : exprMemLe m a) (hb : exprMemLe m b)
    (h : Arith.arithCore x86 op s n a b = some o) : OutLe m o := by
  cases op <;> simp only [Arith.arithCore] at h
  case neg => exact negStep_le ha h
  case shl => exact shiftStep_le ha hb h
  case shr => exact shiftStep_le ha hb h
  case rem => exact divRem_le ha hb h
  case div =>
    split at h
    · cases h
    · exact divRem_le ha hb h
  case mul =>
    split at h
    · exact mulX64_le ha hb h
    · exact mulArm_le ha hb h
  case add =>
    split at h
    · exact addSubX64_le ha hb h
    · split at h
      · split at h
        · exact addSubArm_le ha (exprMemLe_const _) h
        · exact addSubArm_le ha hb h
      · exact addSubArm_le ha hb h
  case sub =>
    split at h
    · exact addSubX64_le ha hb h
    · split at h
      · split at h
        · exact addSubArm_le ha (exprMemLe_const _) h
        · exact addSubArm_le ha hb h
      · exact addSubArm_le ha hb h

theorem arith_le {x86 s : Bool} {op : Ir.Arith} {n : Nat} (ha : exprMemLe m a) (hb : exprMemLe m b)
    (h : Arith.arith x86 op s n a b = some o) : OutLe m o := by
  unfold Arith.arith at h
  split at h
  · exact arithCore_le hb ha h
  · exact arithCore_le ha hb h

end ArithMem

end Leaf
