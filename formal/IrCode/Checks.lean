import IrCode.Trace
set_option autoImplicit false

namespace Ir.Code

open Checked (W128 Node ValOff Goal)

section
variable {W : World} {m : Mem} {K : Post} {ty : Option Ty}

theorem w_add_sub.spec (a b : W128) (sub : Bool) (why : Nat) (h : InThread m) :
    Spec W wcheck wcheck.at.w_add_sub [w128 a, w128 b, .bool sub, num why] m
    fun v n => v = some (result w128 (a.addSub b sub why)) ∧ Kept (a.addSub b sub why) m n := by
  have bad : ((a.negBit != b.negBit) == sub && (if sub then a.subRaw b else a.addRaw b).negBit != a.negBit) = true →
      a.addSub b sub why = .error why := fun e => by unfold W128.addSub; exact ite_eq_left e
  have good : ((a.negBit != b.negBit) == sub && (if sub then a.subRaw b else a.addRaw b).negBit != a.negBit) = false →
      a.addSub b sub why = .ok (if sub then a.subRaw b else a.addRaw b) :=
    fun e => by unfold W128.addSub; exact ite_eq_right (by rw [e]; exact Bool.false_ne_true)
  ir_open wcheck.w_add_sub 10
  ir_mem [num, ↓w_add_raw.call, ↓w_sub_raw.call, ↓w_neg_bit.call]
  cases sub with
  | true =>
    simp only [Bool.true_eq_false, false_implies, true_implies, and_true, ite_true] at bad good ⊢
    refine ⟨fun h2 => ⟨fun h3 => ?_, fun h3 => ?_⟩, fun h2 => ?_⟩
    · rw [bad (by unfold bne; rw [h2, h3]; rfl)]
      exact restart.call h (fun n t => ⟨rfl, t⟩) (by decide) rfl
    · rw [good (by unfold bne; rw [h2, h3]; rfl)]
      exact ⟨rfl, rfl⟩
    · rw [good (by unfold bne; rw [h2]; rfl)]
      exact ⟨rfl, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, false_implies, true_implies, true_and, ite_false] at bad good ⊢
    refine ⟨fun h2 => ⟨fun h3 => ?_, fun h3 => ?_⟩, fun h2 => ?_⟩
    · rw [bad (by unfold bne; rw [h2, h3]; rfl)]
      exact restart.call h (fun n t => ⟨rfl, t⟩) (by decide) rfl
    · rw [good (by unfold bne; rw [h2, h3]; rfl)]
      exact ⟨rfl, rfl⟩
    · rw [good (by unfold bne; rw [h2]; rfl)]
      exact ⟨rfl, rfl⟩

theorem both {a b p q : Prop} (h : a → p) (g : b → q) : (a → p) ∧ (b → q) := ⟨h, g⟩

theorem trace_leaf {r : Except Nat W128} {why : Nat} {z : Int} (h : InThread m) (e : r = .error why) (hz : 0 ≤ z ∧ z < 2 ^ 32)
    (hr : Fn.gives wcheck.runtime.errtrace.restart ty = true) :
    Callee W wcheck ty wcheck.at.runtime.errtrace.restart [.int z] m fun _ n =>
      some (Val.enm 1 [.int why]) = some (result w128 r) ∧ Kept r m n :=
  restart.call h (fun n t => by rw [e]; exact ⟨rfl, t⟩) hz hr

theorem value_leaf {r : Except Nat W128} {a : W128} (e : r = .ok a) :
    some (Val.enm 0 [.agg [word a.hi, word a.lo]]) = some (result w128 r) ∧ Kept r m m := by rw [e]; exact ⟨rfl, rfl⟩

theorem words_leaf {r : Except Nat W128} {x y : UInt64} (e : r = .ok ⟨x, y⟩) :
    some (Val.enm 0 [.agg [word x, word y]]) = some (result w128 r) ∧ Kept r m m := value_leaf (a := ⟨x, y⟩) e

theorem w_mul_u32.spec (a : W128) (mul why : Nat) (h : InThread m) :
    Spec W wcheck wcheck.at.w_mul_u32 [w128 a, num mul, num why] m
    fun v n => v = some (result w128 (a.mulU32 mul why)) ∧ Kept (a.mulU32 mul why) m n := by
  ir_open wcheck.w_mul_u32 30
  by_cases h0 : mul = 0
  · have h1 : ((mul : Int) == 0) = true := by simp [h0]
    ir_mem [num, h1]
    exact value_leaf (a := W128.zero) (by simp [W128.mulU32, h0])
  · have h1 : ((mul : Int) == 0) = false := by simp [h0]
    cases hn : a.negBit <;> ir_mem [num, ↓w_neg_raw.call, ↓w_neg_bit.call, h1, hn]
    all_goals
      repeat' (with_reducible apply both <;> intro _)
    all_goals
      first
      | exact trace_leaf h (by simp [W128.mulU32, W128.mulMag, bne, W128.TOP, *]) (by decide) rfl
      | exact value_leaf (a := W128.zero) (by simp [W128.mulU32, *])
      | exact value_leaf (by simp [W128.mulU32, W128.mulMag, bne, W128.TOP, *])
      | exact words_leaf (by simp [W128.mulU32, W128.mulMag, bne, W128.TOP, *])

theorem w_add_sub.call {a b : W128} {sub : Bool} {why : Nat} (h : InThread m) (hw : why < 2 ^ 8)
    (hr : Fn.gives wcheck.w_add_sub ty = true)
    (hk : ∀ n, Kept (a.addSub b sub why) m n → K (some (result w128 (a.addSub b sub why))) n) :
    Callee W wcheck ty wcheck.at.w_add_sub [.agg [word a.hi, word a.lo], .agg [word b.hi, word b.lo], .bool sub, .int why] m K :=
  Callee.of (w_add_sub.spec a b sub why h) rfl rfl (by ir_fits [wcheck.w_add_sub, fn, hw]) hr fun _ _ ⟨e, k⟩ => e ▸ hk _ k

theorem le_goal.spec (a b : ValOff) (s : W128) (h : InThread m) :
    Spec W wcheck wcheck.at.le_goal [valOff a, valOff b, w128 s] m
    fun v n => v = some (result goal (Checked.leGoal a b s)) ∧ Kept (Checked.leGoal a b s) m n := by
  ir_open wcheck.le_goal 20
  ir_mem [num, node, valOff]
  refine w_add_sub.call h (why := 2) (by decide) rfl ?_
  cases e : b.k.addSub a.k true 2 with
  | error r =>
    intro n k
    have g : Checked.leGoal a b s = .error r := by unfold Checked.leGoal; rw [show Checked.RJ_OPERAND = 2 from rfl, e]; rfl
    ir_mem [num, result]
    rw [g]
    exact push.call (h.keep k) (fun o t => ⟨rfl, k.trans t⟩) (by decide) rfl
  | ok d =>
    intro n k
    cases k
    ir_mem [num, result]
    refine w_add_sub.call h (why := 2) (by decide) rfl ?_
    cases f : d.addSub s true 2 with
    | error r =>
      intro n k
      have g : Checked.leGoal a b s = .error r := by
        unfold Checked.leGoal; rw [show Checked.RJ_OPERAND = 2 from rfl, e]; show (d.addSub s true 2 >>= _) = _; rw [f]; rfl
      ir_mem [num, result]
      rw [g]
      exact push.call (h.keep k) (fun o t => ⟨rfl, k.trans t⟩) (by decide) rfl
    | ok w =>
      intro n k
      cases k
      have g : Checked.leGoal a b s = .ok ⟨a.n, b.n, w⟩ := by
        unfold Checked.leGoal; rw [show Checked.RJ_OPERAND = 2 from rfl, e]; show (d.addSub s true 2 >>= _) = _; rw [f]; rfl
      ir_mem [num, result]
      rw [g]
      exact ⟨rfl, rfl⟩
end

end Ir.Code
