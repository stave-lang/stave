import IrCode.Eval
import IrCode.Wcheck
set_option autoImplicit false

namespace Ir.Code

open Checked (W128)

section
variable {W : World} {m : Mem} {K : Post} {ty : Option Ty}

theorem w_add_raw.spec (a b : W128) : Spec W wcheck wcheck.at.w_add_raw [w128 a, w128 b] m
    fun v n => v = some (w128 (a.addRaw b)) ∧ n = m := by
  ir_open wcheck.w_add_raw 10
  ir_eval
  constructor <;> intro h <;> simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h <;> simp [W128.addRaw, h]

theorem w_add_raw.call {a b c d : UInt64} (h : Fn.gives wcheck.w_add_raw ty = true) :
    Callee W wcheck ty wcheck.at.w_add_raw [.agg [word a, word b], .agg [word c, word d]] m K ↔
      K (some (w128 (W128.addRaw ⟨a, b⟩ ⟨c, d⟩))) m :=
  Callee.iff (w_add_raw.spec ⟨a, b⟩ ⟨c, d⟩) rfl rfl (by ir_fits [wcheck.w_add_raw, fn]) h

theorem w_neg_raw.spec (a : W128) : Spec W wcheck wcheck.at.w_neg_raw [w128 a] m
    fun v n => v = some (w128 a.negRaw) ∧ n = m := by
  ir_open wcheck.w_neg_raw 10
  ir_eval [↓w_add_raw.call]
  rfl

theorem w_neg_raw.call {a b : UInt64} (h : Fn.gives wcheck.w_neg_raw ty = true) :
    Callee W wcheck ty wcheck.at.w_neg_raw [.agg [word a, word b]] m K ↔ K (some (w128 (W128.negRaw ⟨a, b⟩))) m :=
  Callee.iff (w_neg_raw.spec ⟨a, b⟩) rfl rfl (by ir_fits [wcheck.w_neg_raw, fn]) h

theorem w_sub_raw.spec (a b : W128) : Spec W wcheck wcheck.at.w_sub_raw [w128 a, w128 b] m
    fun v n => v = some (w128 (a.subRaw b)) ∧ n = m := by
  ir_open wcheck.w_sub_raw 10
  ir_eval [↓w_neg_raw.call, ↓w_add_raw.call]
  rfl

theorem w_sub_raw.call {a b c d : UInt64} (h : Fn.gives wcheck.w_sub_raw ty = true) :
    Callee W wcheck ty wcheck.at.w_sub_raw [.agg [word a, word b], .agg [word c, word d]] m K ↔
      K (some (w128 (W128.subRaw ⟨a, b⟩ ⟨c, d⟩))) m :=
  Callee.iff (w_sub_raw.spec ⟨a, b⟩ ⟨c, d⟩) rfl rfl (by ir_fits [wcheck.w_sub_raw, fn]) h

theorem w_neg_bit.spec (a : W128) : Spec W wcheck wcheck.at.w_neg_bit [w128 a] m
    fun v n => v = some (.bool a.negBit) ∧ n = m := by
  ir_open wcheck.w_neg_bit 10
  ir_eval
  rfl

theorem w_neg_bit.call {a b : UInt64} (h : Fn.gives wcheck.w_neg_bit ty = true) :
    Callee W wcheck ty wcheck.at.w_neg_bit [.agg [word a, word b]] m K ↔ K (some (.bool (W128.negBit ⟨a, b⟩))) m :=
  Callee.iff (w_neg_bit.spec ⟨a, b⟩) rfl rfl (by ir_fits [wcheck.w_neg_bit, fn]) h

theorem w_lt.spec (a b : W128) : Spec W wcheck wcheck.at.w_lt [w128 a, w128 b] m
    fun v n => v = some (.bool (a.lt b)) ∧ n = m := by
  ir_open wcheck.w_lt 10
  ir_eval
  constructor <;> intro h
  · rw [W128.lt, ite_eq_left (by simpa [bne] using h)]
  · rw [W128.lt, ite_eq_right (by simpa [bne] using h)]

theorem w_lt.call {a b c d : UInt64} (h : Fn.gives wcheck.w_lt ty = true) :
    Callee W wcheck ty wcheck.at.w_lt [.agg [word a, word b], .agg [word c, word d]] m K ↔
      K (some (.bool (W128.lt ⟨a, b⟩ ⟨c, d⟩))) m :=
  Callee.iff (w_lt.spec ⟨a, b⟩ ⟨c, d⟩) rfl rfl (by ir_fits [wcheck.w_lt, fn]) h

end

end Ir.Code
