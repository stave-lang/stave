import IrCode.Checks
set_option autoImplicit false

namespace Ir.Code

def reason (F : Fixed) (i : Nat) : Val := .fat (F.strAddr i) (BitVec.ofNat 64 (wcheck.tab.strs.getD i []).length)

section
variable {W : World} {m : Mem}

theorem opnd_str {F : Fixed} {B : Tables} {e : Names} {i : Nat} :
    e.opnd F B (.str i) = .fat (F.strAddr i) (BitVec.ofNat 64 (B.strs.getD i []).length) := rfl

theorem reason_leaf {F : Fixed} {why i : Nat} (h : min why 14 = i) :
    some (opnd F wcheck.tab ∅ (.str i)) = some (reason F (min why 14)) := by rw [h]; rfl

theorem reject_text.spec (why : Nat) : Spec W wcheck wcheck.at.reject_text [num why] m
    fun v n => v = some (reason W.toFixed (min why 14)) ∧ n = m := by
  ir_open wcheck.reject_text 40
  ir_mem [num, opnd_str]
  repeat' (with_reducible apply both <;> intro _)
  all_goals
    refine reason_leaf ?_
    simp only [beq_iff_eq, beq_eq_false_iff_ne] at *
    omega

theorem reasons_differ : (wcheck.tab.strs.toList.take 15).length = 15 ∧ (wcheck.tab.strs.toList.take 15).Nodup ∧
    [] ∉ wcheck.tab.strs.toList.take 15 := by decide +kernel
end

end Ir.Code
