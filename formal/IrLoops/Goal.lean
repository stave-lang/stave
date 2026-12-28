import IrLoops.Seek
import IrMem.Goals
set_option autoImplicit false

namespace Ir.Loops

open Opt

theorem sober : Sober stage.given stage.inner where
  equal _ _ _ _ _ := rfl
  only _ _ _ h := by cases h
  door _ _ _ _ := rfl

theorem takes_of {chk : Check} {A B : Module} (s : A.fns.size = B.fns.size) (h : Pair.every chk A B = true) : Takes chk (A, B) := by
  intro f
  by_cases hf : f < B.fns.size
  · exact List.all_eq_true.mp h f (List.mem_range.mpr hf)
  · have a := Pair.past (M := A) (f := f) (s ▸ Nat.le_of_not_lt hf)
    have b := Pair.past (M := B) (f := f) (Nat.le_of_not_lt hf)
    unfold Pair.look
    simp only [a.1, a.2, b.1, b.2, and_self, ite_true]
    split <;> rfl

theorem cap_taken : Pair.every check Cases.capIn Cases.capOut = true := by decide +kernel
theorem close_taken : Pair.every check Cases.closeIn Cases.closeOut = true := by decide +kernel
theorem loose_refused : (Pair.look check Cases.capIn Cases.capLoose 0).good = false := by decide +kernel

theorem loops_goal : LoopsGoal check := by
  refine ⟨stage, rfl, sober, fun A B f a h => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · cases h
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact takes_of rfl cap_taken
    · obtain rfl := List.mem_singleton.mp hp
      exact takes_of rfl close_taken
  · obtain rfl := List.mem_singleton.mp hp
    exact ⟨0, loose_refused⟩

end Ir.Loops
