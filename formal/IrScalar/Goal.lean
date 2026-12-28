import IrMem.Goals
import IrScalar.Kit
set_option autoImplicit false

namespace Ir.Scalar

open Arms (exact)

theorem sober : Opt.Sober given fun _ _ _ => false where
  equal A B f h1 h2 := by simp [given, unfit, h1, h2]
  only _ _ _ h := by cases h
  door _ _ _ _ := rfl

theorem takes_of {chk : Check} {A B : Module} (s : A.fns.size = B.fns.size) (h : Pair.every chk A B = true) : Opt.Takes chk (A, B) := by
  intro f
  by_cases hf : f < B.fns.size
  · exact List.all_eq_true.mp h f (List.mem_range.mpr hf)
  · have a := Pair.past (M := A) (f := f) (s ▸ Nat.le_of_not_lt hf)
    have b := Pair.past (M := B) (f := f) (Nat.le_of_not_lt hf)
    unfold Pair.look
    simp only [a.1, a.2, b.1, b.2, and_self, ite_true]
    split <;> rfl

theorem scalar_goal : Opt.ScalarGoal check := by
  refine ⟨stage, rfl, sober, fun A B f a h => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · change a ∈ given A B f at h
    unfold given at h
    split at h
    · simpa using h
    · cases h
  · rcases List.mem_singleton.mp hp with rfl
    exact takes_of rfl (by decide +kernel)
  · rcases List.mem_singleton.mp hp with rfl
    exact ⟨0, by decide +kernel⟩

end Ir.Scalar
