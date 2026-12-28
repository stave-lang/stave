import IrLate.Stage
import IrMem.Cases
set_option autoImplicit false

namespace Ir.Late

open Opt

theorem takes_one {chk : Check} {A B : Module} (ha : A.fns.size = 1) (hb : B.fns.size = 1) (h : (Pair.look chk A B 0).good = true) : Takes chk (A, B) := by
  intro f
  cases f with
  | zero => exact h
  | succ f =>
    have a := outside (M := A) (f := f + 1) (by rw [ha]; exact Nat.not_lt.mpr (Nat.le_add_left 1 f))
    have b := outside (M := B) (f := f + 1) (by rw [hb]; exact Nat.not_lt.mpr (Nat.le_add_left 1 f))
    unfold Pair.look
    rw [ite_eq_left ⟨a.1.trans b.1.symm, a.2.trans b.2.symm⟩]
    split <;> rfl

theorem closed : LateGoal check := by
  refine ⟨stage, rfl, sober, fun A B f a h => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · simp only [stage, given] at h
    split at h
    · cases h
    · split at h
      · simpa using h
      · split at h
        · cases h
        · exact .inl (by simpa using h)
  · obtain rfl := List.mem_singleton.mp hp
    exact takes_one rfl rfl (by decide +kernel)
  · obtain rfl := List.mem_singleton.mp hp
    exact ⟨0, by decide +kernel⟩

end Ir.Late
