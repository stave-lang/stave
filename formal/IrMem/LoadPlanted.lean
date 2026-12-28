import IrMem.Load
set_option autoImplicit false

namespace Ir.Opt.Load

theorem takes_right : Takes check (Cases.capacityIn, Cases.capacityDead) := by
  intro f
  match f with
  | 0 => decide +kernel
  | f + 1 => rfl

theorem refuses_wrong : ∀ p ∈ Cases.wrongLoad, Refuses check p := by
  intro p hp
  simp only [Cases.wrongLoad, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨0, by decide +kernel⟩
  · exact ⟨0, by decide +kernel⟩

theorem load_goal : LoadGoal check :=
  ⟨stage, rfl, sober, fair, fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; exact takes_right, refuses_wrong⟩

end Ir.Opt.Load
