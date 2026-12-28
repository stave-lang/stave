import IrMem.Under
import IrMem.Real
set_option autoImplicit false

namespace Ir.Opt.Cases

theorem calledIn_fine (W : World) : Fine W calledIn := Wf.fine (Wf.good_ok (by decide +kernel)) W
theorem calledOut_fine (W : World) : Fine W calledOut := Wf.fine (Wf.good_ok (by decide +kernel)) W

def behind : Meet := { a := 0, b := 0, names := [(1, .val 1)], atA := 1, atB := 1 }

def calledMeets (q : FnId) : List Meet := if q = 0 then [first ⟨[(0, 2)], #[], .unreachable⟩, behind] else []

theorem called_paired (q : FnId) : Paired calledIn calledOut calledMeets q := by
  match q with
  | 0 => exact .inr (.inr ⟨rfl, ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩⟩)
  | 1 => exact .inl ⟨rfl, rfl⟩
  | q + 2 => exact .inl ⟨rfl, rfl⟩

theorem behind_mem {q : FnId} (h : q = 0) : behind ∈ calledMeets q := by subst h; decide +kernel

theorem called_walk (W : World) : Walks W calledIn calledOut calledMeets 4 := by
  refine ⟨fun q x hx f g n m hq hr => ?_⟩
  have sane : ((pass W calledIn calledOut calledMeets).duo).Sane := ⟨calledIn_fine W, calledOut_fine W, rfl⟩
  unfold calledMeets at hx
  split at hx
  · subst hq
    obtain ⟨fn, blk, pos, env, slots, d⟩ := f
    obtain ⟨gn, clk, qos, fnv, tlots, d'⟩ := g
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, -, -⟩ := hr
    rename_i e
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · dsimp only [first] at *
      subst h1 h2 h3 h4 h5 h6
      subst e
      have hp : env.val 0 = fnv.val 0 := h7 (0, .val 0) (by simp)
      refine Duo.Goal.at_least (over (q := 1) (as := [env.val 0]) (st := false) (x := behind) (a := invoke 1 0) (b := invoke 1 0) sane called_paired
        rfl rfl nofun nofun (fun _ => rfl) (fun _ => by rw [hp]; rfl) rfl (behind_mem rfl) (fun r n' => ?_) fun v n' => ?_) (by omega)
      · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun p hp => ?_, fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩
        obtain rfl := List.mem_singleton.mp hp
        exact (set_same _ 1 _).trans (set_same _ 1 _).symm
      · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun p hp => ?_, fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩
        obtain rfl := List.mem_singleton.mp hp
        exact (set_same _ 1 _).trans (set_same _ 1 _).symm
    · dsimp only [behind] at *
      subst h1 h2 h3 h4 h5 h6
      subst e
      have hp : env.val 1 = fnv.val 1 := h7 (1, .val 1) (by simp)
      refine Duo.Goal.skipIn (k := 3) (a := ins 2 (.total .ne) 1 [.val 1, .val 1] [2, 2]) (v := some (.bool (!(env.val 1).same (env.val 1))))
        (fill := fun _ => 0) rfl nofun rfl ?_
      refine (Duo.Goal.ret (k := 0) sane (a := some (.val 1)) (b := some (.val 1)) rfl rfl ?_).at_least (by omega)
      exact congrArg some (((val_set _ 2 1 _).trans rfl).trans hp)
  · cases hx

theorem called_refines (W : World) : Refines W calledIn calledOut :=
  refines (calledIn_fine W) (calledOut_fine W) rfl called_paired (called_walk W)

end Ir.Opt.Cases
