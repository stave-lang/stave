import Calls.Accepted
import Calls.Deep

open Checked Model

namespace Calls

def closedB (M : Module) : Bool :=
  M.fns.all (fun fn => match fn.body with
    | some bs => bs.all (fun B => B.insts.all (fun I => match I.args with
      | .func h :: _ => decide (h < M.fns.length)
      | _ => true))
    | none => true)

def wellFormedB (M : Module) : Bool :=
  M.fns.all (fun fn => match fn.body with
    | some bs => wf0 bs && (List.range bs.length).all (fun b => match (blockAt bs b).term with
      | .cbr c _ _ _ _ => condTyped ⟨M, fn, bs⟩ c
      | _ => true)
    | none => true)

theorem closed_of {M : Module} (h : closedB M = true) : Closed M := by
  intro g P b B I k rest hP hB hI ha
  obtain ⟨fn, bs, hf, hb, rfl⟩ := progAt_some hP
  have h1 := List.all_eq_true.mp h fn (List.mem_of_getElem? hf)
  rw [hb] at h1
  have h2 := List.all_eq_true.mp h1 B (List.mem_of_getElem? hB)
  have h3 := List.all_eq_true.mp h2 I hI
  rw [ha] at h3
  simpa using h3

theorem wellFormed_of {M : Module} (h : wellFormedB M = true) :
    ∀ g P, progAt M g = some P → WF P.bs ∧ CondsTyped P := by
  intro g P hP
  obtain ⟨fn, bs, hf, hb, rfl⟩ := progAt_some hP
  have h1 := List.all_eq_true.mp h fn (List.mem_of_getElem? hf)
  rw [hb] at h1
  simp only [Bool.and_eq_true] at h1
  exact ⟨wf_of_wf0 h1.1, condsTyped_of h1.2⟩

theorem deep_closed : Closed deepModule := closed_of (by decide)

theorem deep_wellFormed : ∀ g P, progAt deepModule g = some P → WF P.bs ∧ CondsTyped P := wellFormed_of (by decide)

theorem deep_same_results {F : Foreign} {ys : List Val} {f₀ : Frame} (h₀ : Enter deepModule 2 ys f₀)
    (hn : NamedConf 3 (.run f₀ [])) (tr : List Event) :
    (∀ v, MReach 3 deepModule F (.run f₀ []) tr (.ret v []) ↔
      MReach 3 (apply deepModule deepPlan) F (.run f₀ []) tr (.ret v [])) ∧
    (∀ k, MReach 3 deepModule F (.run f₀ []) tr (.trap k) ↔
      MReach 3 (apply deepModule deepPlan) F (.run f₀ []) tr (.trap k)) :=
  accepted_same_results deep_certs_accepted deep_closed deep_wellFormed h₀ hn tr

end Calls
