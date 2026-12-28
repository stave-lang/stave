import IrGate.Goal
set_option autoImplicit false

namespace Ir.Gate

open Ir.Opt (Hop Linked Within RefinesIn Rooms Deep Sober housed most Granted FollowsIn)

theorem Doored.shut {s : Hop} (h : Doored s) {A B : Module} {f : FnId} (k : Elide.begins A f = true) : s.inner A B f = false := by
  cases s with
  | plain s => exact Opt.Sober.door h A B f k
  | room s => exact Opt.Sober.door h A B f k

def Shut (s : Hop) : Prop := ∀ (A B : Module) (f : FnId), Elide.begins A f = true → s.inner A B f = false

theorem not_within {f : FnId} : ∀ {ss : List Hop} {A : Module} {Ms : List Module}, (∀ s ∈ ss, Shut s) → Linked ss (A :: Ms) →
    Elide.begins A f = true → ¬ Within ss (A :: Ms) f
  | [], _, _, _, _, _ => fun h => h
  | _ :: _, _, [], _, _, _ => fun h => h
  | s :: ss, A, B :: Ms, hd, ⟨h1, h2⟩, k => fun h => h.elim
      (fun e => by rw [hd s (by simp) A B f k] at e; cases e)
      (not_within (fun t ht => hd t (by simp [ht])) h2 (begins_step h1 k))

theorem loaded_goal : LoadedGoal := by
  intro ss ts r hd h hr
  obtain ⟨I, Ms, h1, h2⟩ := checked h
  have link := linked_of h2.chain
  rw [Report.texts_none hr] at link
  obtain ⟨I', Ms', h1', h3⟩ := roomy_whole h hr
  cases h1.symm.trans h1'
  refine ⟨I, Ms, h1, fun W g d first given as m c t As rooms init ha ht => ?_⟩
  have ok : m.Ok := (Opt.Mem.without_nil m ▸ init [] (fun _ h => by cases h)).ok
  exact (h3 (LoadedAt g W I) W given d).run g as m c t As
    (fun Bs hB => ⟨⟨rfl, init Bs hB⟩, not_within (fun s hs _ _ _ => (hd s hs).shut) link first⟩) ha ok rooms ht

end Ir.Gate
