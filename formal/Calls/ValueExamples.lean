import Calls.Names
import Calls.Found

open Checked Model

namespace Calls.Examples

def closureTop : List Block := [⟨[0], [⟨.other CALL_IND, [.func 0, .val 0], none, none⟩], .ret none⟩]

def closureModule : Module := {
  fns := [
    { params := [3, 0], ret := none, valTy := [3, 0, 0], consts := [], body := some leafBody, known := .none },
    { params := [3], ret := none, valTy := [3], consts := [], body := some closureTop, known := .none }],
  types := Checked.Examples.tys,
  cell := some 9 }

theorem known_is_not_a_value_call {n : Nat} {M : Module} {c d : Conf} (h : advance n M c = some d) :
    ∀ f below P g ys, c = .run f below → progAt M f.fn = some P → ¬ ValueCallAt P f g ys := by
  intro f below P g ys e hP ⟨B, I, zs, hB, hI, hop, hx, _⟩
  subst e
  unfold advance at h
  simp only [hP, hB, hI, hx, instSem_other hop] at h
  cases h

theorem advance_go {n : Nat} {M : Module} {F : Foreign} {c d : Conf} (h : advance n M c = some d) (ha : AllNamed n c) :
    GStep n M F c none d ∧ AllNamed n d :=
  have ⟨hm, hd⟩ := advance_sound h ha
  ⟨⟨.plain (known_is_not_a_value_call h) hm, hd.conf⟩, hd⟩

theorem advances_go {n : Nat} {M : Module} {F : Foreign} {c₀ : Conf} : ∀ {k : Nat} {c d : Conf},
    Runs (GStep n M F) c₀ [] c → AllNamed n c → advances n M k c = some d → Runs (GStep n M F) c₀ [] d
  | 0, c, d, hr, _, h => by cases h; exact hr
  | k + 1, c, d, hr, hn, h => by
    unfold advances at h
    cases ha : advance n M c with
    | none => rw [ha] at h; cases h
    | some a =>
      rw [ha] at h
      have ⟨hm, hd⟩ := advance_go (F := F) ha hn
      exact advances_go (.step hr hm) hd h

theorem a_closure_body_runs_and_its_test_stops_it : ∃ f₀, Enter closureModule 1 [.slice 3] f₀ ∧
    NamedConf 2 (.run f₀ []) ∧ (∃ f fs, f.fn = 0 ∧ Runs (GStep 2 closureModule silent) (.run f₀ []) [] (.run f fs)) ∧
    Runs (GStep 2 closureModule silent) (.run f₀ []) [] (.trap .bounds) ∧
    Runs (GStep 2 (dropChecks closureModule 2) silent) (.run f₀ []) [] (.trap .bounds) := by
  have ⟨h₀, hn⟩ := start_sound (n := 2) (M := closureModule) (g := 1) (args := [.slice 3])
    (f := ⟨1, 0, 0, bindAll [0] [.slice 3] (fun _ => none)⟩) rfl
  have ⟨h₁, hn₁⟩ := start_sound (n := 2) (M := closureModule) (g := 0) (args := [.slice 3, .int 10])
    (f := ⟨0, 0, 0, shortEnv⟩) rfl
  have hcall : ValueCallAt ⟨closureModule, closureModule.fns[1], closureTop⟩
      ⟨1, 0, 0, bindAll [0] [.slice 3] (fun _ => none)⟩ 0 [.slice 3, .int 10] :=
    ⟨_, _, [.slice 3], rfl, rfl, rfl, rfl, .inr ⟨.int 10, rfl⟩⟩
  have hs : Runs (GStep 2 closureModule silent) (.run ⟨1, 0, 0, bindAll [0] [.slice 3] (fun _ => none)⟩ []) []
      (.run ⟨0, 0, 0, shortEnv⟩ [⟨1, 0, 0, bindAll [0] [.slice 3] (fun _ => none)⟩]) :=
    .step (tr := []) (e := none) .init ⟨.enter rfl hcall h₁, hn₁⟩
  have htrap := advances_go (k := 2) (d := .trap .bounds) hs ⟨hn₁, fun f hf => by
    rw [List.mem_singleton] at hf; subst hf; exact hn⟩ (isBoundsTrap_spec (by decide))
  exact ⟨_, h₀, hn, ⟨_, _, rfl, hs⟩, htrap,
    ((dropChecks_lockstep closureModule 2 silent h₀ hn).results []).2 .bounds |>.mp htrap⟩

end Calls.Examples
