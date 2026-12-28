import Leaf.CallAggA64
import Leaf.CallSimA64

set_option autoImplicit false

namespace Leaf.CallA

open Ir (World Module FnId)
open A64Leaf (CheckConfig FnHint)
open Leaf.X (Inside)
open Leaf.A

structure Fits (P : Prog A64.Reg) (M : Module) (who : FnId → Option Callee) (g : FnId) : Prop where
  abi : ∀ h, M.head? g = some h → P.abi g = callAbi h
  body : ∀ d, who g = some d → (P.body g).base = d.base ∧ (P.body g).size = d.size ∧ (d.push = true → Pushes P g)

structure CallChecked (cfg : CheckConfig) (P : Prog A64.Reg) (M : Module) (hint : FnHint) (who : FnId → Option Callee)
    (within : FnId → Prop) (f : FnId) : Prop where
  code : Inside (P.body f) P.code
  base : (P.body f).base.toNat % 4 = 0
  ok : ∃ info, checkCallsA64 cfg M (P.body f) hint P.tenv who f = .ok info ∧ P.size f = info.size ∧ P.own f = info.own ∧
    (f ∈ info.calls → P.loops f = true) ∧ ∀ g ∈ info.calls, within g

def callsOf (cfg : CheckConfig) (P : Prog A64.Reg) (M : Module) (hint : FnId → FnHint) (who : FnId → Option Callee) (f : FnId) :
    List FnId :=
  match checkCallsA64 cfg M (P.body f) (hint f) P.tenv who f with
  | .ok info => info.calls
  | .error _ => []

theorem set_meets {cfg : CheckConfig} {W : World} {P : Prog A64.Reg} {M : Module} {hint : FnId → FnHint}
    {who : FnId → Option Callee} {fs given : List FnId} (hP : P.Ok) (hg : 8256 ≤ P.guard)
    (fits : ∀ g, g ∈ fs ∨ g ∈ given → Fits P M who g) (known : ∀ f ∈ given, Meets (contract P M) W M f)
    (each : ∀ f ∈ fs, CallChecked cfg P M (hint f) who (fun g => g ∈ fs ∨ g ∈ given) f) :
    ∀ f ∈ fs, Meets (contract P M) W M f := by
  refine close_given (calls := callsOf cfg P M hint who) known (fun f hf => ?_) fun f hf g h => ?_
  · obtain ⟨info, h1, h2, h3, h4, h5⟩ := (each f hf).ok
    refine calls_goal hP h1 (each f hf).code (each f hf).base hg (fits f (.inl hf)).abi (fun g hg => ⟨(fits g (h5 g hg)).abi, (fits g (h5 g hg)).body⟩)
      h4 h2 h3 fun g hg => ?_
    unfold callsOf
    rw [h1]
    exact hg
  · obtain ⟨info, h1, _, _, _, h5⟩ := (each f hf).ok
    unfold callsOf at h
    rw [h1] at h
    exact h5 g h

end Leaf.CallA
