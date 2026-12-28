import WasmLeaf.CallSites
import WasmLeaf.DataBoot
import WasmLeaf.Leaf

set_option autoImplicit false

namespace WasmLeaf

open Ir (World FnId)

inductive Way
  | path | leaf | none

def joined (way : FnId → Way) (P : Prog) (M : Ir.Module) (fuel : Nat) : Answer := fun f =>
  match way f with
  | .path => if Path.accept P M fuel f then .ok (Path.callsV P M f) else .error "the check says no"
  | .leaf => if leafCheck P M f P.lo false then .ok [] else .error "the check says no"
  | .none => .error "no sites found"

theorem goal_calls {n : Nat} {P : Prog} {W : World} {M : Ir.Module} {f : FnId} {cs ds : FnId → List FnId} (h : cs f = ds f)
    (g : GoalAt n P W M cs f) : GoalAt n P W M ds f := fun args m0 a0 E =>
  have ⟨R, s⟩ := g args m0 a0 E
  ⟨R, s.start, fun a b r => match s.turn a b r with
    | .wrong w b h1 h2 => .wrong w b h1 h2
    | .go s' b h1 h2 h3 => .go s' b h1 h2 h3
    | .ret v m b h1 h2 h3 => .ret v m b h1 h2 h3
    | .trap q st m b h1 h2 h3 h4 => .trap q st m b h1 h2 h3 h4
    | .tight b h1 h2 h3 => .tight b h1 h2 h3
    | .halt o as m b h1 h2 h3 => .halt o as m b h1 h2 h3
    | .full t g as d fr b h1 h2 hf h3 h4 h5 => .full t g as d fr b h1 h2 hf h3 h4 h5
    | .call t g as d fr b h1 h2 hf hg h3 c => .call t g as d fr b h1 h2 hf (h ▸ hg) h3 c⟩

theorem goal_two {P : Prog} {W : World} {M : Ir.Module} {f : FnId} {cs : FnId → List FnId} (g : Goal P W M cs f) : GoalAt 2 P W M cs f :=
  fun args m0 a0 E =>
    have ⟨R, s⟩ := (goal_one ..).mpr g args m0 a0 E
    ⟨R, s.start, fun a b r => turn_resized (by decide) (s.turn a b r)⟩

theorem joined_goal {way : FnId → Way} {P : Prog} {W : World} {M : Ir.Module} (ok : P.Ok) (hW : Placed P W) {fuel : Nat} {f : FnId} {gs : List FnId}
    (h : joined way P M fuel f = .ok gs) : GoalAt 2 P W M (fun _ => gs) f := by
  unfold joined at h
  split at h
  · split at h
    · rename_i h1
      cases h
      exact goal_calls rfl (Path.accept_ok hW ok.low h1 (Nat.le_refl 2))
    · cases h
  · split at h
    · rename_i h2
      cases h
      exact goal_two (leafCheck_goal (z := false) ok hW (fun e => (Bool.noConfusion e)) h2)
    · cases h
  · cases h

theorem whole_program {way : FnId → Way} {P : Prog} {W : World} {M : Ir.Module} (ok : P.Ok) (hW : Placed P W) {fuel size u left : Nat} {H : Type} {host : Host H} {g : FnId}
    {e : Tail} (h : programOk P M ((joined way P M fuel).table size).closed g u e = true) (hl : left ≤ P.limit + 1) (h0 : H) :
    ∃ s a, P.mod.instance left = some s ∧ s.enter P.mod u [] = some a ∧
      Loaded P W M.tab (Ir.image (pieces P M.tab)) ∧
      (Fault P a ∨ ∃ ch s0, Ir.start M ch g [] (Ir.image (pieces P M.tab)) = some s0 ∧ Finish P M W host g e s0 (a, h0)) :=
  program_ok (fun _ _ h => joined_goal ok hW h) h hW hl h0

end WasmLeaf
