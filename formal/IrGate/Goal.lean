import IrGate.Stages
import IrMem.Goals
set_option autoImplicit false

namespace Ir.Gate

open Ir.Opt (Hop RoomStage Granted Linked Within RefinesIn Rooms FollowsIn Deep Sober housed most)

def still (s : RoomStage) : Stage :=
  ⟨s.name, s.check, fun _ _ _ => [], fun _ _ _ => true, fun _ _ _ h => ⟨h.1, fun _ _ _ _ z => (by cases z.2), fun _ _ _ z => (by cases z.2),
    fun _ _ _ _ _ z => (by cases z.2)⟩⟩

def hopped : Hop → Stage | .plain s => s | .room s => still s

def roomyRun (ss : List Hop) (ts : List ByteArray) : Except Why Report := run wellCheck (ss.map hopped) ts

theorem linked_of : ∀ {ss : List Hop} {Ms : List Module}, Chain (ss.map hopped) Ms → Linked ss Ms
  | [], [], h => h
  | [], [_], _ => trivial
  | [], _ :: _ :: _, h => h
  | _ :: _, [], h => h
  | _ :: _, [_], h => h
  | .plain _ :: _, _ :: _ :: _, ⟨a, b⟩ => ⟨a, linked_of b⟩
  | .room _ :: _, _ :: _ :: _, ⟨a, b⟩ => ⟨a, linked_of b⟩

def Roomed (Z : Starts) (W : World) (d : Nat) (ss : List Hop) (Ms : List Module) (I O : Module) : Prop :=
  RefinesIn (fun f as m => Z f as m ∧ ¬ Within ss Ms f) W d (housed ss Ms) ((housed ss Ms).map most) I O

theorem roomy_sound {ss : List Hop} {ts : List ByteArray} {r : Report} (h : roomyRun ss ts = .ok r) :
    ∃ I Ms, Read.texts ts = .ok (I :: Ms) ∧ ∀ Z W, Granted Z W ss (r.texts 0 I Ms) → ∀ d, Roomed Z W d ss (r.texts 0 I Ms) I (r.last I Ms) := by
  obtain ⟨I, Ms, h1, h2⟩ := checked h
  refine ⟨I, Ms, h1, fun Z W g d => ?_⟩
  have fine : ∀ M ∈ r.texts 0 I Ms, Fine W M := fun M hM => well_sound (h2.well M hM).1 (h2.well M hM).2 W
  have link := linked_of h2.chain
  unfold Report.last Roomed
  cases Ms with
  | nil => exact Opt.linked_sound fine link g d
  | cons B Ms => exact Opt.linked_sound fine link g d

theorem roomy_whole {ss : List Hop} {ts : List ByteArray} {r : Report} (h : roomyRun ss ts = .ok r) (hr : r.refused = []) :
    ∃ I Ms, Read.texts ts = .ok (I :: Ms) ∧ ∀ Z W, Granted Z W ss (I :: Ms) → ∀ d, Roomed Z W d ss (I :: Ms) I ((I :: Ms).getLast (by simp)) := by
  obtain ⟨I, Ms, h1, h2⟩ := roomy_sound h
  refine ⟨I, Ms, h1, fun Z W g d => ?_⟩
  have := h2 Z W (Report.texts_none hr 0 I Ms ▸ g) d
  rwa [Report.last_none hr, Report.texts_none hr] at this

theorem roomy_bare {ss : List Hop} {ts : List ByteArray} {r : Report} (h : roomyRun ss ts = .ok r) :
    ∃ I Ms, Read.texts ts = .ok (I :: Ms) ∧ (housed ss (r.texts 0 I Ms) = [] → ∀ Z W, Granted Z W ss (r.texts 0 I Ms) →
      RefinesFrom (fun f as m => Z f as m ∧ ¬ Within ss (r.texts 0 I Ms) f) W I (r.last I Ms)) := by
  obtain ⟨I, Ms, h1, h2⟩ := roomy_sound h
  refine ⟨I, Ms, h1, fun e Z W g => ?_⟩
  have := h2 Z W g 0
  unfold Roomed at this
  rw [e] at this
  exact this.to_from

def mixedHops (on : List Nat) : Nat → List Stage → List Hop → List Hop
  | k, s :: ss, r :: rs => (if k ∈ on then r else .plain s) :: mixedHops on (k + 1) ss rs
  | _, _, _ => []

theorem mixed_hops (on : List Nat) : ∀ (k : Nat) (ss : List Stage) (rs : List Hop), (mixedHops on k ss rs).map hopped = mixed on k ss (rs.map hopped)
  | _, [], _ => by simp only [mixedHops, mixed, List.map_nil]
  | _, _ :: _, [] => by simp only [mixedHops, mixed, List.map_nil]
  | k, s :: ss, r :: rs => by
    simp only [mixedHops, mixed, List.map_cons, mixed_hops on (k + 1) ss rs]
    split <;> rfl

def Doored : Hop → Prop | .plain s => Sober s.given s.inner | .room s => Sober s.given s.inner

def LoadedGoal : Prop := ∀ (ss : List Hop) (ts : List ByteArray) (r : Report), (∀ s ∈ ss, Doored s) → roomyRun ss ts = .ok r → r.refused = [] →
  ∃ I Ms, Read.texts ts = .ok (I :: Ms) ∧ ∀ W g d, Elide.begins I g = true → Granted (LoadedAt g W I) W ss (I :: Ms) →
    ∀ as m c t As, Rooms d m ((housed ss (I :: Ms)).map most) As → (∀ Bs, (∀ r ∈ Bs, r ∈ As) → I.tab.Init W.toFixed (Opt.Mem.without m Bs)) →
      ArgsOk I g as → start ((I :: Ms).getLast (by simp)) c g as m = some t →
        ∃ c' s, start I c' g as (Opt.Mem.without m As) = some s ∧
          FollowsIn W As (Deep W (housed ss (I :: Ms)) g as m As d) I s ((I :: Ms).getLast (by simp)) t

end Ir.Gate
