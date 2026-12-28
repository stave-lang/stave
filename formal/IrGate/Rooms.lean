import IrGate.Loaded
set_option autoImplicit false

namespace Ir.Gate

open Ir.Opt (Hop RoomStage Granted Linked Within RefinesIn Rooms FollowsIn Deep Sober housed most)

inductive Step
  | plain (r : Rung)
  | room (s : Stage) (t : RoomStage) (sober : Sober t.given t.inner) (kin : Option (PLift (Kin s (still t))))

def Step.rung : Step → Rung
  | .plain r => r
  | .room s t _ k => { plain := s, wide := still t, kin := k, first := true }

def Step.hop : Step → Hop
  | .plain r => .plain r.wide
  | .room _ t _ _ => .room t

def Step.roomy : Step → Bool
  | .plain _ => false
  | .room .. => true

def Step.sole : Step → Rung
  | .plain r => r
  | .room s _ _ _ => { plain := s, wide := s }

structure Step.Right (s : Step) : Prop where
  sole : s.sole.Right
  shut : Shut s.hop

theorem Step.Right.plain {r : Rung} (h : r.Right) : (Step.plain r).Right := ⟨h, h.door⟩

theorem Step.Right.room {s : Stage} (h : s.Plain) {t : RoomStage} (sober : Sober t.given t.inner) {k : Option (PLift (Kin s (still t)))} :
    (Step.room s t sober k).Right := ⟨⟨h, fun A B f _ => h.inner A B f⟩, sober.door⟩

theorem Step.Right.bare {s : Step} (h : s.Right) : s.rung.plain.Plain := by
  cases s with
  | plain r => exact h.sole.plain
  | room s t _ _ => exact h.sole.plain

theorem Step.hopped (s : Step) : hopped s.hop = s.rung.wide := by cases s <;> rfl

theorem still_near {t : RoomStage} {s : Stage} (a : Near s.check) (b : Near t.check)
    (h : ∀ A B f, s.check A B f = .ok () → t.check A B f = .ok ()) : Kin s (still t) := ⟨a, b, h, fun _ _ _ _ => rfl⟩

section
variable {ss : List Step} {on : List Nat} {r : Report} {I : Module} {Ms : List Module}

abbrev hopsOf (on : List Nat) (ss : List Step) : List Hop := mixedHops on 0 (ss.map (·.rung.plain)) (ss.map (·.hop))

theorem mixed_mem {on : List Nat} {x : Hop} : ∀ {k : Nat} {ps : List Stage} {hs : List Hop}, x ∈ mixedHops on k ps hs → (∃ p ∈ ps, x = .plain p) ∨ x ∈ hs
  | _, [], _, h => by simp [mixedHops] at h
  | _, _ :: _, [], h => by simp [mixedHops] at h
  | k, p :: ps, q :: hs, h => by
    simp only [mixedHops, List.mem_cons] at h
    rcases h with h | h
    · split at h
      · exact .inr (h ▸ List.mem_cons_self)
      · exact .inl ⟨p, List.mem_cons_self, h⟩
    · rcases mixed_mem h with ⟨p, hp, e⟩ | h
      · exact .inl ⟨p, List.mem_cons_of_mem _ hp, e⟩
      · exact .inr (List.mem_cons_of_mem _ h)

theorem hops_shut (hs : ∀ s ∈ ss, s.Right) (on : List Nat) : ∀ x ∈ hopsOf on ss, Shut x := by
  intro x hx
  rcases mixed_mem hx with ⟨p, hp, rfl⟩ | h
  · obtain ⟨s, h1, rfl⟩ := List.mem_map.mp hp
    exact fun A B f _ => (hs s h1).bare.inner A B f
  · obtain ⟨s, h1, rfl⟩ := List.mem_map.mp h
    exact (hs s h1).shut

theorem told_linked (h : Told (ss.map (·.rung)) on r I Ms) : Linked (hopsOf on ss) (r.texts 0 I Ms) := by
  apply linked_of
  have e : (ss.map (·.hop)).map hopped = ss.map (·.rung.wide) := by simp [Step.hopped]
  rw [hopsOf, mixed_hops, e]
  have := h.chain
  rwa [List.map_map, List.map_map] at this

theorem told_roomed (h : Told (ss.map (·.rung)) on r I Ms) (Z : Starts) (W : World) (g : Granted Z W (hopsOf on ss) (r.texts 0 I Ms)) (d : Nat) :
    Roomed Z W d (hopsOf on ss) (r.texts 0 I Ms) I (r.last I Ms) := by
  have fine : ∀ M ∈ r.texts 0 I Ms, Fine W M := fun M hM => well_sound (h.well M hM).1 (h.well M hM).2 W
  have link := told_linked h
  unfold Report.last Roomed
  cases Ms with
  | nil => exact Opt.linked_sound fine link g d
  | cons B Ms => exact Opt.linked_sound fine link g d

theorem told_roomed_loaded (h : Told (ss.map (·.rung)) on r I Ms) (n : r.refused = []) (hs : ∀ s ∈ ss, s.Right)
    (W : World) (g : FnId) (d : Nat) (first : Elide.begins I g = true) (given : Granted (LoadedAt g W I) W (hopsOf on ss) (I :: Ms))
    (as : List Val) (m : Mem) (c : Choice) (t : State) (As : List Region) (rooms : Rooms d m ((housed (hopsOf on ss) (I :: Ms)).map most) As)
    (init : ∀ Bs, (∀ r ∈ Bs, r ∈ As) → I.tab.Init W.toFixed (Opt.Mem.without m Bs)) (ha : ArgsOk I g as)
    (ht : start ((I :: Ms).getLast (by simp)) c g as m = some t) :
    ∃ c' s, start I c' g as (Opt.Mem.without m As) = some s ∧
      FollowsIn W As (Deep W (housed (hopsOf on ss) (I :: Ms)) g as m As d) I s ((I :: Ms).getLast (by simp)) t := by
  have link := told_linked h
  rw [Report.texts_none n] at link
  have h3 := told_roomed h (LoadedAt g W I) W (Report.texts_none n 0 I Ms ▸ given) d
  rw [Report.last_none n, Report.texts_none n] at h3
  have ok : m.Ok := (Opt.Mem.without_nil m ▸ init [] (fun _ h => by cases h)).ok
  exact h3.run g as m c t As (fun Bs hB => ⟨⟨rfl, init Bs hB⟩, not_within (hops_shut hs on) link first⟩) ha ok rooms ht

end

def roomOf (r : Rung) : Option { t : RoomStage // Sober t.given t.inner } :=
  if r.plain.name == "slot" || r.plain.name == "slot2" then some ⟨Opt.Slot.stage, Opt.Slot.sober⟩ else none

def stepOf (r : Rung) : Step := match roomOf r with
  | none => .plain r
  | some t => .room r.plain t.1 t.2 none

def steps : List Step := rungs.map stepOf

theorem steps_plain : steps.map (·.rung.plain) = stages := by
  simp only [steps, stages, List.map_map]
  refine List.map_congr_left fun r _ => ?_
  simp only [Function.comp, stepOf]
  split <;> rfl

theorem steps_right : ∀ s ∈ steps, s.Right := by
  intro s h
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
  unfold stepOf
  split
  · exact .plain (rungs_right r hr)
  · exact .room (rungs_right r hr).plain _

theorem soles_right {ss : List Step} (h : ∀ s ∈ ss, s ∈ steps) : ∀ r ∈ ss.map (·.sole), r.Right := by
  intro r hr
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
  exact (steps_right s (h s hs)).sole

theorem soles_plain : steps.map (·.sole.plain) = stages := by
  simp only [steps, stages, List.map_map]
  refine List.map_congr_left fun r _ => ?_
  simp only [Function.comp, stepOf]
  split <;> rfl

end Ir.Gate
