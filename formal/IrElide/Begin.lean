import IrKit.Follow
set_option autoImplicit false

namespace Ir.Elide

open Duo (inputs)

theorem on_skipIn {K : Duo} {f : Frame} {fs : List Frame} {g : Frame} {n m : Mem} {s t : State} {a : Inst} {v : Option Val} {fill : Raw}
    (h : K.On (f :: fs) g n m s t) (ha : K.A.code f = some (.inl a)) (sa : a.op ≠ .slot)
    (hv : act K.W.toFixed K.A.tab n fill a.op a.ty a.tys (inputs K.W.toFixed K.A f a) = .val v n) :
    ∃ s', Step K.W K.A s [] s' ∧ K.On (f.after a.res v :: fs) g n m s' t := by
  obtain ⟨⟨h1, n0, m0, d, h2, h3, h4, h5⟩, h6, h7⟩ := h
  rename_i ss _
  have st : Step K.W K.A ⟨f :: fs ++ ss, n⟩ [] ⟨f.after a.res v :: fs ++ ss, n⟩ := .silent (c := ⟨false, [], fill⟩) (by
    rw [List.cons_append, step_act ha sa]; dsimp only; rw [hv]; rfl)
  exact ⟨_, st, ⟨⟨h1, n0, m0, d, (bottom_after f fs _ _).trans h2, h3, h4, h5⟩, h6.step st, h7⟩⟩

theorem on_skipOut {K : Duo} {fs : List Frame} {g : Frame} {n m : Mem} {s t : State} {b : Inst} {v : Option Val} {k : Nat} {i o : Bool}
    (h : K.On fs g n m s t) (hb : K.B.code g = some (.inl b)) (sb : b.op ≠ .slot)
    (hv : ∀ fill, act K.W.toFixed K.B.tab m fill b.op b.ty b.tys (inputs K.W.toFixed K.B g b) = .val v m)
    (next : ∀ t', Step K.W K.B t [] t' → K.On fs (g.after b.res v) n m s t' → Walk K.W K.A K.B K.Cut k i true s t') :
    Walk K.W K.A K.B K.Cut (k + 1) i o s t := by
  obtain ⟨⟨h1, n0, m0, d, h2, h3, h4, h5⟩, h6, h7⟩ := h
  rename_i ss ts
  have hs : ∀ c ts, step K.W.toFixed K.B c ⟨g :: ts, m⟩ = .next ⟨g.after b.res v :: ts, m⟩ := fun c ts => by
    rw [step_act hb sb, hv]; rfl
  refine .inr (.inr (.inr ⟨fun {c t'} e => ?_, fun {c _} e => ?_, fun {c _ _ _} e => ?_⟩))
  · rw [hs c] at e
    cases e
    have st := Step.silent (W := K.W) (hs c ts)
    exact next _ st ⟨⟨h1, n0, m0, d, h2, h3, h4, h5⟩, h6, h7.step st⟩
  · rw [hs c] at e; cases e
  · rw [hs c] at e; cases e

end Ir.Elide
