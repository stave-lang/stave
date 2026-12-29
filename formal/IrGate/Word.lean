import IrGate.Rooms
import IrMem.WordPlan
set_option autoImplicit false

namespace Ir.Gate

open Ir.Opt (Granted Within Rooms FollowsIn Deep housed most)
open Ir.Opt.Word (Apart FollowsOff word_joined word_sound)

section
variable {rs qs : List Rung} {on os : List Nat} {r q : Report} {I B : Module} {Ms Os : List Module} {P : Opt.Word.Plan}

theorem told_worded (hr : ∀ x ∈ rs, x.Right) (hq : ∀ x ∈ qs, x.Right) (h : Told rs on r I Ms) (n : r.refused = [])
    (ok : P.check ((I :: Ms).getLast (by simp)) B = true) (tab : ((I :: Ms).getLast (by simp)).tab = B.tab) (k : Told qs os q B Os) (n' : q.refused = [])
    (Y Z : Starts) (W : World) (g : Assumed on (rs.map (·.wide)) (I :: Ms) Y W) (g' : Assumed os (qs.map (·.wide)) (B :: Os) Z W)
    {f : FnId} {as : List Val} {m : Mem} (y : Y f as m ∧ Promised on (rs.map (·.wide)) (I :: Ms) f) (z : Z f as m ∧ Promised os (qs.map (·.wide)) (B :: Os) f)
    (ha : ArgsOk I f as) (hm : m.Ok) (w : Word)
    (apart : ∀ c s, start ((I :: Ms).getLast (by simp)) c f as m = some s → Apart W ((I :: Ms).getLast (by simp)) P w s)
    {c : Choice} {t : State} (ht : start ((B :: Os).getLast (by simp)) c f as m = some t) :
    ∃ c' s, start I c' f as m = some s ∧ FollowsOff W w I s ((B :: Os).getLast (by simp)) t :=
  word_joined (told_whole hr h n Y W g) (Opt.Word.Plan.check_ok ok tab) (told_whole hq k n' Z W g') (told_fine h n _ (List.getLast_mem _) W) y z ha hm apart ht

end

section
variable {ss : List Step} {qs : List Rung} {on os : List Nat} {r q : Report} {I B : Module} {Ms Os : List Module} {P : Opt.Word.Plan}

theorem told_worded_roomed (hq : ∀ x ∈ qs, x.Right) (h : Told (ss.map (·.rung)) on r I Ms) (n : r.refused = [])
    (ok : P.check ((I :: Ms).getLast (by simp)) B = true) (tab : ((I :: Ms).getLast (by simp)).tab = B.tab) (k : Told qs os q B Os) (n' : q.refused = [])
    (Y Z : Starts) (W : World) (d : Nat) (g : Granted Y W (hopsOf on ss) (I :: Ms)) (g' : Assumed os (qs.map (·.wide)) (B :: Os) Z W)
    {f : FnId} {as : List Val} {m : Mem} {As : List Region} (y : ∀ Bs, (∀ r ∈ Bs, r ∈ As) → Y f as (Opt.Mem.without m Bs) ∧ ¬ Within (hopsOf on ss) (I :: Ms) f)
    (rooms : Rooms d m ((housed (hopsOf on ss) (I :: Ms)).map most) As) (z : Z f as m ∧ Promised os (qs.map (·.wide)) (B :: Os) f)
    (ha : ArgsOk I f as) (hm : m.Ok) (w : Word)
    (apart : ∀ c s, start ((I :: Ms).getLast (by simp)) c f as m = some s → Apart W ((I :: Ms).getLast (by simp)) P w s)
    {c : Choice} {t : State} (ht : start ((B :: Os).getLast (by simp)) c f as m = some t) :
    ∃ c' s c1 u, start I c' f as (Opt.Mem.without m As) = some s ∧ start ((I :: Ms).getLast (by simp)) c1 f as m = some u ∧
      FollowsIn W As (Deep W (housed (hopsOf on ss) (I :: Ms)) f as m As d) I s ((I :: Ms).getLast (by simp)) u ∧
      FollowsOff W w ((I :: Ms).getLast (by simp)) u ((B :: Os).getLast (by simp)) t := by
  have h3 := told_roomed h Y W (Report.texts_none n 0 I Ms ▸ g) d
  rw [Report.last_none n, Report.texts_none n] at h3
  have K := told_whole hq k n' Z W g'
  have H := Opt.Word.Plan.check_ok ok tab
  have y0 : Y f as m ∧ ¬ Within (hopsOf on ss) (I :: Ms) f := by have := y [] (fun _ e => by cases e); rwa [Opt.Mem.without_nil] at this
  have hA : ArgsOk ((I :: Ms).getLast (by simp)) f as := by
    obtain ⟨x, h1, h2, h3'⟩ := ha
    exact ⟨x, h3.head f as m x y0 h1, h2, h3.tab ▸ h3'⟩
  have hB : ArgsOk B f as := by
    obtain ⟨x, h1, h2, h3'⟩ := hA
    exact ⟨x, H.head f ▸ h1, h2, H.tab ▸ h3'⟩
  obtain ⟨c1, t1, h5, h6⟩ := K.run f as m c t z hB hm ht
  obtain ⟨u, h7, h8⟩ := word_sound H (fun c s hs => (apart c s hs).good H (told_fine h n _ (List.getLast_mem _) W) hA hm hs) h5
  obtain ⟨c', s, h9, h10⟩ := h3.run f as m c1 u As y ha hm rooms h7
  exact ⟨c', s, c1, u, h9, h7, h10, h8.after h6⟩

end

end Ir.Gate
