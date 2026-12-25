import IrGate.Rest
import IrWf
import IrElide
import IrCalls
import IrArms
import IrBase
set_option autoImplicit false

namespace Ir.Gate

def stages : List Stage := [Elide.stage, Calls.stage, Arms.stage, Base.stage]

theorem stages_plain : ∀ s ∈ stages, s.Plain := by
  intro s h
  simp only [stages, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> exact Stage.of_plain

def wide : List Stage := [Elide.wide, Calls.stage, Arms.wide, Base.stage]

theorem wide_mixed : mixed [0, 2] 0 stages wide = wide := rfl

theorem mixed_none : mixed [] 0 stages wide = stages := rfl

def wellCheck : Module → Except Why Unit := Wf.check

theorem well_sound : Sound wellCheck := fun _ h W => Wf.fine h W

theorem report_sound {n k : Nat} {ts : List ByteArray} {r : Report}
    (h : run wellCheck ((stages.drop n).take k) ts = .ok r) (W : World) :
    ∃ I Ms, Read.texts ts = .ok (I :: Ms) ∧ Refines W I (r.last I Ms) :=
  sound well_sound (fun s hs => stages_plain s (List.mem_of_mem_drop (List.mem_of_mem_take hs))) h W

theorem irproof_sound {ts : List ByteArray} {r : Report} (h : run wellCheck stages ts = .ok r) (W : World) :
    ∃ I Ms, Read.texts ts = .ok (I :: Ms) ∧ Refines W I (r.last I Ms) := sound well_sound stages_plain h W

theorem irproof_whole {ts : List ByteArray} {r : Report} (h : run wellCheck stages ts = .ok r) (hr : r.refused = [])
    (W : World) : ∃ I Ms, Read.texts ts = .ok (I :: Ms) ∧ Refines W I ((I :: Ms).getLast (by simp)) :=
  whole well_sound stages_plain h hr W

theorem irproof_mixed {n k : Nat} {on : List Nat} {ts : List ByteArray} {r : Report}
    (h : run wellCheck (mixed on 0 ((stages.drop n).take k) ((wide.drop n).take k)) ts = .ok r) :
    ∃ I Ms, Read.texts ts = .ok (I :: Ms) ∧ ∀ Z W, Assumed on ((wide.drop n).take k) (r.texts 0 I Ms) Z W →
      RefinesFrom (fun f as m => Z f as m ∧ Promised on ((wide.drop n).take k) (r.texts 0 I Ms) f) W I (r.last I Ms) :=
  mixed_sound well_sound (fun s hs => stages_plain s (List.mem_of_mem_drop (List.mem_of_mem_take hs))) h

theorem irproof_mixed_whole {on : List Nat} {ts : List ByteArray} {r : Report}
    (h : run wellCheck (mixed on 0 stages wide) ts = .ok r) (hr : r.refused = []) :
    ∃ I Ms, Read.texts ts = .ok (I :: Ms) ∧ ∀ Z W, Assumed on wide (I :: Ms) Z W →
      RefinesFrom (fun f as m => Z f as m ∧ Promised on wide (I :: Ms) f) W I ((I :: Ms).getLast (by simp)) :=
  mixed_whole well_sound stages_plain h hr

theorem begins_promised {on : List Nat} {I : Module} {Ms : List Module} {f : FnId} (h : Elide.begins I f = true) :
    Promised on wide (I :: Ms) f := by
  intro k _ r A B hr hA _
  match k with
  | 0 => cases hr; cases hA; simp [Elide.wide, h]
  | 1 => cases hr; rfl
  | 2 => cases hr; rfl
  | 3 => cases hr; rfl
  | k + 4 => cases hr

def LoadedAt (g : FnId) (W : World) (I : Module) : Starts := fun f _ m => f = g ∧ I.tab.Init W.toFixed m

theorem irproof_loaded {on : List Nat} {ts : List ByteArray} {r : Report}
    (h : run wellCheck (mixed on 0 stages wide) ts = .ok r) (hr : r.refused = []) :
    ∃ I Ms, Read.texts ts = .ok (I :: Ms) ∧ ∀ W g, Elide.begins I g = true → Assumed on wide (I :: Ms) (LoadedAt g W I) W →
      ∀ as m c t, I.tab.Init W.toFixed m → ArgsOk I g as → start ((I :: Ms).getLast (by simp)) c g as m = some t →
        ∃ c' s, start I c' g as m = some s ∧ Follows W I s ((I :: Ms).getLast (by simp)) t := by
  obtain ⟨I, Ms, h1, h2⟩ := irproof_mixed_whole h hr
  exact ⟨I, Ms, h1, fun W g first a as m c t init ha ht => (h2 _ W a).run g as m c t ⟨⟨rfl, init⟩, begins_promised first⟩ ha init.ok ht⟩

inductive Booted (e g : FnId) (W : World) (I O : Module) : Starts
  | boot {as : List Val} {m : Mem} : I.tab.Init W.toFixed m → Booted e g W I O e as m
  | main {as bs : List Val} {m m' : Mem} {c : Choice} {t : State} {seen : List Event} {v : Option Val} : I.tab.Init W.toFixed m →
      ArgsOk I e bs → start O c e bs m = some t → Ends W O t seen (.ret v m') → Booted e g W I O g as m'

theorem irproof_booted {on : List Nat} {ts : List ByteArray} {r : Report}
    (h : run wellCheck (mixed on 0 stages wide) ts = .ok r) (hr : r.refused = []) :
    ∃ I Ms, Read.texts ts = .ok (I :: Ms) ∧ ∀ W e g, Elide.begins I e = true → Elide.begins I g = true →
      Assumed on wide (I :: Ms) (Booted e g W I ((I :: Ms).getLast (by simp))) W →
      ∀ m c t, I.tab.Init W.toFixed m → ArgsOk I e [] → start ((I :: Ms).getLast (by simp)) c e [] m = some t →
        ∃ c' s, start I c' e [] m = some s ∧ Follows W I s ((I :: Ms).getLast (by simp)) t ∧
          ∀ seen v m1 d u, Ends W ((I :: Ms).getLast (by simp)) t seen (.ret v m1) → ArgsOk I g [] →
            start ((I :: Ms).getLast (by simp)) d g [] m1 = some u →
            WrongBy W I s seen ∨ ∃ n1 d' x, Ends W I s seen (.ret v n1) ∧ n1.Less m1 ∧ start I d' g [] n1 = some x ∧
              Follows W I x ((I :: Ms).getLast (by simp)) u := by
  obtain ⟨I, Ms, h1, h2⟩ := checked h
  have q := Report.texts_none hr 0 I Ms
  have fine : ∀ M ∈ I :: Ms, ∀ W, Fine W M := fun M hM W => well_sound (h2.well M (q ▸ hM)).1 (h2.well M (q ▸ hM)).2 W
  refine ⟨I, Ms, h1, fun W e g first second a m c t init ha ht => ?_⟩
  have h3 := h2.mixed stages_plain well_sound (W := W) (Z := Booted e g W I ((I :: Ms).getLast (by simp))) (by rw [q]; exact a)
  rw [Report.last_none hr, q] at h3
  have hI := fine I (by simp) W
  have hO := fine _ (List.getLast_mem (l := I :: Ms) (by simp)) W
  obtain ⟨c', s, hs, hf⟩ := h3.run e [] m c t ⟨.boot init, begins_promised first⟩ ha init.ok ht
  refine ⟨c', s, hs, hf, fun seen v m1 d u he hb hu => ?_⟩
  rcases hf.ends _ _ he with ⟨z, k1, k2⟩ | hw
  · cases z with
    | ret v' n1 =>
      obtain ⟨rfl, k2⟩ := k2
      have ha' := h3.args (Z := _) (f := e) (m := m) ⟨.boot init, begins_promised first⟩ ha
      obtain ⟨d', x, hx, hxf⟩ := h3.next hI ⟨.main init ha ht he, begins_promised second⟩ hb k2 (ends_ok hI ha init.ok hs k1)
        (ends_ok hO ha' init.ok ht he) hu
      exact .inr ⟨n1, d', x, k1, k2, hx, hxf⟩
    | trap => cases k2
    | wrong w => exact .inl ⟨_, w, List.prefix_rfl, k1⟩
  · exact .inl hw

theorem irproof_session {on : List Nat} {ts : List ByteArray} {r : Report}
    (h : run wellCheck (mixed on 0 stages wide) ts = .ok r) (hr : r.refused = []) :
    ∃ I Ms, Read.texts ts = .ok (I :: Ms) ∧ ∀ Z W, Assumed on wide (I :: Ms) Z W → ∀ xs m m', m.Ok →
      Session (fun f as m => (Z f as m ∧ Promised on wide (I :: Ms) f) ∧ Had I f) W ((I :: Ms).getLast (by simp)) m xs m' →
      (∃ n', Session (fun _ _ _ => True) W I m xs n' ∧ n'.Less m') ∨ SessionWrong W I m xs := by
  obtain ⟨I, Ms, h1, h2⟩ := checked h
  have e := Report.texts_none hr 0 I Ms
  have fine : ∀ M ∈ I :: Ms, ∀ W, Fine W M := fun M hM W => well_sound (h2.well M (e ▸ hM)).1 (h2.well M (e ▸ hM)).2 W
  refine ⟨I, Ms, h1, fun Z W g xs m m' hm k => ?_⟩
  have h3 := h2.mixed stages_plain well_sound (e.symm ▸ g)
  rw [Report.last_none hr, e] at h3
  exact (h3.fewer (Y := fun f as m => (Z f as m ∧ Promised on wide (I :: Ms) f) ∧ Had I f) fun _ _ _ z => z.1).session (fine I (by simp) W)
    (fine _ (List.getLast_mem _) W) (fun _ _ _ z => z.2) k (.refl m) hm hm

end Ir.Gate
