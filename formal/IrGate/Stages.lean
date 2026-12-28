import IrGate.Budget
import IrGate.Swift
import IrMem.SlotStage
set_option autoImplicit false

namespace Ir.Gate

def noChecker : Why := .unsupported "a step that has no checker yet"

def unknown : Search := fun _ _ _ => .error noChecker

def refuse (name : String) : Stage := Kit.stage name {} unknown

def Rung.alone (s : Stage) (p : s.Plain) (h : Near s.check) : Rung := { plain := s, wide := s, kin := some ⟨.same p h⟩ }

theorem owns_of {s : Stage} (h : Opt.Sober s.given s.inner) (A B : Module) (f : FnId) (k : s.inner A B f = true) :
    Elide.begins A f = false ∧ ∃ q, s.given A B q ≠ [] := by
  refine ⟨?_, h.only A B f k⟩
  cases e : Elide.begins A f with
  | false => rfl
  | true => rw [h.door A B f e] at k; cases k

def Rung.leaning (s : Stage) (h : Opt.Sober s.given s.inner) : Rung where
  plain := Opt.Stage.strict s h
  wide := s
  lean := some ⟨fun A B f k e => by
    show Opt.Stage.bare s A B f = .ok ()
    unfold Opt.Stage.bare
    rw [e]
    exact k⟩
  first := true
  owns := some ⟨owns_of h⟩

def none_ (name : String) : Rung :=
  { Rung.alone (refuse name) ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩ (kit_near {} unknown fun _ _ _ _ _ _ => rfl) with ready := false }

def roomy : Search := fun _ _ _ => .error (.unsupported "slots may be gone, and only a run with a spare region can accept that")

def roomOnly (name : String) : Rung := .alone (Kit.stage name {} roomy) ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩ (kit_near {} roomy fun _ _ _ _ _ _ => rfl)

def elide : Rung := { plain := Elide.stage, wide := Elide.wide }
def calls : Rung := .alone Calls.stage ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩ Calls.check_near
def arms : Rung := { plain := Arms.spare, wide := Arms.spareWide, kin := some ⟨Arms.spare_kin⟩ }
def base : Rung := .alone Base.stage ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩ Base.check_near

def load (name : String) : Rung := ({ Rung.leaning Opt.Load.stage Opt.Load.sober with kin := some ⟨Opt.Load.kin⟩ } : Rung).called name
def slot (name : String) : Rung := roomOnly name
def part (name : String) : Rung := arms.called name
def scalar (name : String) : Rung := ({ plain := Scalar.firm, wide := Scalar.stage, kin := some ⟨Scalar.kin⟩ } : Rung).called name
def loops (name : String) : Rung := (Rung.alone Loops.stage ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩ Loops.check_near).called name
def late : Rung := { plain := Late.sureStage, wide := Late.stage, kin := some ⟨Late.kin⟩, owns := some ⟨owns_of Late.sober⟩ }

def rungs : List Rung := [elide, calls.called "calls1", part "clean1", calls, part "tidy", load "load", slot "slot", part "mem", scalar "scalar", loops "unroll", loops "unswitch", loops "hoist", loops "loops",
  load "load2", slot "slot2", part "mem2", scalar "scalar2", part "site", arms, base, late, base.called "swept"]

def stages : List Stage := rungs.map (·.plain)
def wide : List Stage := rungs.map (·.wide)

structure Rung.Right (r : Rung) : Prop where
  plain : r.plain.Plain
  door : ∀ (A B : Module) (f : FnId), Elide.begins A f = true → r.wide.inner A B f = false

theorem Rung.Right.leaning {s : Stage} {h : Opt.Sober s.given s.inner} : (Rung.leaning s h).Right :=
  ⟨⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩, h.door⟩

theorem Rung.Right.called {r : Rung} (h : r.Right) (n : String) : (r.called n).Right := ⟨⟨h.plain.given, h.plain.inner⟩, h.door⟩

theorem elide_right : elide.Right := ⟨⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ h => by simp [elide, Elide.wide, h]⟩
theorem late_right : late.Right := ⟨⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩, Late.sober.door⟩
theorem roomOnly_right (name : String) : (roomOnly name).Right := ⟨⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ => rfl⟩

theorem rungs_right : ∀ r ∈ rungs, r.Right := by
  intro r h
  simp only [rungs, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact elide_right | exact late_right | exact ⟨⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩, Opt.Load.sober.door⟩ | exact Rung.Right.leaning.called _ | exact Rung.Right.leaning | exact ⟨⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ => rfl⟩

theorem plains {rs : List Rung} (h : ∀ r ∈ rs, r.Right) : ∀ s ∈ rs.map (·.plain), s.Plain := by
  intro s hs
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
  exact (h r hr).plain

theorem stages_plain : ∀ s ∈ stages, s.Plain := plains rungs_right

theorem mixed_none : mixed [] 0 stages wide = stages := rfl

def wellCheck : Module → Except Why Unit := Wf.check

theorem well_sound : Sound wellCheck := fun _ h W => Wf.fine h W

theorem begins_step {chk : Check} {A B : Module} {f : FnId} (h : Pairwise chk A B) (k : Elide.begins A f = true) : Elide.begins B f = true := by
  unfold Elide.begins at k ⊢
  rw [Bool.or_eq_true] at k ⊢
  refine k.imp (fun e => h.1 ▸ e) fun e => ?_
  cases hx : A.head? f with
  | none => rw [hx] at e; cases e
  | some x =>
    have hb : B.head? f = some x := by
      rcases h.2.2 f with ⟨e, _⟩ | ⟨e | e, _⟩
      · exact e ▸ hx
      · rw [e] at hx; cases hx
      · exact e ▸ hx
    rw [hb]
    rwa [hx] at e

theorem chain_doors {on : List Nat} {f : FnId} : ∀ {rs : List Rung} {k : Nat} {A : Module} {Ms : List Module}, (∀ r ∈ rs, r.Right) →
    Chain (mixed on k (rs.map (·.plain)) (rs.map (·.wide))) (A :: Ms) → Elide.begins A f = true →
    ∀ (j : Nat) (r : Stage) (C D : Module), (rs.map (·.wide))[j]? = some r → (A :: Ms)[j]? = some C → (A :: Ms)[j + 1]? = some D → r.inner C D f = false
  | [], _, _, _, _, _, _, _, _, _, _, h, _, _ => by cases h
  | _ :: _, _, _, [], _, _, _, j, _, _, _, _, _, h => by simp at h
  | r :: rs, k, A, B :: Ms, hr, h, hb, j, s, C, D, h1, h2, h3 => by
    simp only [List.map_cons, mixed] at h
    cases j with
    | zero => cases h1; cases h2; cases h3; exact (hr r (by simp)).door _ _ f hb
    | succ j => exact chain_doors (fun r h => hr r (by simp [h])) h.2 (begins_step h.1 hb) j s C D h1 h2 h3

section
variable {rs : List Rung} {on : List Nat} {r : Report} {I : Module} {Ms : List Module}

abbrev Told (rs : List Rung) (on : List Nat) (r : Report) (I : Module) (Ms : List Module) : Prop :=
  Holds wellCheck (mixed on 0 (rs.map (·.plain)) (rs.map (·.wide))) r I Ms

theorem told_mixed (hr : ∀ r ∈ rs, r.Right) (h : Told rs on r I Ms) (Z : Starts) (W : World)
    (g : Assumed on (rs.map (·.wide)) (r.texts 0 I Ms) Z W) :
    RefinesFrom (fun f as m => Z f as m ∧ Promised on (rs.map (·.wide)) (r.texts 0 I Ms) f) W I (r.last I Ms) := h.mixed (plains hr) well_sound g

theorem told_whole (hr : ∀ r ∈ rs, r.Right) (h : Told rs on r I Ms) (n : r.refused = []) (Z : Starts) (W : World)
    (g : Assumed on (rs.map (·.wide)) (I :: Ms) Z W) :
    RefinesFrom (fun f as m => Z f as m ∧ Promised on (rs.map (·.wide)) (I :: Ms) f) W I ((I :: Ms).getLast (by simp)) := by
  have := told_mixed hr h Z W (Report.texts_none n 0 I Ms ▸ g)
  rwa [Report.last_none n, Report.texts_none n] at this

theorem told_plain (hr : ∀ r ∈ rs, r.Right) (h : Told rs [] r I Ms) (n : r.refused = []) (W : World) : Refines W I ((I :: Ms).getLast (by simp)) :=
  (told_whole hr h n (fun _ _ _ => True) W fun _ k => (by cases k)).on fun _ _ _ _ => ⟨trivial, fun _ k => (by cases k)⟩

theorem told_doors (hr : ∀ r ∈ rs, r.Right) (h : Told rs on r I Ms) (n : r.refused = []) {f : FnId} (hb : Elide.begins I f = true) :
    Promised on (rs.map (·.wide)) (I :: Ms) f := fun j _ s A B h1 h2 h3 =>
  chain_doors hr (by have := h.chain; rwa [Report.texts_none n] at this) hb j s A B h1 h2 h3

end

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

theorem irproof_mixed_all {on : List Nat} {ts : List ByteArray} {r : Report}
    (h : run wellCheck (mixed on 0 stages wide) ts = .ok r) :
    ∃ I Ms, Read.texts ts = .ok (I :: Ms) ∧ ∀ Z W, Assumed on wide (r.texts 0 I Ms) Z W →
      RefinesFrom (fun f as m => Z f as m ∧ Promised on wide (r.texts 0 I Ms) f) W I (r.last I Ms) :=
  mixed_sound well_sound stages_plain h

theorem irproof_mixed_whole {on : List Nat} {ts : List ByteArray} {r : Report}
    (h : run wellCheck (mixed on 0 stages wide) ts = .ok r) (hr : r.refused = []) :
    ∃ I Ms, Read.texts ts = .ok (I :: Ms) ∧ ∀ Z W, Assumed on wide (I :: Ms) Z W →
      RefinesFrom (fun f as m => Z f as m ∧ Promised on wide (I :: Ms) f) W I ((I :: Ms).getLast (by simp)) :=
  mixed_whole well_sound stages_plain h hr

def LoadedAt (g : FnId) (W : World) (I : Module) : Starts := fun f _ m => f = g ∧ I.tab.Init W.toFixed m

inductive Booted (e g : FnId) (W : World) (I O : Module) : Starts
  | boot {as : List Val} {m : Mem} : I.tab.Init W.toFixed m → Booted e g W I O e as m
  | main {as bs : List Val} {m m' : Mem} {c : Choice} {t : State} {seen : List Event} {v : Option Val} : I.tab.Init W.toFixed m →
      ArgsOk I e bs → start O c e bs m = some t → Ends W O t seen (.ret v m') → Booted e g W I O g as m'

section
variable {rs : List Rung} {on : List Nat} {r : Report} {I : Module} {Ms : List Module}

theorem told_loaded (hr : ∀ r ∈ rs, r.Right) (h : Told rs on r I Ms) (n : r.refused = []) (W : World) (g : FnId) (first : Elide.begins I g = true)
    (a : Assumed on (rs.map (·.wide)) (I :: Ms) (LoadedAt g W I) W) (as : List Val) (m : Mem) (c : Choice) (t : State)
    (init : I.tab.Init W.toFixed m) (ha : ArgsOk I g as) (ht : start ((I :: Ms).getLast (by simp)) c g as m = some t) :
    ∃ c' s, start I c' g as m = some s ∧ Follows W I s ((I :: Ms).getLast (by simp)) t :=
  (told_whole hr h n _ W a).run g as m c t ⟨⟨rfl, init⟩, told_doors hr h n first⟩ ha init.ok ht

theorem told_fine (h : Told rs on r I Ms) (n : r.refused = []) : ∀ M ∈ I :: Ms, ∀ W, Fine W M := fun M hM W =>
  have q := Report.texts_none n 0 I Ms
  well_sound (h.well M (q ▸ hM)).1 (h.well M (q ▸ hM)).2 W

theorem told_booted (hr : ∀ r ∈ rs, r.Right) (h : Told rs on r I Ms) (n : r.refused = []) (W : World) (e g : FnId)
    (first : Elide.begins I e = true) (second : Elide.begins I g = true)
    (a : Assumed on (rs.map (·.wide)) (I :: Ms) (Booted e g W I ((I :: Ms).getLast (by simp))) W)
    (m : Mem) (c : Choice) (t : State) (init : I.tab.Init W.toFixed m) (ha : ArgsOk I e []) (ht : start ((I :: Ms).getLast (by simp)) c e [] m = some t) :
    ∃ c' s, start I c' e [] m = some s ∧ Follows W I s ((I :: Ms).getLast (by simp)) t ∧
      ∀ seen v m1 d u, Ends W ((I :: Ms).getLast (by simp)) t seen (.ret v m1) → ArgsOk I g [] →
        start ((I :: Ms).getLast (by simp)) d g [] m1 = some u →
        WrongBy W I s seen ∨ ∃ n1 d' x, Ends W I s seen (.ret v n1) ∧ n1.Less m1 ∧ start I d' g [] n1 = some x ∧
          Follows W I x ((I :: Ms).getLast (by simp)) u := by
  have h3 := told_whole hr h n _ W a
  have hI := told_fine h n I (by simp) W
  have hO := told_fine h n _ (List.getLast_mem (l := I :: Ms) (by simp)) W
  obtain ⟨c', s, hs, hf⟩ := h3.run e [] m c t ⟨.boot init, told_doors hr h n first⟩ ha init.ok ht
  refine ⟨c', s, hs, hf, fun seen v m1 d u he hb hu => ?_⟩
  rcases hf.ends _ _ he with ⟨z, k1, k2⟩ | hw
  · cases z with
    | ret v' n1 =>
      obtain ⟨rfl, k2⟩ := k2
      have ha' := h3.args (Z := _) (f := e) (m := m) ⟨.boot init, told_doors hr h n first⟩ ha
      obtain ⟨d', x, hx, hxf⟩ := h3.next hI ⟨.main init ha ht he, told_doors hr h n second⟩ hb k2 (ends_ok hI ha init.ok hs k1)
        (ends_ok hO ha' init.ok ht he) hu
      exact .inr ⟨n1, d', x, k1, k2, hx, hxf⟩
    | trap => cases k2
    | wrong w => exact .inl ⟨_, w, List.prefix_rfl, k1⟩
  · exact .inl hw

theorem told_session (hr : ∀ r ∈ rs, r.Right) (h : Told rs on r I Ms) (n : r.refused = []) (Z : Starts) (W : World)
    (a : Assumed on (rs.map (·.wide)) (I :: Ms) Z W) : ∀ xs m m', m.Ok →
      Session (fun f as m => (Z f as m ∧ Promised on (rs.map (·.wide)) (I :: Ms) f) ∧ Had I f) W ((I :: Ms).getLast (by simp)) m xs m' →
      (∃ n', Session (fun _ _ _ => True) W I m xs n' ∧ n'.Less m') ∨ SessionWrong W I m xs := fun _ m _ hm k =>
  ((told_whole hr h n Z W a).fewer (Y := fun f as m => (Z f as m ∧ Promised on (rs.map (·.wide)) (I :: Ms) f) ∧ Had I f) fun _ _ _ z => z.1).session
    (told_fine h n I (by simp) W) (told_fine h n _ (List.getLast_mem _) W) (fun _ _ _ z => z.2) k (.refl m) hm hm

end

theorem irproof_loaded {on : List Nat} {ts : List ByteArray} {r : Report}
    (h : run wellCheck (mixed on 0 stages wide) ts = .ok r) (hr : r.refused = []) :
    ∃ I Ms, Read.texts ts = .ok (I :: Ms) ∧ ∀ W g, Elide.begins I g = true → Assumed on wide (I :: Ms) (LoadedAt g W I) W →
      ∀ as m c t, I.tab.Init W.toFixed m → ArgsOk I g as → start ((I :: Ms).getLast (by simp)) c g as m = some t →
        ∃ c' s, start I c' g as m = some s ∧ Follows W I s ((I :: Ms).getLast (by simp)) t := by
  obtain ⟨I, Ms, h1, h2⟩ := checked h
  exact ⟨I, Ms, h1, told_loaded rungs_right h2 hr⟩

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
  exact ⟨I, Ms, h1, told_booted rungs_right h2 hr⟩

theorem irproof_session {on : List Nat} {ts : List ByteArray} {r : Report}
    (h : run wellCheck (mixed on 0 stages wide) ts = .ok r) (hr : r.refused = []) :
    ∃ I Ms, Read.texts ts = .ok (I :: Ms) ∧ ∀ Z W, Assumed on wide (I :: Ms) Z W → ∀ xs m m', m.Ok →
      Session (fun f as m => (Z f as m ∧ Promised on wide (I :: Ms) f) ∧ Had I f) W ((I :: Ms).getLast (by simp)) m xs m' →
      (∃ n', Session (fun _ _ _ => True) W I m xs n' ∧ n'.Less m') ∨ SessionWrong W I m xs := by
  obtain ⟨I, Ms, h1, h2⟩ := checked h
  exact ⟨I, Ms, h1, fun Z W g => told_session rungs_right h2 hr Z W g⟩

end Ir.Gate
