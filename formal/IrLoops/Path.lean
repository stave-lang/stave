import IrLoops.Early
set_option autoImplicit false

namespace Ir.Loops

open Tab Duo Arms

inductive Script
  | top (s : Script)
  | out (s : Script)
  | both (s : Script)
  | drop (s : Script)
  | early (c : Nat) (s : Script)
  | enter (ps : List Nat) (s : Script)
  | leave (s : Script)
  | forkTop (yes no : Script)
  | forkOut (yes no : Script)
  | split (node : Nat) (yes no : Script)
  | case (node : Nat) (z : Int) (yes no : Script)
  | call (place : Nat)
  | cut (place : Nat)
  | ret
  | dead
deriving Repr

def Script.cost : Script → Nat
  | .top s | .out s | .drop s | .enter _ s | .leave s => s.cost + 1
  | .both s => s.cost + 2
  | .early c s => max (s.cost + 1) (c + 2)
  | .forkTop s t | .forkOut s t | .split _ s t | .case _ _ s t => max s.cost t.cost
  | .call _ | .ret => 2
  | .dead => 1
  | .cut _ => 0

def Script.of : Ir.Script → Script
  | .top s => .top (.of s)
  | .out s => .out (.of s)
  | .both s => .both (.of s)
  | .drop s => .drop (.of s)
  | .enter ps s => .enter ps (.of s)
  | .leave s => .leave (.of s)
  | .forkTop s t => .forkTop (.of s) (.of t)
  | .forkOut s t => .forkOut (.of s) (.of t)
  | .split j s t => .split j (.of s) (.of t)
  | .case j z s t => .case j z (.of s) (.of t)
  | .call k => .call k
  | .cut k => .cut k
  | .ret => .ret
  | .dead => .dead

structure Cert where
  homes : List FnId := []
  pick : List Nat := []
  places : Array (Place × Script)
deriving Repr

def Cert.of (c : Ir.Cert) : Cert := ⟨c.homes, c.pick, c.places.map fun p => (p.1, .of p.2)⟩

def Cert.cost (c : Cert) : Nat := (c.places.toList.map (·.2.cost)).foldr max 0

theorem cost_le {c : Cert} {p : Place × Script} (h : p ∈ c.places) : p.2.cost ≤ c.cost := by
  have key : ∀ (l : List Nat) (n : Nat), n ∈ l → n ≤ l.foldr max 0 := by
    intro l
    induction l with
    | nil => intro n h; cases h
    | cons a l ih =>
      intro n h
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih n h) (Nat.le_max_right _ _)
  exact key _ _ (List.mem_map.mpr ⟨p, by simpa using h, rfl⟩)

theorem bounded (g : Nat → Option Cert) (n : Nat) (h : ∀ f c, g f = some c → f < n) : ∃ N, ∀ f c, g f = some c → c.cost ≤ N := by
  induction n generalizing g with
  | zero => exact ⟨0, fun f c e => absurd (h f c e) (by omega)⟩
  | succ n ih =>
    obtain ⟨N, hN⟩ := ih (fun f => if f < n then g f else none) (fun f c e => by
      split at e
      · assumption
      · cases e)
    refine ⟨max N ((g n).elim 0 Cert.cost), fun f c e => ?_⟩
    by_cases hf : f < n
    · exact Nat.le_trans (hN f c (by simp [hf, e])) (Nat.le_max_left _ _)
    · have : f = n := by have := h f c e; omega
      subst this
      rw [e]
      exact Nat.le_max_right _ _

abbrev Search := Module → Module → FnId → Except Why Cert

def run (J : Court) (ps : Array Place) : Script → Cfg → Bool → Bool → Bool
  | .top s, x, _, o => match Arms.oneTop J x with | some y => run J ps s y true o | none => false
  | .out s, x, i, _ => match Arms.oneOut J x with | some y => run J ps s y i true | none => false
  | .both s, x, _, _ => match twoBoth J x with | some y => run J ps s y true true | none => false
  | .drop s, x, _, o => match oneDrop x with | some y => run J ps s y true o | none => false
  | .early c s, x, i, _ => match early J x c with | some y => run J ps s y i true | none => false
  | .forkTop s t, x, i, o => match splitTop J x with | some [y, z] => run J ps s y i o && run J ps t z i o | _ => false
  | .forkOut s t, x, i, o => match splitOut J x with | some [y, z] => run J ps s y i o && run J ps t z i o | _ => false
  | .split j s t, x, i, o => match teach J x j with | some (y, z) => run J ps s y i o && run J ps t z i o | none => false
  | .case j z s t, x, i, o => decide (j < x.tab.size) && run J ps s { x with tab := x.tab.test j z true } i o &&
      run J ps t { x with tab := x.tab.test j z false } i o
  | .call k, x, _, _ => match twoCall J x, ps[k]? with | some y, some d => fits J.aid J.A.tab d y | _, _ => false
  | .cut k, x, i, o => i && o && match ps[k]? with | some d => fits J.aid J.A.tab d x | none => false
  | .ret, x, _, _ => ends J x
  | .dead, x, _, _ => isDead x
  | .enter qs s, x, _, o => match oneEnter J x qs with | some y => run J ps s y true o | none => false
  | .leave s, x, _, o => match oneLeave J x with | some y => run J ps s y true o | none => false

variable {J : Court} {K : Duo} {ps : Array Place}

theorem run_good (H : Trial J K) (land : ∀ d ∈ ps, ∀ φ f fs g n m, d.Shows K φ f fs g → K.rel (f :: fs) g n m) :
    ∀ (s : Script) (x : Cfg) (i o : Bool), run J ps s x i o = true → Good K x s.cost i o
  | .top s, x, i, o, h => by
    simp only [run] at h
    split at h
    · rename_i y hy
      have ih := run_good H land s y true o h
      unfold Arms.oneTop at hy
      split at hy
      · rename_i a ha
        split at hy
        · rename_i sl; exact slotTop_good ha sl hy ih
        · exact Arms.soloTop_good H.fair ha hy ih
      · rename_i e he; exact goTop_good H.toFits he hy ih
      · cases hy
    · cases h
  | .out s, x, i, o, h => by
    simp only [run] at h
    split at h
    · rename_i y hy
      have ih := run_good H land s y i true h
      unfold Arms.oneOut at hy
      split at hy
      · rename_i a ha
        split at hy
        · rename_i sl; exact slotOut_good ha sl hy ih
        · exact Arms.soloOut_good H.fair ha hy ih
      · rename_i e he; exact goOut_good H.toFits he hy ih
      · cases hy
    · cases h
  | .both s, x, i, o, h => by
    simp only [run] at h
    split at h
    · rename_i y hy
      unfold twoBoth at hy
      split at hy
      · rename_i a b ha hb; exact stepBoth_good H.toFits ha hb hy (run_good H land s y true true h)
      · cases hy
    · cases h
  | .drop s, x, i, o, h => by
    simp only [run] at h
    split at h
    · rename_i y hy
      unfold oneDrop at hy
      split at hy
      · rename_i a ha; exact dropTop_good ha hy (run_good H land s y true o h)
      · cases hy
    · cases h
  | .early c s, x, i, o, h => by
    simp only [run] at h
    split at h
    · rename_i y hy; exact early_good H.fair hy (run_good H land s y i true h)
    · cases h
  | .forkTop s t, x, i, o, h => by
    simp only [run] at h
    split at h
    · rename_i y z hy
      simp only [Bool.and_eq_true] at h
      unfold splitTop at hy
      split at hy
      · refine forkTop_good H.toFits hy fun c hc => ?_
        rcases List.mem_cons.mp hc with rfl | hc
        · exact (run_good H land s _ i o h.1).at_least (Nat.le_max_left _ _)
        · rcases List.mem_cons.mp hc with rfl | hc
          · exact (run_good H land t _ i o h.2).at_least (Nat.le_max_right _ _)
          · cases hc
      · cases hy
    · cases h
  | .forkOut s t, x, i, o, h => by
    simp only [run] at h
    split at h
    · rename_i y z hy
      simp only [Bool.and_eq_true] at h
      unfold splitOut at hy
      split at hy
      · refine forkOut_good H.toFits hy fun c hc => ?_
        rcases List.mem_cons.mp hc with rfl | hc
        · exact (run_good H land s _ i o h.1).at_least (Nat.le_max_left _ _)
        · rcases List.mem_cons.mp hc with rfl | hc
          · exact (run_good H land t _ i o h.2).at_least (Nat.le_max_right _ _)
          · cases hc
      · cases hy
    · cases h
  | .split j s t, x, i, o, h => by
    simp only [run] at h
    split at h
    · rename_i y z hy
      rw [Bool.and_eq_true] at h
      exact teach_good H.fair hy ((run_good H land s y i o h.1).at_least (Nat.le_max_left _ _))
        ((run_good H land t z i o h.2).at_least (Nat.le_max_right _ _))
    · cases h
  | .case j z s t, x, i, o, h => by
    simp only [run, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have a := (run_good H land s _ i o h2).at_least (Nat.le_max_left s.cost t.cost)
    have b := (run_good H land t _ i o h3).at_least (Nat.le_max_right s.cost t.cost)
    intro φ f fs g n m sh
    refine Goal.fork (.bool (decide ((φ j).toInt = z))) (fun h => ?_) fun h => ?_
    · exact a φ f fs g n m (sh.moveTab (sh.fit.test h1 h) (fun _ _ => rfl) (Nat.le_refl _))
    · exact b φ f fs g n m (sh.moveTab (sh.fit.test h1 h) (fun _ _ => rfl) (Nat.le_refl _))
  | .call k, x, i, o, h => by
    simp only [run] at h
    split at h
    · rename_i y d hy hd
      unfold twoCall at hy
      split at hy
      · rename_i a b ha hb
        refine callBoth_good H.toHolds ha hb hy fun φ f fs g n m s => ?_
        obtain ⟨ψ, p⟩ := fits_shows H.good (H.a ▸ h) s
        exact land d (Array.mem_of_getElem? hd) ψ f fs g n m p
      · cases hy
    · cases h
  | .cut k, x, i, o, h => by
    simp only [run, Bool.and_eq_true] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    split at h
    · rename_i d hd
      intro φ f fs g n m s
      obtain ⟨ψ, p⟩ := fits_shows H.good (H.a ▸ h) s
      exact Goal.cut (land d (Array.mem_of_getElem? hd) ψ f fs g n m p)
    · cases h
  | .ret, x, i, o, h => by
    simp only [run, ends] at h
    split at h
    · rename_i a b ha hb
      simp only [Bool.and_eq_true, List.isEmpty_iff] at h
      exact retBoth_good H.toFits ha hb h.1 h.2
    · cases h
  | .dead, x, i, o, h => by
    simp only [run, isDead] at h
    split at h
    · rename_i ha; exact dead_good ha
    · cases h
  | .enter qs s, x, i, o, h => by
    simp only [run] at h
    split at h
    · rename_i y hy
      unfold oneEnter at hy
      split at hy
      · rename_i a ha; exact enterTop_good H.toFits ha hy (run_good H land s y true o h)
      · cases hy
    · cases h
  | .leave s, x, i, o, h => by
    simp only [run] at h
    split at h
    · rename_i y hy
      unfold oneLeave at hy
      split at hy
      · rename_i a ha; exact leaveTop_good H.toFits ha hy (run_good H land s y true o h)
      · cases hy
    · cases h

def judge (kit : Kit) (A B : Module) (f : FnId) (homes : List FnId) (soft : Bool) : Court :=
  ⟨⟨A, B, kit.rules, kit.forms, kit.sures, kit.depth, bodiesOf A (f :: homes), (· == ·)⟩, soft⟩

def verify (kit : Kit) (A B : Module) (f : FnId) (c : Cert) (soft : Bool := false) : Bool :=
  match A.body? f, B.body? f with
  | some x, some y =>
    match x[0]?, y[0]? with
    | some x0, some y0 =>
      let homeA := bodiesOf A (f :: c.homes)
      let homeB := bodiesOf B [f]
      let ps := c.places.map (·.1)
      match homeA[f]?, homeB[f]?, ps[0]? with
      | some hx, some hy, some d =>
        c.homes.all (A.opens f) && decide (A.sig f = B.sig f) && decide (x0.params.length = y0.params.length) && roomy (slotLays B.tab.types y0) &&
          sameLays c.pick (slotLays A.tab.types x0) (slotLays A.tab.types y0) &&
          d.fits (entryCfg A.tab f f hx hy x0 y0 c.pick) &&
          c.places.all fun p => match p.1.open_ homeA homeB with
            | some x => run (judge kit A B f c.homes soft) ps p.2 x false false
            | none => false
      | _, _, _ => false
    | _, _ => false
  | _, _ => false

structure Shown (kit : Kit) (A B : Module) (f : FnId) (c : Cert) (soft : Bool) : Prop where
  opens : ∀ q ∈ c.homes, A.opens f q = true
  run : ∀ p ∈ c.places, ∃ x, p.1.open_ (bodiesOf A (f :: c.homes)) (bodiesOf B [f]) = some x ∧
    run (judge kit A B f c.homes soft) (c.places.map (·.1)) p.2 x false false = true
  start : ∃ x y x0 y0 hx hy d, A.body? f = some x ∧ B.body? f = some y ∧ A.sig f = B.sig f ∧ x[0]? = some x0 ∧ y[0]? = some y0 ∧
    hx.Of A f ∧ hy.Of B f ∧ (c.places.map (·.1))[0]? = some d ∧ x0.params.length = y0.params.length ∧
    roomy (slotLays B.tab.types y0) = true ∧ sameLays c.pick (slotLays A.tab.types x0) (slotLays A.tab.types y0) = true ∧
    d.fits (entryCfg A.tab f f hx hy x0 y0 c.pick) = true

theorem shown {kit : Kit} {A B : Module} {f : FnId} {c : Cert} {soft : Bool} (h : verify kit A B f c soft = true) :
    Shown kit A B f c soft := by
  unfold verify at h
  split at h
  · rename_i x y hx hy
    split at h
    · rename_i x0 y0 hx0 hy0
      dsimp only at h
      split at h
      · rename_i u v d hu hv hd
        simp only [Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true_iff_forall_mem] at h
        obtain ⟨⟨⟨⟨⟨⟨h5, h0⟩, h1⟩, room⟩, h2⟩, h3⟩, h4⟩ := h
        refine ⟨fun q hq => List.all_eq_true.mp h5 q hq, fun p hp => ?_, x, y, x0, y0, u, v, d, hx, hy, h0, hx0, hy0, bodiesOf_ok _ _ _ _ hu, bodiesOf_ok _ _ _ _ hv,
          hd, h1, room, h2, h3⟩
        have := h4 p hp
        split at this
        · rename_i x hx; exact ⟨x, hx, this⟩
        · cases this
      · cases h
    · cases h
  · cases h

inductive Settled (kit : Kit) (A B : Module) (cert : FnId → Option Cert) (softs : FnId → Bool) (f : FnId) : Prop
  | gone : A.fn? f = none → Settled kit A B cert softs f
  | same : A.head? f = B.head? f → A.body? f = B.body? f → Settled kit A B cert softs f
  | shown {c : Cert} : cert f = some c → verify kit A B f c (softs f) = true → Settled kit A B cert softs f

def rel (kit : Kit) (A B : Module) (cert : FnId → Option Cert) (softs : FnId → Bool) (W : World) (fs : List Frame) (g : Frame) (_ _ : Mem) : Prop :=
  ∃ a c, cert a = some c ∧ verify kit A B a c (softs a) = true ∧
    ∃ d ∈ c.places.map (·.1), ∃ φ f fs', fs = f :: fs' ∧ d.Shows (bare W A B) φ f fs' g

def pass (kit : Kit) (A B : Module) (cert : FnId → Option Cert) (softs : FnId → Bool) (W : World) : Pass :=
  ⟨W, A, B, fun a b => a = b, rel kit A B cert softs W⟩

structure Whole (kit : Kit) (A B : Module) (cert : FnId → Option Cert) (softs : FnId → Bool) (W : World) : Prop where
  fineA : Fine W A
  fineB : Fine W B
  tab : A.tab = B.tab
  settled : ∀ f, Settled kit A B cert softs f
  exact : ∀ f, softs f = true → W.toFixed.Exact A.tab.types
  bound : ∃ N, ∀ f c, cert f = some c → c.cost ≤ N

variable {kit : Kit} {A B : Module} {cert : FnId → Option Cert} {softs : FnId → Bool} {W : World}

theorem pairOf (H : Whole kit A B cert softs W) (a : FnId) : (pass kit A B cert softs W).Pair a a := by
  cases H.settled a with
  | gone h => exact .gone h
  | same h2 h3 =>
    cases ha : A.fn? a with
    | none => exact .gone ha
    | some x =>
      cases hb : B.fn? a with
      | none => simp only [Module.head?, ha, hb] at h2; cases h2
      | some y =>
        rw [Scheme.body_none ha, Scheme.body_none hb] at h3
        cases hx : x.body with
        | none => exact .outside rfl ha hx hb (h3 ▸ hx)
        | some bs =>
          exact .same rfl ((Scheme.body_none ha).trans hx) ((Scheme.body_none hb).trans (h3 ▸ hx)) (fun _ _ _ _ _ _ _ _ => rfl) (by
            show Option.map _ (A.head? a) = Option.map _ (B.head? a); rw [h2])
  | shown h1 h2 =>
    rename_i c
    obtain ⟨x, y, x0, y0, hx, hy, d, s1, s2, sig, s3, s4, s5, s6, s7, s8, _, s9, s10⟩ := (shown h2).start
    refine .changed s1 s2 sig (Enters.of_pick (x := x0) (y := y0) (ps := c.pick) ?_ ?_ s8 ?_ fun as d1 d2 rs n m r1 r2 _ => ?_)
    · show A.block? a 0 = _
      simp only [Module.block?, s1, Option.bind_some, s3]
    · show B.block? a 0 = _
      simp only [Module.block?, s2, Option.bind_some, s4]
    · show sameLays c.pick (slotLays A.tab.types x0) (slotLays B.tab.types y0) = true
      rw [← H.tab]; exact s9
    · refine .inr ⟨a, c, h1, h2, d, Array.mem_of_getElem? s7, ?_⟩
      have r1 : Placeds (slotLays A.tab.types y0) rs := by rw [H.tab]; exact r1
      have e := entryCfg_shows (K := bare W A B) (d := d1) (e := d2) s5 s6 s8 s9 r1 r2
      obtain ⟨ψ, q⟩ := Place.fits_shows s10 e
      exact ⟨ψ, _, _, rfl, q⟩

theorem passOk (H : Whole kit A B cert softs W) : (pass kit A B cert softs W).Ok where
  sane := ⟨H.fineA, H.fineB, H.tab⟩
  dyn _ _ _ := rfl
  boot _ _ := rfl
  pair a b h := by
    have h : a = b := h
    subst h; exact pairOf H a
  walk := by
    obtain ⟨N, hN⟩ := H.bound
    refine ⟨N, fun fs g n m h => ?_⟩
    obtain ⟨a, c, h2, h3, d, hd, φ, f, fs', rfl, h4⟩ := h
    obtain ⟨p, hp, rfl⟩ := Array.mem_map.mp hd
    obtain ⟨x, hx, run⟩ := (shown h3).run p hp
    have link : ∀ q, (pass kit A B cert softs W).duo.Link q q := fun q => Pass.link H.tab (pairOf H q)
    have holds : Trial (judge kit A B a c.homes (softs a)) (pass kit A B cert softs W).duo :=
      ⟨⟨⟨rfl, rfl, ⟨H.fineA, H.fineB, H.tab⟩, bodiesOf_ok A (a :: c.homes)⟩, fun q r h => eq_of_beq h ▸ link q, fun _ q _ => link q, fun q _ => link q⟩, H.exact a⟩
    have good := run_good holds (ps := c.places.map (·.1)) (fun d hd φ f fs g n m sh =>
      .inr ⟨a, c, h2, h3, d, hd, φ, f, fs, rfl, Place.Shows.other (K := (pass kit A B cert softs W).duo) (L := bare W A B) rfl rfl rfl sh⟩)
      p.2 x false false run
    have sh := Place.open_shows (K := (pass kit A B cert softs W).duo) (bodiesOf_ok A (a :: c.homes)) (bodiesOf_ok B [a])
      (Place.Shows.other (K := bare W A B) (L := (pass kit A B cert softs W).duo) rfl rfl rfl h4) hx
    exact (good φ f fs' g n m sh).at_least (Nat.le_trans (cost_le hp) (hN a c h2))

theorem starts (H : Whole kit A B cert softs W) {f : FnId} {as : List Val} (ha : ArgsOk A f as) (hs : A.Starts f as) : B.Starts f as := by
  obtain ⟨c, hc⟩ := hs
  obtain ⟨b, h1, h2, h3⟩ := start_iff.mp hc
  cases H.settled f with
  | gone h =>
    obtain ⟨_, e, _⟩ := ha
    simp only [Module.head?, h, Option.map_none] at e
    cases e
  | same _ e =>
    refine ⟨c, start_iff.mpr ⟨b, ?_, h2, H.tab ▸ h3⟩⟩
    simpa only [Module.block?, e] using h1
  | shown _ h5 =>
    obtain ⟨x, y, x0, y0, _, _, _, s1, s2, _, s3, s4, _, _, _, s8, room, _⟩ := (shown h5).start
    simp only [Module.block?, s1, Option.bind_some, s3] at h1
    cases h1
    exact Starts.of_roomy (b := y0) (by simp only [Module.block?, s2, Option.bind_some, s4]) (by omega) room

theorem refines (H : Whole kit A B cert softs W) (head : ∀ f h, A.head? f = some h → B.head? f = some h) : Refines W A B :=
  Pass.refinesOn (passOk H) (fun _ _ => rfl) (fun f h _ => head f h) fun _ _ _ ha hs => starts H ha hs

def checkWith (kit : Kit) (search : Search) (soft : Bool := false) : Check := fun A B f =>
  if (A.fn? f).isNone then onlyOut B f else
    match search A B f with
    | .ok c => if verify kit A B f c soft then .ok () else .error (.search 0 "the certificate that was found does not pass")
    | .error e => .error e

theorem checkWith_shown {kit : Kit} {search : Search} {soft : Bool} {A B : Module} {f : FnId}
    (h : checkWith kit search soft A B f = .ok ()) :
    A.fn? f = none ∨ (A.fn? f).isSome = true ∧ ∃ c, (search A B f).toOption = some c ∧ verify kit A B f c soft = true := by
  unfold checkWith at h
  split at h
  · rename_i hn; exact .inl (by simpa using hn)
  · rename_i hn
    split at h
    · rename_i c hc
      split at h
      · rename_i hv
        refine .inr ⟨?_, c, by rw [hc]; rfl, hv⟩
        cases e : A.fn? f <;> simp_all
      · cases h
    · cases h

def eitherWith (kit : Kit) (worth : Module → FnId → Bool) (first second : Search) : Check := fun A B f =>
  match checkWith kit first false A B f with
  | .ok () => .ok ()
  | .error w => if worth A f then checkWith kit second true A B f else .error w

def firstFits (kit : Kit) (first : Search) (A B : Module) (f : FnId) : Bool :=
  match checkWith kit first false A B f with | .ok () => true | .error _ => false

theorem sound_of (kit : Kit) {W : World} {A B : Module} {chk : Check} (cert : FnId → Option Cert) (softs : FnId → Bool)
    (E : ∀ f, softs f = true → W.toFixed.Exact A.tab.types) (hA : Fine W A) (hB : Fine W B) (h : Pairwise chk A B)
    (shows : ∀ f, chk A B f = .ok () → A.fn? f = none ∨ (A.fn? f).isSome = true ∧ ∃ c, cert f = some c ∧ verify kit A B f c (softs f) = true)
    (small : ∀ f c, cert f = some c → (A.fn? f).isSome = true) : Refines W A B := by
  obtain ⟨tab, _, all⟩ := h
  have H : Whole kit A B cert softs W := by
    refine ⟨hA, hB, tab, fun a => ?_, E, ?_⟩
    · rcases all a with ⟨h1, h2⟩ | ⟨_, h2⟩
      · exact .same h1 h2
      · rcases shows a h2 with h | ⟨_, c, h3, h4⟩
        · exact .gone h
        · exact .shown h3 h4
    · exact bounded _ A.fns.size fun f c e => by
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (small f c e); exact fn_small hx
  refine refines H fun f h hh => ?_
  rcases all f with ⟨h1, _⟩ | ⟨h1 | h1, _⟩
  · exact h1 ▸ hh
  · change A.head? f = some h at hh; rw [h1] at hh; cases hh
  · exact h1 ▸ hh

theorem checkWith_sound (kit : Kit) (search : Search) {W : World} {A B : Module} (hA : Fine W A) (hB : Fine W B)
    (h : Pairwise (checkWith kit search) A B) : Refines W A B :=
  sound_of kit (fun f => if (A.fn? f).isSome then (search A B f).toOption else none) (fun _ => false) (fun _ e => by cases e) hA hB h
    (fun f hf => (checkWith_shown hf).imp id fun ⟨h1, c, h2, h3⟩ => ⟨h1, c, by rw [ite_eq_left h1, h2], h3⟩)
    fun f c e => by
      split at e
      · assumption
      · cases e

theorem eitherWith_sound (kit : Kit) (worth : Module → FnId → Bool) (first second : Search) {W : World} {A B : Module} (E : Exact W A) (hA : Fine W A) (hB : Fine W B)
    (h : Pairwise (eitherWith kit worth first second) A B) : Refines W A B :=
  sound_of kit (fun f => if (A.fn? f).isSome then ((if firstFits kit first A B f then first else second) A B f).toOption else none)
    (fun f => !firstFits kit first A B f) (fun _ _ => E) hA hB h
    (fun f hf => by
      unfold eitherWith at hf
      split at hf
      · rename_i hk
        have e : firstFits kit first A B f = true := by unfold firstFits; rw [hk]
        rw [e]
        exact (checkWith_shown hk).imp id fun ⟨h1, c, h2, h3⟩ => ⟨h1, c, by rw [ite_eq_left h1, ite_eq_left rfl, h2], h3⟩
      · rename_i w hk
        have e : firstFits kit first A B f = false := by unfold firstFits; rw [hk]
        rw [e]
        split at hf
        · exact (checkWith_shown hf).imp id fun ⟨h1, c, h2, h3⟩ => ⟨h1, c, by rw [ite_eq_left h1, ite_eq_right (by simp), h2], h3⟩
        · cases hf)
    fun f c e => by
      split at e
      · assumption
      · cases e

end Ir.Loops
