import IrKit.Land
import IrKit.Homes
set_option autoImplicit false

namespace Ir

open Tab Duo

inductive Script
  | top (s : Script)
  | out (s : Script)
  | both (s : Script)
  | drop (s : Script)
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

namespace Script

def cost : Script → Nat
  | .top s | .out s | .drop s | .enter _ s | .leave s => s.cost + 1
  | .both s => s.cost + 2
  | .forkTop s t | .forkOut s t | .split _ s t | .case _ _ s t => max s.cost t.cost
  | .call _ | .ret => 2
  | .dead => 1
  | .cut _ => 0

end Script

def oneTop (J : Judge) (x : Cfg) : Option Cfg :=
  match x.top.code with
  | some (.inl a) => if a.op = .slot then slotTop x a else soloTop J x a
  | some (.inr e) => goTop J x e
  | none => none

def oneOut (J : Judge) (x : Cfg) : Option Cfg :=
  match x.out.code with
  | some (.inl a) => if a.op = .slot then slotOut x a else soloOut J x a
  | some (.inr e) => goOut J x e
  | none => none

def twoBoth (J : Judge) (x : Cfg) : Option Cfg :=
  match x.top.code, x.out.code with
  | some (.inl a), some (.inl b) => stepBoth J x a b
  | _, _ => none

def oneDrop (x : Cfg) : Option Cfg := match x.top.code with | some (.inl a) => dropTop x a | _ => none

def oneEnter (J : Judge) (x : Cfg) (ps : List Nat) : Option Cfg :=
  match x.top.code with | some (.inl a) => enterTop J x a ps | _ => none

def oneLeave (J : Judge) (x : Cfg) : Option Cfg :=
  match x.top.code with | some (.inr (.ret a)) => leaveTop J x a | _ => none

def splitTop (J : Judge) (x : Cfg) : Option (List Cfg) := match x.top.code with | some (.inr e) => forkTop J x e | _ => none
def splitOut (J : Judge) (x : Cfg) : Option (List Cfg) := match x.out.code with | some (.inr e) => forkOut J x e | _ => none

def twoCall (J : Judge) (x : Cfg) : Option Cfg :=
  match x.top.code, x.out.code with
  | some (.inl a), some (.inl b) => callBoth J x a b
  | _, _ => none

def ends (J : Judge) (x : Cfg) : Bool :=
  match x.top.code, x.out.code with
  | some (.inr (.ret a)), some (.inr (.ret b)) => x.low.isEmpty && retBoth J.A.tab x a b
  | _, _ => false

def isDead (x : Cfg) : Bool := match x.top.code with | some (.inr .unreachable) => true | _ => false

def Script.run (J : Judge) (ps : Array Place) : Script → Cfg → Bool → Bool → Bool
  | .top s, x, _, o => match oneTop J x with | some y => s.run J ps y true o | none => false
  | .out s, x, i, _ => match oneOut J x with | some y => s.run J ps y i true | none => false
  | .both s, x, _, _ => match twoBoth J x with | some y => s.run J ps y true true | none => false
  | .drop s, x, _, o => match oneDrop x with | some y => s.run J ps y true o | none => false
  | .enter qs s, x, _, o => match oneEnter J x qs with | some y => s.run J ps y true o | none => false
  | .leave s, x, _, o => match oneLeave J x with | some y => s.run J ps y true o | none => false
  | .forkTop s t, x, i, o => match splitTop J x with | some [y, z] => s.run J ps y i o && t.run J ps z i o | _ => false
  | .forkOut s t, x, i, o => match splitOut J x with | some [y, z] => s.run J ps y i o && t.run J ps z i o | _ => false
  | .split j s t, x, i, o => decide (j < x.tab.size) && s.run J ps { x with tab := x.tab.know j true } i o &&
      t.run J ps { x with tab := x.tab.know j false } i o
  | .case j z s t, x, i, o => decide (j < x.tab.size) && s.run J ps { x with tab := x.tab.test j z true } i o &&
      t.run J ps { x with tab := x.tab.test j z false } i o
  | .call k, x, _, _ => match twoCall J x, ps[k]? with | some y, some d => d.fits y | _, _ => false
  | .cut k, x, i, o => i && o && match ps[k]? with | some d => d.fits x | none => false
  | .ret, x, _, _ => ends J x
  | .dead, x, _, _ => isDead x

variable {J : Judge} {K : Duo} {ps : Array Place}

theorem run_good (H : Holds J K) (land : ∀ d ∈ ps, ∀ φ f fs g n m, d.Shows K φ f fs g → K.rel (f :: fs) g n m) :
    ∀ (s : Script) (x : Cfg) (i o : Bool), s.run J ps x i o = true → Good K x s.cost i o
  | .top s, x, i, o, h => by
    simp only [Script.run] at h
    split at h
    · rename_i y hy
      have ih := run_good H land s y true o h
      unfold oneTop at hy
      split at hy
      · rename_i a ha
        split at hy
        · rename_i sl; exact slotTop_good ha sl hy ih
        · exact soloTop_good H.toFits ha hy ih
      · rename_i e he; exact goTop_good H.toFits he hy ih
      · cases hy
    · cases h
  | .out s, x, i, o, h => by
    simp only [Script.run] at h
    split at h
    · rename_i y hy
      have ih := run_good H land s y i true h
      unfold oneOut at hy
      split at hy
      · rename_i a ha
        split at hy
        · rename_i sl; exact slotOut_good ha sl hy ih
        · exact soloOut_good H.toFits ha hy ih
      · rename_i e he; exact goOut_good H.toFits he hy ih
      · cases hy
    · cases h
  | .both s, x, i, o, h => by
    simp only [Script.run] at h
    split at h
    · rename_i y hy
      unfold twoBoth at hy
      split at hy
      · rename_i a b ha hb; exact stepBoth_good H.toFits ha hb hy (run_good H land s y true true h)
      · cases hy
    · cases h
  | .drop s, x, i, o, h => by
    simp only [Script.run] at h
    split at h
    · rename_i y hy
      unfold oneDrop at hy
      split at hy
      · rename_i a ha; exact dropTop_good ha hy (run_good H land s y true o h)
      · cases hy
    · cases h
  | .enter qs s, x, i, o, h => by
    simp only [Script.run] at h
    split at h
    · rename_i y hy
      unfold oneEnter at hy
      split at hy
      · rename_i a ha; exact enterTop_good H.toFits ha hy (run_good H land s y true o h)
      · cases hy
    · cases h
  | .leave s, x, i, o, h => by
    simp only [Script.run] at h
    split at h
    · rename_i y hy
      unfold oneLeave at hy
      split at hy
      · rename_i a ha; exact leaveTop_good H.toFits ha hy (run_good H land s y true o h)
      · cases hy
    · cases h
  | .forkTop s t, x, i, o, h => by
    simp only [Script.run] at h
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
    simp only [Script.run] at h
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
    simp only [Script.run, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have a := (run_good H land s _ i o h2).at_least (Nat.le_max_left s.cost t.cost)
    have b := (run_good H land t _ i o h3).at_least (Nat.le_max_right s.cost t.cost)
    intro φ f fs g n m sh
    refine Goal.fork (φ j) (fun h => ?_) fun h => ?_
    · exact a φ f fs g n m (sh.moveTab (sh.fit.know h1 h) (fun _ _ => rfl) (Nat.le_refl _))
    · exact b φ f fs g n m (sh.moveTab (sh.fit.know h1 h) (fun _ _ => rfl) (Nat.le_refl _))
  | .case j z s t, x, i, o, h => by
    simp only [Script.run, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have a := (run_good H land s _ i o h2).at_least (Nat.le_max_left s.cost t.cost)
    have b := (run_good H land t _ i o h3).at_least (Nat.le_max_right s.cost t.cost)
    intro φ f fs g n m sh
    refine Goal.fork (.bool (decide ((φ j).toInt = z))) (fun h => ?_) fun h => ?_
    · exact a φ f fs g n m (sh.moveTab (sh.fit.test h1 h) (fun _ _ => rfl) (Nat.le_refl _))
    · exact b φ f fs g n m (sh.moveTab (sh.fit.test h1 h) (fun _ _ => rfl) (Nat.le_refl _))
  | .call k, x, i, o, h => by
    simp only [Script.run] at h
    split at h
    · rename_i y d hy hd
      unfold twoCall at hy
      split at hy
      · rename_i a b ha hb
        refine callBoth_good H ha hb hy fun φ f fs g n m s => ?_
        obtain ⟨ψ, p⟩ := Place.fits_shows h s
        exact land d (Array.mem_of_getElem? hd) ψ f fs g n m p
      · cases hy
    · cases h
  | .cut k, x, i, o, h => by
    simp only [Script.run, Bool.and_eq_true] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    split at h
    · rename_i d hd
      intro φ f fs g n m s
      obtain ⟨ψ, p⟩ := Place.fits_shows h s
      exact Goal.cut (land d (Array.mem_of_getElem? hd) ψ f fs g n m p)
    · cases h
  | .ret, x, i, o, h => by
    simp only [Script.run, ends] at h
    split at h
    · rename_i a b ha hb
      simp only [Bool.and_eq_true, List.isEmpty_iff] at h
      exact retBoth_good H.toFits ha hb h.1 h.2
    · cases h
  | .dead, x, i, o, h => by
    simp only [Script.run, isDead] at h
    split at h
    · rename_i ha; exact dead_good ha
    · cases h

structure Cert where
  homes : List FnId := []
  pick : List Nat := []
  places : Array (Place × Script)
deriving Repr

def Cert.cost (c : Cert) : Nat := (c.places.toList.map (·.2.cost)).foldr max 0

def bodiesOf (M : Module) (fs : List FnId) : Std.TreeMap Nat Home :=
  mapOf (fs.filterMap fun f => (M.body? f).map fun b => (f, ⟨b, typeMap b⟩))

theorem bodiesOf_ok (M : Module) (fs : List FnId) : HomesOf M (bodiesOf M fs) := by
  intro f h e
  have := mapOf_mem e
  simp only [List.mem_filterMap, Option.map_eq_some_iff] at this
  obtain ⟨g, _, b, hb, e⟩ := this
  cases e
  exact ⟨hb, rfl⟩

def freeNames (n : Nat) : List Tm := (List.range n).map .name

def entryCfg (T : Tables) (a b : FnId) (hx hy : Home) (x y : Block) (pick : List Nat) : Cfg where
  tab := ⟨(freeNames x.params.length).toArray, ∅, ∅, ∅, ∅⟩
  top := ⟨a, hx.body, hx.tys, 0, 0, bindTm x.params (freeNames x.params.length) ∅, pick, .none⟩
  low := []
  out := ⟨b, hy.body, hy.tys, 0, 0, bindTm y.params (freeNames x.params.length) ∅, [], .none⟩
  slots := ∅
  lays := slotLays T.types y

theorem freeNames_uptos {n k : Nat} (h : n ≤ k) : Tm.uptos k (freeNames n) = true :=
  uptos_iff.mpr fun a ha => by
    simp only [freeNames, List.mem_map, List.mem_range] at ha
    obtain ⟨i, hi, rfl⟩ := ha
    exact decide_eq_true (Nat.lt_of_lt_of_le hi h)

theorem freeNames_evals {F : Fixed} {T : Tables} {as : List Val} {n : Nat} (h : n ≤ as.length) :
    Tm.evals F T (fun i => as.getD i (.int 0)) (freeNames n) = as.take n := by
  rw [Tm.evals_map]
  apply List.ext_getElem?
  intro i
  simp only [freeNames, List.map_map, List.getElem?_map, List.getElem?_take]
  by_cases hi : i < n
  · rw [List.getElem?_range hi, ite_eq_left hi, List.getElem?_eq_getElem (by omega)]
    simp only [Option.map_some, Function.comp_apply, Tm.eval, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by omega)]; rfl
  · rw [ite_eq_right hi, List.getElem?_eq_none (by simpa using hi)]; rfl

theorem bind_take : ∀ (ps : List (Vid × Ty)) (as : List Val) (e : Env), bind ps (as.take ps.length) e = bind ps as e
  | [], as, e => by simp [bind]
  | p :: ps, [], e => by simp [bind]
  | p :: ps, a :: as, e => by
    have := bind_take ps as (e.insert p.1 a)
    simpa [bind] using this

theorem entryCfg_shows {a b : FnId} {hx hy : Home} {x y : Block} {pick : List Nat} {as : List Val} {d e : Dest} {rs : List Region}
    (h1 : hx.Of K.A a) (h2 : hy.Of K.B b) (hp : x.params.length = y.params.length)
    (hs : sameLays pick (slotLays K.A.tab.types x) (slotLays K.A.tab.types y) = true) (hl : Placeds (slotLays K.A.tab.types y) rs)
    (ha : x.params.length ≤ as.length) :
    Shows K (entryCfg K.A.tab a b hx hy x y pick) (fun i => as.getD i (.int 0))
      ⟨a, 0, 0, bind x.params as ∅, pickSlots pick rs, d⟩ [] ⟨b, 0, 0, bind y.params as ∅, rs, e⟩ := by
  obtain ⟨p1, p2, p3⟩ := pick_placed hs hl
  have sz : (entryCfg K.A.tab a b hx hy x y pick).tab.size = x.params.length := by simp [entryCfg, Tab.size, freeNames]
  have env := fun ps => bindTm_spec (n := x.params.length) (F := K.W.toFixed) (T := K.A.tab) ps (freeNames x.params.length) (σ := ∅)
    (e := ∅) (φ := fun i => as.getD i (.int 0)) (freeNames_uptos (Nat.le_refl _)) (by simp)
  rw [freeNames_evals ha] at env
  refine ⟨⟨fun i t h => ?_, fun i t h => ?_, fun i b h => ?_, fun i b h => ?_, fun i b h => ?_⟩, ⟨rfl, rfl, rfl, h1.1, h1.2, ?_⟩, rfl,
    fun h => absurd rfl h, .nil, ⟨rfl, rfl, rfl, h2.1, h2.2, ?_⟩, fun k t h => ?_, hl, ?_, fun i hi => ?_⟩
  · simp only [entryCfg, freeNames, List.getElem?_toArray, List.getElem?_map, Option.map_eq_some_iff] at h
    obtain ⟨j, hj, rfl⟩ := h
    obtain ⟨u, v⟩ := List.getElem?_eq_some_iff.mp hj
    simp only [List.getElem_range] at v
    subst v
    simp [Tm.upto]
  · simp only [entryCfg, freeNames, List.getElem?_toArray, List.getElem?_map, Option.map_eq_some_iff] at h
    obtain ⟨j, hj, rfl⟩ := h
    obtain ⟨u, v⟩ := List.getElem?_eq_some_iff.mp hj
    simp only [List.getElem_range] at v
    subst v
    rfl
  · simp [entryCfg] at h
  · simp [entryCfg] at h
  · simp [entryCfg] at h
  · rw [sz]
    have := env x.params
    rwa [bind_take] at this
  · rw [sz]
    have := env y.params
    rwa [hp, bind_take, ← hp] at this
  · simp [entryCfg] at h
  · simpa [Cfg.picks, entryCfg] using p3
  · have : i ∈ pick := by simpa [Cfg.picks, entryCfg] using hi
    show i < (slotLays K.A.tab.types y).length
    rw [hl.get.1]; exact p2 i this

structure Kit where
  rules : List Rule := baseRules
  forms : List Form := baseForms
  sures : List Sure := baseSures
  depth : Nat := 2
  pairs : FnId → FnId → Bool := (· == ·)

def verify (kit : Kit) (A B : Module) (a b : FnId) (c : Cert) : Bool :=
  match A.body? a, B.body? b with
  | some x, some y =>
    match x[0]?, y[0]? with
    | some x0, some y0 =>
      let homeA := bodiesOf A (a :: c.homes)
      let homeB := bodiesOf B [b]
      let J : Judge := ⟨A, B, kit.rules, kit.forms, kit.sures, kit.depth, homeA, kit.pairs⟩
      let ps := c.places.map (·.1)
      match homeA[a]?, homeB[b]?, ps[0]? with
      | some hx, some hy, some d =>
        c.homes.all (A.opens a) && decide (A.sig a = B.sig b) && decide (x0.params.length = y0.params.length) && roomy (slotLays B.tab.types y0) && sameLays c.pick (slotLays A.tab.types x0) (slotLays A.tab.types y0) &&
          d.fits (entryCfg A.tab a b hx hy x0 y0 c.pick) &&
          c.places.all fun p => match p.1.open_ homeA homeB with | some x => p.2.run J ps x false false | none => false
      | _, _, _ => false
    | _, _ => false
  | _, _ => false

end Ir
