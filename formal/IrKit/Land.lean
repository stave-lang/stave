import IrKit.Both
set_option autoImplicit false

namespace Ir

open Tab Duo

mutual
def Tm.sub (σ : Nat → Tm) : Tm → Tm
  | .name v => σ v
  | .app op ty tys as => .app op ty tys (Tm.subs σ as)
  | .elem b i s => .elem (b.sub σ) (i.sub σ) s
  | .off b n => .off (b.sub σ) n
  | t => t
def Tm.subs (σ : Nat → Tm) : List Tm → List Tm
  | [] => []
  | a :: as => a.sub σ :: Tm.subs σ as
end

def under (F : Fixed) (T : Tables) (φ : Nat → Val) (σ : Nat → Tm) : Nat → Val := fun i => (σ i).eval F T φ

mutual
theorem Tm.sub_eval {F : Fixed} {T : Tables} {φ : Nat → Val} {σ : Nat → Tm} :
    ∀ t : Tm, (t.sub σ).eval F T φ = t.eval F T (under F T φ σ)
  | .name _ | .int _ | .bool _ | .word _ | .cst _ => rfl
  | .app _ _ _ as => by simp only [Tm.sub, Tm.eval, Tm.subs_eval as]
  | .elem b i _ => by simp only [Tm.sub, Tm.eval, Tm.sub_eval b, Tm.sub_eval i]
  | .off b _ => by simp only [Tm.sub, Tm.eval, Tm.sub_eval b]
theorem Tm.subs_eval {F : Fixed} {T : Tables} {φ : Nat → Val} {σ : Nat → Tm} :
    ∀ as : List Tm, Tm.evals F T φ (Tm.subs σ as) = Tm.evals F T (under F T φ σ) as
  | [] => rfl
  | a :: as => by simp only [Tm.subs, Tm.evals, Tm.sub_eval a, Tm.subs_eval as]
end

def mapOf {α : Type} (l : List (Nat × α)) : Std.TreeMap Nat α := l.foldr (fun p m => m.insert p.1 p.2) ∅

theorem mapOf_mem {α : Type} {l : List (Nat × α)} {k : Nat} {v : α} (h : (mapOf l)[k]? = some v) : (k, v) ∈ l := by
  induction l with
  | nil => simp [mapOf] at h
  | cons p l ih =>
    simp only [mapOf, List.foldr_cons, Std.TreeMap.getElem?_insert] at h
    split at h
    · rename_i e; cases Nat.compare_eq_eq.mp e; cases h; exact .head _
    · exact .tail _ (ih h)

structure Spot where
  fn : FnId
  blk : Bid := 0
  pos : Nat := 0
  env : List (Vid × Tm) := []
  pick : List Nat := []
  dest : Dest := .none
deriving DecidableEq, Repr

structure Place where
  nodes : Array Tm := #[]
  passed : List Nat := []
  truth : List (Nat × Bool) := []
  top : Spot
  low : List Spot := []
  out : Spot
  slots : List (Nat × Tm) := []
  lays : List Lay := []
deriving Repr

def indexOf (nodes : Array Tm) : Std.TreeMap Nat (List Nat) :=
  nodes.toList.zipIdx.foldl (fun m p => m.insert p.1.key (p.2 :: m.getD p.1.key [])) ∅

def Place.tab (d : Place) : Tab := ⟨d.nodes, indexOf d.nodes, mapOf (d.passed.map (·, true)), mapOf d.truth, ∅⟩

structure Spot.Is (s : Spot) (h : Half) : Prop where
  fn : h.fn = s.fn
  blk : h.blk = s.blk
  pos : h.pos = s.pos
  env : h.env = mapOf s.env
  pick : h.pick = s.pick
  dest : h.dest = s.dest

inductive Spots : List Spot → List Half → Prop
  | nil : Spots [] []
  | cons {s h ss hs} : s.Is h → Spots ss hs → Spots (s :: ss) (h :: hs)

structure Place.Is (d : Place) (x : Cfg) : Prop where
  tab : x.tab = d.tab
  top : d.top.Is x.top
  low : Spots d.low x.low
  out : d.out.Is x.out
  slots : x.slots = mapOf d.slots
  lays : x.lays = d.lays

def Place.Shows (K : Duo) (d : Place) (φ : Nat → Val) (f : Frame) (fs : List Frame) (g : Frame) : Prop :=
  ∃ x, d.Is x ∧ Ir.Shows K x φ f fs g

def Spot.half (s : Spot) (h : Home) : Half := ⟨s.fn, h.body, h.tys, s.blk, s.pos, mapOf s.env, s.pick, s.dest⟩

def Spot.open_ (home : Std.TreeMap Nat Home) (s : Spot) : Option Half := (home[s.fn]?).map s.half

def openAll (home : Std.TreeMap Nat Home) : List Spot → Option (List Half)
  | [] => some []
  | s :: ss => match s.open_ home, openAll home ss with | some h, some hs => some (h :: hs) | _, _ => none

def Place.open_ (homeA homeB : Std.TreeMap Nat Home) (d : Place) : Option Cfg :=
  match d.top.open_ homeA, openAll homeA d.low, d.out.open_ homeB with
  | some t, some l, some o => some ⟨d.tab, t, l, o, mapOf d.slots, d.lays⟩
  | _, _, _ => none

variable {K : Duo} {x y : Cfg} {d : Place} {φ : Nat → Val} {f g : Frame} {fs : List Frame}

def HomesOf (M : Module) (home : Std.TreeMap Nat Home) : Prop := ∀ (f : FnId) (h : Home), home[f]? = some h → h.Of M f

theorem Spot.half_unique {F : Fixed} {T : Tables} {M : Module} {n : Nat} {s : Spot} {h h' : Half}
    {home : Std.TreeMap Nat Home} (hh : HomesOf M home) (i : s.Is h) (o : HalfOk F T M n φ h f) (e : s.open_ home = some h') :
    h' = h := by
  simp only [Spot.open_, Option.map_eq_some_iff] at e
  obtain ⟨w, hw, rfl⟩ := e
  obtain ⟨b1, b2⟩ := hh _ _ hw
  obtain ⟨fn, body, tys, blk, pos, env, pick, dest⟩ := h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := i
  have o1 := o.body
  have o2 := o.tys
  dsimp only at o1 o2 b1 b2
  rw [b1] at o1
  cases o1
  simp only [Spot.half, o2, b2]

theorem openAll_unique {F : Fixed} {T : Tables} {M : Module} {n : Nat} {home : Std.TreeMap Nat Home} (hh : HomesOf M home)
    {rs : List Region} : ∀ {ss : List Spot} {hs hs' : List Half} {fs : List Frame}, Spots ss hs → Lows F T M n φ rs hs fs →
      openAll home ss = some hs' → hs' = hs
  | [], _, _, _, .nil, .nil, e => by cases e; rfl
  | s :: ss, _, _, _, .cons i is, .cons o _ _ os, e => by
    simp only [openAll] at e
    split at e
    · rename_i h1 h2
      cases e
      rw [Spot.half_unique hh i o h1, openAll_unique hh is os h2]
    · cases e

theorem Place.open_shows {homeA homeB : Std.TreeMap Nat Home} (hA : HomesOf K.A homeA) (hB : HomesOf K.B homeB)
    (sh : d.Shows K φ f fs g) (e : d.open_ homeA homeB = some y) : Ir.Shows K y φ f fs g := by
  obtain ⟨x, i, s⟩ := sh
  unfold Place.open_ at e
  split at e
  · rename_i t l o h1 h2 h3
    cases e
    have : x = ⟨d.tab, t, l, o, mapOf d.slots, d.lays⟩ := by
      obtain ⟨tab, top, low, out, slots, lays⟩ := x
      rw [Spot.half_unique hA i.top s.top h1, openAll_unique hA i.low s.low h2, Spot.half_unique hB i.out s.out h3]
      obtain ⟨rfl, _, _, _, rfl, rfl⟩ := i
      rfl
    exact this ▸ s
  · cases e

def landEnv (σ : Nat → Tm) (n : Nat) (env : Std.TreeMap Vid Tm) (l : List (Vid × Tm)) : Bool :=
  l.all fun p => p.2.upto n && match env[p.1]? with | some t => t.same (p.2.sub σ) | none => false

theorem landEnv_get {σ : Nat → Tm} {n : Nat} {env : Std.TreeMap Vid Tm} {l : List (Vid × Tm)} (h : landEnv σ n env l = true)
    {v : Vid} {t : Tm} (hv : (mapOf l)[v]? = some t) : t.upto n = true ∧ env[v]? = some (t.sub σ) := by
  have := List.all_eq_true.mp h _ (mapOf_mem hv)
  simp only [Bool.and_eq_true] at this
  refine ⟨this.1, ?_⟩
  have h2 := this.2
  split at h2
  · rename_i u hu; rw [hu, Tm.same_eq h2]
  · cases h2

def Spot.land (σ : Nat → Tm) (n : Nat) (s : Spot) (h : Half) : Bool :=
  decide (h.fn = s.fn) && decide (h.blk = s.blk) && decide (h.pos = s.pos) && decide (h.pick = s.pick) &&
    decide (h.dest = s.dest) && landEnv σ n h.env s.env

def Spot.over (s : Spot) (h : Half) : Half := ⟨s.fn, h.body, h.tys, s.blk, s.pos, mapOf s.env, s.pick, s.dest⟩

theorem Spot.over_is (s : Spot) (h : Half) : s.Is (s.over h) := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Spot.land_ok {F : Fixed} {T : Tables} {M : Module} {k n : Nat} {σ : Nat → Tm} {s : Spot} {h : Half}
    (l : s.land σ n h = true) (o : HalfOk F T M k φ h f) : HalfOk F T M n (under F T φ σ) (s.over h) f := by
  simp only [Spot.land, Bool.and_eq_true, decide_eq_true_eq] at l
  obtain ⟨⟨⟨⟨⟨l1, l2⟩, l3⟩, _⟩, _⟩, l6⟩ := l
  refine ⟨o.fn.trans l1, o.blk.trans l2, o.pos.trans l3, by show M.body? s.fn = some h.body; rw [← l1]; exact o.body, o.tys, fun v t hv => ?_⟩
  obtain ⟨h1, h2⟩ := landEnv_get l6 hv
  exact ⟨h1, (o.env v _ h2).2.trans (Tm.sub_eval t)⟩

theorem Spot.land_pick {n : Nat} {σ : Nat → Tm} {s : Spot} {h : Half} (l : s.land σ n h = true) :
    h.pick = s.pick ∧ h.dest = s.dest := by
  simp only [Spot.land, Bool.and_eq_true, decide_eq_true_eq] at l
  exact ⟨l.1.1.2, l.1.2⟩

def landAll (σ : Nat → Tm) (n : Nat) : List Spot → List Half → Bool
  | [], [] => true
  | s :: ss, h :: hs => s.land σ n h && landAll σ n ss hs
  | _, _ => false

theorem landAll_ok {F : Fixed} {T : Tables} {M : Module} {k n : Nat} {σ : Nat → Tm} {rs : List Region} :
    ∀ {ss : List Spot} {hs : List Half} {fs : List Frame}, landAll σ n ss hs = true → Lows F T M k φ rs hs fs →
      ∃ hs', Spots ss hs' ∧ Lows F T M n (under F T φ σ) rs hs' fs ∧ hs'.flatMap (·.pick) = hs.flatMap (·.pick) ∧
        (hs' ≠ [] → hs ≠ [])
  | [], _, _, l, .nil => ⟨[], .nil, .nil, rfl, id⟩
  | [], _ :: _, _, l, .cons _ _ _ _ => by cases l
  | s :: ss, _, _, l, .nil => by cases l
  | s :: ss, h :: hs, f :: fs, l, .cons o1 o2 o3 o4 => by
    simp only [landAll, Bool.and_eq_true] at l
    obtain ⟨hs', i1, i2, i3, i4⟩ := landAll_ok l.2 o4
    obtain ⟨p1, p2⟩ := Spot.land_pick l.1
    exact ⟨s.over h :: hs', .cons (s.over_is h) i1, .cons (Spot.land_ok l.1 o1) (by rw [o2, p1]; rfl)
      (fun h => (o3 (i4 h)).trans p2) i2, by simp only [List.flatMap_cons, i3, p1]; rfl, fun _ => by simp⟩

def landNodes (σ : Nat → Tm) (tab : Tab) (nodes : Array Tm) : Bool :=
  (List.range nodes.size).all fun i => match nodes[i]? with
    | some t => t.upto (i + 1) && (t.same (.name i) || (peel tab (σ i)).same (t.sub σ))
    | none => true

theorem all_range {n : Nat} {p : Nat → Bool} (h : (List.range n).all p = true) {i : Nat} (hi : i < n) : p i = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr hi)

def landPassed (σ : Nat → Tm) (tab : Tab) (nodes : Array Tm) (l : List Nat) : Bool :=
  l.all fun i => match nodes[i]?, σ i with
    | some t, .name j => tab.passed.contains j && match tab.nodes[j]? with | some u => u.same (t.sub σ) | none => false
    | _, _ => false

def landTruth (σ : Nat → Tm) (tab : Tab) (n : Nat) (l : List (Nat × Bool)) : Bool :=
  l.all fun p => decide (p.1 < n) && decide (tab.truthOf (σ p.1) = some p.2)

def NodesOk (F : Fixed) (T : Tables) (φ : Nat → Val) (σ : Nat → Tm) (nodes : Array Tm) : Prop :=
  ∀ (i : Nat) (t : Tm), nodes[i]? = some t → t.upto (i + 1) = true ∧ t.eval F T (under F T φ σ) = under F T φ σ i

theorem landNodes_ok {F : Fixed} {T : Tables} {tab : Tab} {σ : Nat → Tm} {nodes : Array Tm} (ht : Fit F T tab φ)
    (h : landNodes σ tab nodes = true) : NodesOk F T φ σ nodes := by
  intro i t hi
  have := all_range h (Array.getElem?_eq_some_iff.mp hi).1
  rw [show nodes[i]? = some t from hi] at this
  simp only [Bool.and_eq_true, Bool.or_eq_true] at this
  refine ⟨this.1, ?_⟩
  rcases this.2 with h | h
  · rw [Tm.same_eq h]; rfl
  · rw [← Tm.sub_eval, ← Tm.same_eq h, peel_eval ht]; rfl

theorem land_fit {F : Fixed} {T : Tables} {tab : Tab} {σ : Nat → Tm} (ht : Fit F T tab φ)
    (h1 : NodesOk F T φ σ d.nodes) (h2 : landPassed σ tab d.nodes d.passed = true)
    (h3 : landTruth σ tab d.nodes.size d.truth = true) : Fit F T d.tab (under F T φ σ) where
  bound i t hi := (h1 i t hi).1
  node i t hi := (h1 i t hi).2
  passed i b hb := by
    have hm := mapOf_mem hb
    simp only [List.mem_map, Prod.mk.injEq] at hm
    obtain ⟨j, hj, rfl, _⟩ := hm
    have := List.all_eq_true.mp h2 _ hj
    split at this
    · rename_i t w e1 e2
      simp only [Bool.and_eq_true] at this
      obtain ⟨h4, h5⟩ := this
      split at h5
      · rename_i u hu
        have e := Tm.same_eq h5
        rw [Std.TreeMap.contains_eq_isSome_getElem?] at h4
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h4
        obtain ⟨v, v1, v2⟩ := ht.passed w c hc
        rw [hu] at v1
        cases v1
        refine ⟨t, e1, ?_⟩
        subst e
        cases t with
        | app op ty tys as =>
          obtain ⟨z, hz⟩ := v2
          exact ⟨z, by rw [← Tm.subs_eval]; exact hz⟩
        | _ => trivial
      · cases h5
    · cases this
  truth i b hb := by
    have := List.all_eq_true.mp h3 _ (mapOf_mem hb)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.1, truthOf_spec ht this.2⟩
  ints i l hl := by simp [Place.tab] at hl

def Place.rest (d : Place) (x : Cfg) (σ : Nat → Tm) : Bool :=
  landPassed σ x.tab d.nodes d.passed && landTruth σ x.tab d.nodes.size d.truth &&
    d.top.land σ d.nodes.size x.top && landAll σ d.nodes.size d.low x.low && d.out.land σ d.nodes.size x.out &&
    landEnv σ d.nodes.size x.slots d.slots && decide (d.lays = x.lays)

def Place.land (d : Place) (x : Cfg) (σ : Nat → Tm) : Bool := landNodes σ x.tab d.nodes && d.rest x σ

theorem Place.rest_shows {σ : Nat → Tm} (h1 : NodesOk K.W.toFixed K.A.tab φ σ d.nodes) (h : d.rest x σ = true)
    (s : Ir.Shows K x φ f fs g) : d.Shows K (under K.W.toFixed K.A.tab φ σ) f fs g := by
  simp only [Place.rest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h2, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  obtain ⟨hs, l1, l2, l3, l4⟩ := landAll_ok h5 s.low
  obtain ⟨p1, p2⟩ := Spot.land_pick h4
  have picks : (Cfg.mk d.tab (d.top.over x.top) hs (d.out.over x.out) (mapOf d.slots) d.lays).picks = x.picks := by
    simp only [Cfg.picks, l3, p1]; rfl
  refine ⟨⟨d.tab, d.top.over x.top, hs, d.out.over x.out, mapOf d.slots, d.lays⟩, ⟨rfl, d.top.over_is _, l1, d.out.over_is _, rfl, rfl⟩,
    land_fit s.fit h1 h2 h3, Spot.land_ok h4 s.top, by rw [s.topSlots, p1]; rfl, fun h => (s.topDest (l4 h)).trans p2, l2,
    Spot.land_ok h6 s.out, fun k t hk => ?_, h8 ▸ s.lays, by rw [picks]; exact s.once, by rw [picks, h8]; exact s.within⟩
  obtain ⟨u1, u2⟩ := landEnv_get h7 hk
  obtain ⟨_, r, r1, r2⟩ := s.slots k _ u2
  exact ⟨u1, r, r1, (Tm.sub_eval t).symm.trans r2⟩

theorem Place.land_shows {σ : Nat → Tm} (h : d.land x σ = true) (s : Ir.Shows K x φ f fs g) :
    d.Shows K (under K.W.toFixed K.A.tab φ σ) f fs g := by
  rw [Place.land, Bool.and_eq_true] at h
  exact Place.rest_shows (landNodes_ok s.fit h.1) h.2 s

def Tm.kids : Tm → List Tm
  | .app _ _ _ as => as
  | .elem b i _ => [b, i]
  | .off b _ => [b]
  | _ => []

def assign (σ : Array (Option Tm)) (a : Tm) (b : Option Tm) : Array (Option Tm) :=
  match a with
  | .name i => match σ[i]? with | some none => σ.set! i b | _ => σ
  | _ => σ

def matchDown (tab : Tab) (nodes : Array Tm) (σ : Array (Option Tm)) : Array (Option Tm) :=
  (List.range nodes.size).foldr (fun i σ => match (σ[i]?).join, nodes[i]? with
    | some (Tm.name j), some t => match tab.nodes[j]? with
      | some u => (t.kids.zip u.kids).foldl (fun σ p => assign σ p.1 (some p.2)) σ
      | none => σ
    | _, _ => σ) σ

def matchNodes (tab : Tab) (nodes : Array Tm) (σ : Array (Option Tm)) : Array (Option Tm) :=
  (List.range nodes.size).foldl (fun σ i => match σ[i]?, nodes[i]? with
    | some none, some t =>
      let s := t.sub fun j => ((σ[j]?).join).getD (.int 0)
      match tab.look s with | some j => σ.set! i (some (.name j)) | none => σ
    | _, _ => σ) σ

def matchEnv (env : Std.TreeMap Nat Tm) (l : List (Nat × Tm)) (σ : Array (Option Tm)) : Array (Option Tm) :=
  l.foldl (fun σ p => assign σ p.2 env[p.1]?) σ

def Place.guess (d : Place) (x : Cfg) : Array (Option Tm) :=
  let σ := Array.replicate d.nodes.size none
  let σ := matchEnv x.top.env d.top.env σ
  let σ := (d.low.zip x.low).foldl (fun σ p => matchEnv p.2.env p.1.env σ) σ
  let σ := matchEnv x.out.env d.out.env σ
  matchNodes x.tab d.nodes (matchDown x.tab d.nodes (matchEnv x.slots d.slots σ))

def Place.fits (d : Place) (x : Cfg) : Bool :=
  let σ := d.guess x
  d.land x fun i => ((σ[i]?).join).getD (.int 0)

theorem Place.fits_shows (h : d.fits x = true) (s : Ir.Shows K x φ f fs g) : ∃ ψ, d.Shows K ψ f fs g :=
  ⟨_, Place.land_shows h s⟩

end Ir
