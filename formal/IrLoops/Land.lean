import IrArms
set_option autoImplicit false

namespace Ir.Loops

open Tab Duo Arms

variable {F : Fixed} {T : Tables} {tab : Tab} {φ : Nat → Val}

def goes (rs : List Rule) (T : Tables) (tab : Tab) (t : Tm) : Bool :=
  match t with
  | .app op ty tys as => (match tab.look (.app op ty tys as) with | some j => tab.passed.contains j | none => false) ||
      match tys with | [] => (rewrite rs T op ty [] as).isSome | _ => false
  | _ => true

theorem goes_spec {rs : List Rule} (h : Fit F T tab φ) {t : Tm} (hg : goes rs T tab t = true) : t.passes F T φ := by
  unfold goes at hg
  split at hg
  · rename_i op ty tys as
    rw [Bool.or_eq_true] at hg
    rcases hg with hg | hg
    · split at hg
      · rename_i j hj
        rw [Std.TreeMap.contains_eq_isSome_getElem?] at hg
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hg
        obtain ⟨u, h1, h2⟩ := h.passed j b hb
        rw [look_spec hj] at h1
        cases h1
        exact h2
      · cases hg
    · split at hg
      · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hg
        exact ⟨_, rewrite_sound (F := F) (φ := φ) (tys := []) (fun k t v hk _ => by simp at hk) hu⟩
      · cases hg
  · rename_i n
    cases t <;> first | trivial | exact absurd rfl (n _ _ _ _)

def landPassed (rs : List Rule) (T : Tables) (σ : Nat → Tm) (tab : Tab) (nodes : Array Tm) (l : List Nat) : Bool :=
  l.all fun i => match nodes[i]? with | some t => goes rs T tab (t.sub σ) | none => false

theorem passes_sub {σ : Nat → Tm} {t : Tm} (h : (t.sub σ).passes F T φ) : t.passes F T (under F T φ σ) := by
  cases t with
  | app op ty tys as => obtain ⟨z, hz⟩ := h; exact ⟨z, by rw [← Tm.subs_eval]; exact hz⟩
  | _ => trivial

theorem land_fit {rs : List Rule} {d : Place} {σ : Nat → Tm} (ht : Fit F T tab φ) (h1 : NodesOk F T φ σ d.nodes)
    (h2 : landPassed rs T σ tab d.nodes d.passed = true) (h3 : landTruth σ tab d.nodes.size d.truth = true) :
    Fit F T d.tab (under F T φ σ) where
  bound i t hi := (h1 i t hi).1
  node i t hi := (h1 i t hi).2
  passed i b hb := by
    have hm := mapOf_mem hb
    simp only [List.mem_map, Prod.mk.injEq] at hm
    obtain ⟨j, hj, rfl, _⟩ := hm
    have := List.all_eq_true.mp h2 _ hj
    split at this
    · rename_i t e
      exact ⟨t, e, passes_sub (goes_spec ht this)⟩
    · cases this
  truth i b hb := by
    have := List.all_eq_true.mp h3 _ (mapOf_mem hb)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.1, truthOf_spec ht this.2⟩
  ints i l hl := by simp [Place.tab] at hl

def rest (rs : List Rule) (T : Tables) (d : Place) (x : Cfg) (σ : Nat → Tm) : Bool :=
  landPassed rs T σ x.tab d.nodes d.passed && landTruth σ x.tab d.nodes.size d.truth &&
    d.top.land σ d.nodes.size x.top && landAll σ d.nodes.size d.low x.low && d.out.land σ d.nodes.size x.out &&
    landEnv σ d.nodes.size x.slots d.slots && decide (d.lays = x.lays)

variable {K : Duo} {x : Cfg} {d : Place} {f g : Frame} {fs : List Frame}

theorem rest_shows {rs : List Rule} {σ : Nat → Tm} (h1 : NodesOk K.W.toFixed K.A.tab φ σ d.nodes) (h : rest rs K.A.tab d x σ = true)
    (s : Ir.Shows K x φ f fs g) : d.Shows K (under K.W.toFixed K.A.tab φ σ) f fs g := by
  simp only [rest, Bool.and_eq_true, decide_eq_true_eq] at h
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

def fits (rs : Aid) (T : Tables) (d : Place) (x : Cfg) : Bool :=
  let σ := guess rs T d x
  nodesStand rs T (Arms.image σ) x.tab d.nodes && rest rs.rules T d x (Arms.image σ)

theorem fits_shows {rs : Aid} (E : rs.Good K.W.toFixed K.A.tab) (h : fits rs K.A.tab d x = true) (s : Ir.Shows K x φ f fs g) :
    ∃ ψ, d.Shows K ψ f fs g := by
  unfold fits at h
  rw [Bool.and_eq_true] at h
  exact ⟨_, rest_shows (nodesStand_ok E s.fit h.1) h.2 s⟩

end Ir.Loops
