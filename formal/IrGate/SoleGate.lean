import IrGate.SoleElide
import IrGate.Goal
set_option autoImplicit false

namespace Ir.Gate.Sole

structure Fit (r : Rung) : Prop where
  plain : r.plain.Plain
  lone : Lone r.plain
  thin : Thin r.plain r.wide

theorem Fit.called {r : Rung} (h : Fit r) (n : String) : Fit (r.called n) := ⟨⟨h.plain.given, h.plain.inner⟩, h.lone, h.thin⟩

theorem fit_alone {s : Stage} {p : s.Plain} {h : Near s.check} : Fit (Rung.alone s p h) := ⟨p, lone_near p h, thin_same⟩

theorem fit_slot (n : String) : Fit (slot n) := ⟨(roomOnly_right n).plain, lone_near (roomOnly_right n).plain (kit_near {} roomy fun _ _ _ _ _ _ => rfl), thin_same⟩
theorem fit_elide : Fit elide := ⟨elide_right.plain, lone_elide, thin_elide⟩
theorem fit_arms : Fit arms := ⟨⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩, lone_near ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩ Arms.spareCheck_near, thin_arms⟩
theorem fit_load : Fit (Rung.leaning Opt.Load.stage Opt.Load.sober) := ⟨Rung.Right.leaning.plain, lone_near Rung.Right.leaning.plain Opt.Load.strict_near, thin_load⟩
theorem fit_scalar : Fit { plain := Scalar.firm, wide := Scalar.stage } :=
  ⟨⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩, lone_near ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩ Scalar.plain_near, thin_scalar⟩
theorem fit_late : Fit late := ⟨late_right.plain, lone_near late_right.plain Late.sure_near, thin_late⟩

theorem Fit.of {r s : Rung} (h : Fit r) (p : s.plain = r.plain) (w : s.wide = r.wide) : Fit s := ⟨p ▸ h.plain, p ▸ h.lone, p ▸ w ▸ h.thin⟩

theorem rungs_fit : ∀ r ∈ rungs, Fit r := by
  intro r h
  simp only [rungs, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact fit_elide
      | exact fit_late
      | exact fit_slot _
      | exact fit_arms
      | exact fit_arms.called _
      | exact fit_alone
      | exact fit_alone.called _
      | exact (fit_load.of (s := { Rung.leaning Opt.Load.stage Opt.Load.sober with kin := some ⟨Opt.Load.kin⟩ }) rfl rfl).called _
      | exact (fit_scalar.of (s := { plain := Scalar.firm, wide := Scalar.stage, kin := some ⟨Scalar.kin⟩ }) rfl rfl).called _

theorem step_fit {r : Rung} (h : Fit r) : Fit (stepOf r).sole := by
  unfold stepOf
  split
  · exact h
  · exact ⟨h.plain, h.lone, thin_same⟩

theorem soles_fit {ss : List Step} (h : ∀ s ∈ ss, s ∈ steps) : ∀ r ∈ ss.map (·.sole), Fit r := by
  intro r hr
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (h s hs)
  exact step_fit (rungs_fit q hq)

section
variable {G : FnId → Bool} {W : World} {A B : Module}

def allIn (G : FnId → Bool) (p : FnId → Bool) (n : Nat) : Bool := everyIn (fun g => !G g || p g) n

theorem allIn_at {p : FnId → Bool} {n : Nat} (h : allIn G p n = true) {g : FnId} (hg : G g = true) (l : g < n) : p g = true := by
  have := everyIn_all h g l
  simpa [hg] using this

def closedIn (G : FnId → Bool) (M : Module) : Bool := allIn G (stays G M) M.fns.size

theorem closedIn_ok (h : closedIn G B = true) : Closed G B := fun g hg => by
  by_cases l : g < B.fns.size
  · exact allIn_at h hg l
  · unfold stays
    rw [(Pair.past (Nat.le_of_not_lt l)).2]

def sane (M : Module) : Bool := (sick wellCheck [M]).isNone

theorem sane_fine {M : Module} (h : sane M = true) (W : World) : Fine W M :=
  have := sick_none (Option.isNone_iff_eq_none.mp h) M (by simp)
  well_sound this.1 this.2 W

def free (r : Rung) (G : FnId → Bool) (A B : Module) : Bool :=
  allIn G (fun g => (r.wide.given A B g).isEmpty) B.fns.size && closedIn G B && sane (blend G A B)

theorem free_refines {r : Rung} (fit : Fit r) (hA : Fine W A) (h : Pairwise r.wide.check A B) (k : free r G A B = true) :
    RefinesOn (fun g => G g = true) W A B := by
  simp only [free, Bool.and_eq_true] at k
  refine part_refines fit.lone hA (sane_fine k.2 W) h.1 h.2.1 (blend_part G h.2.1) (closedIn_ok k.1.2) fun g hg => ?_
  by_cases l : g < B.fns.size
  · exact fit.thin A B g (h.2.2 g) (List.isEmpty_iff.mp (allIn_at k.1.1 hg l))
  · exact Pair.outside h.2.1 l

def along (G : FnId → Bool) (on : List Nat) : Nat → List Rung → List Module → Bool
  | k, r :: rs, A :: B :: Ms => (decide (k ∉ on) || free r G A B) && along G on (k + 1) rs (B :: Ms)
  | _, _, _ => true

theorem along_refines {on : List Nat} : ∀ {rs : List Rung} {k : Nat} {A : Module} {Ms : List Module}, (∀ r ∈ rs, Fit r) → (∀ M ∈ A :: Ms, Fine W M) →
    Chain (mixed on k (rs.map (·.plain)) (rs.map (·.wide))) (A :: Ms) → along G on k rs (A :: Ms) = true →
    RefinesOn (fun g => G g = true) W A ((A :: Ms).getLast (by simp))
  | [], _, A, [], _, _, _, _ => .refl _ W A
  | [], _, _, _ :: _, _, _, h, _ => h.elim
  | _ :: _, _, _, [], _, _, h, _ => by simp only [List.map_cons, mixed, Chain] at h
  | r :: rs, k, A, B :: Ms, hr, hf, h, t => by
    simp only [List.map_cons, mixed] at h
    simp only [along, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at t
    have fit := hr r (by simp)
    have rest := along_refines (fun r h => hr r (by simp [h])) (fun M h => hf M (List.mem_cons_of_mem _ h)) h.2 t.2
    have one : RefinesOn (fun g => G g = true) W A B := by
      by_cases hk : k ∈ on
      · have h1 := h.1
        rw [ite_eq_left hk] at h1
        exact free_refines fit (hf A (by simp)) h1 (t.1.resolve_left fun n => n hk)
      · have h1 := h.1
        rw [ite_eq_right hk] at h1
        exact (fit.plain.sound (hf A (by simp)) (hf B (by simp)) h1).mono fun _ _ => trivial
    rw [List.getLast_cons (by simp)]
    exact one.trans rest

def meets (G : FnId → Bool) (A B : Module) : Bool :=
  decide (A.fns.size = B.fns.size) && allIn G (fun g => decide (A.head? g = B.head? g ∧ A.body? g = B.body? g)) B.fns.size && closedIn G B

theorem meets_refines (tab : A.tab = B.tab) (h : meets G A B = true) (W : World) : RefinesOn (fun g => G g = true) W A B := by
  simp only [meets, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨size, same⟩, cl⟩ := h
  have at_ : ∀ g, G g = true → A.head? g = B.head? g ∧ A.body? g = B.body? g := fun g hg => by
    by_cases l : g < B.fns.size
    · simpa using allIn_at same hg l
    · have a := Pair.past (M := A) (size ▸ Nat.le_of_not_lt l)
      have b := Pair.past (Nat.le_of_not_lt l)
      exact ⟨a.1.trans b.1.symm, a.2.trans b.2.symm⟩
  exact alike_refines ⟨tab.symm, size.symm, fun g k => (at_ g k).1.symm, fun g k => (at_ g k).2.symm⟩ (closedIn_ok cl) W

end

structure Span (I O : Module) where
  test : (FnId → Bool) → Bool
  sound : ∀ {G : FnId → Bool}, test G = true → ∀ W, RefinesOn (fun g => G g = true) W I O

def Span.join {A B C : Module} (p : Span A B) (q : Span B C) : Span A C where
  test G := p.test G && q.test G
  sound h W := by
    simp only [Bool.and_eq_true] at h
    exact (p.sound h.1 W).trans (q.sound h.2 W)

def Span.same {A B : Module} (tab : A.tab = B.tab) : Span A B := ⟨fun G => meets G A B, meets_refines tab⟩

theorem last_tab {r : Report} {T : Tables} : ∀ {Ms : List Module} {k : Nat} {A : Module}, A.tab = T → (∀ M ∈ Ms, M.tab = T) → ∀ M ∈ r.texts k A Ms, M.tab = T
  | [], _, _, ha, _, M, h => by cases List.mem_singleton.mp h; exact ha
  | B :: Ms, k, A, ha, hs, M, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ha
    · exact last_tab ((mix_tab ..).trans (hs B (by simp))) (fun M h => hs M (by simp [h])) M h

def spanOf {rs : List Rung} {on : List Nat} {r : Report} {I : Module} {Ms : List Module} (fit : ∀ r ∈ rs, Fit r) (told : Told rs on r I Ms)
    (tabs : ∀ M ∈ Ms, M.tab = I.tab) : Span I ((I :: Ms).getLast (by simp)) where
  test G := along G on 0 rs (r.texts 0 I Ms) && meets G (r.last I Ms) ((I :: Ms).getLast (by simp))
  sound {G} h W := by
    simp only [Bool.and_eq_true] at h
    have fine : ∀ M ∈ r.texts 0 I Ms, Fine W M := fun M hM => well_sound (told.well M hM).1 (told.well M hM).2 W
    have first : RefinesOn (fun g => G g = true) W I (r.last I Ms) := by
      have h1 := h.1
      have c := told.chain
      unfold Report.last
      cases Ms with
      | nil => exact .refl _ W I
      | cons B Ms => exact along_refines fit fine c h1
    refine first.trans (meets_refines ?_ h.2 W)
    have a : (r.last I Ms).tab = I.tab := last_tab rfl tabs _ (List.getLast_mem _)
    have b : ((I :: Ms).getLast (by simp)).tab = I.tab := by
      rcases List.mem_cons.mp (List.getLast_mem (l := I :: Ms) (by simp)) with e | e
      · rw [e]
      · exact tabs _ e
    exact a.trans b.symm

theorem proved {I O : Module} {s : Span I O} {G : FnId → Bool} (h : s.test G = true) {f : FnId} (hf : G f = true) (W : World) {as : List Val} {m : Mem}
    (ha : ArgsOk I f as) (hm : m.Ok) {c : Choice} {t : State} (ht : start O c f as m = some t) : ∃ c' r, start I c' f as m = some r ∧ Follows W I r O t :=
  (s.sound h W).run f as m c t hf ha hm ht

end Ir.Gate.Sole
