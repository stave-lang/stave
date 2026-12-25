import Checked.Fast
import Checked.Main
set_option autoImplicit false

namespace Checked.Fast

theorem all_at {α : Type} {l : List α} {p : α × Nat → Bool} (h : l.zipIdx.all p = true) {i : Nat} {x : α}
    (hx : l[i]? = some x) : p (x, i) = true :=
  List.all_eq_true.mp h (x, i) (List.mem_zipIdx_iff_getElem?.mpr hx)

theorem getD_of {α : Type} {a : Array α} {i : Nat} {x d : α} (h : a[i]? = some x) : a.getD i d = x := by
  simp [Array.getD_eq_getD_getElem?, h]

theorem tabulate_get {n v : Nat} {f : Nat → Nat} (h : v < n) : (tabulate n f).getD v 0 = f v := by
  apply getD_of
  simp [tabulate, h]

section
variable {bs : List Block} {h : Hints} {s : Span}

theorem spanOf_spec (hs : spanOf h bs = some s) :
    0 < bs.length ∧ (∀ u, Reachable bs u → h.live u = true ∧ u < bs.length) ∧
      (∀ a b, s.holds h bs.length a b = true → Dom bs a b) ∧ ∀ u, u < bs.length → 0 ∉ (blockAt bs u).term.succs := by
  unfold spanOf at hs
  dsimp only at hs
  split at hs
  case isFalse => cases hs
  rename_i h0
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h0
  obtain ⟨⟨hnb0, hreach0⟩, hdom0⟩ := h0
  split at hs
  · cases hs
  rename_i d hd
  split at hs
  case isFalse => cases hs
  rename_i hc
  cases hs
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨c4, c5⟩ := hc
  have cert : ∀ u, u < bs.length → 0 ∉ (blockAt bs u).term.succs ∧ (h.live u = true → ∀ t ∈ (blockAt bs u).term.succs,
      t < bs.length ∧ h.live t = true ∧ h.par t < bs.length ∧ h.live (h.par t) = true ∧ d.pre (h.par t) ≤ d.pre u ∧
        d.post u ≤ d.post (h.par t)) := by
    intro u hul
    have hu : bs[u]? = some (blockAt bs u) := by simp [blockAt, hul]
    have := all_at c5 hu
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq] at this
    refine ⟨by simpa using this.1, fun hl t ht => ?_⟩
    rcases this.2 with h' | h'
    · rw [hl] at h'; cases h'
    · obtain ⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩ := h' t ht
      simp only [Span.lo, Span.hi] at a5 a6
      rw [tabulate_get a3, tabulate_get hul] at a5 a6
      exact ⟨a1, a2, a3, a4, a5, a6⟩
  have reachS : ∀ u, Reachable bs u → h.live u = true ∧ u < bs.length := by
    intro u ⟨p, hp⟩
    induction hp with
    | start => exact ⟨hreach0, hnb0⟩
    | step _ he ih => have := (cert _ ih.2).2 ih.1 _ he.2; exact ⟨this.2.1, this.1⟩
  refine ⟨hnb0, reachS, ?_, fun u hu => (cert u hu).1⟩
  let Q := fun x => 1 ≤ x ∧ h.live x = true ∧ x < bs.length
  have hch : ∀ c x, x ∈ h.below h.kids bs.length c → h.par x = c ∧ Q x := by
    intro c x hx
    simp only [Hints.below, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hx
    exact ⟨hx.2.2, hx.2.1.1.1, hx.2.1.1.2, hx.2.1.2⟩
  obtain ⟨N, hV⟩ := dfsVisit_spec (dom := h.par) (Q := Q) hch _ 0 _ d hd (by simp) (by simp)
  have hseen : d.seen = 0 :: N := by rw [hV.seen]; rfl
  have hsub : ∀ x ∈ d.seen, x ∈ (List.range bs.length).filter h.live := by
    intro x hx
    rw [hseen] at hx
    simp at hx ⊢
    rcases hx with rfl | hx
    · exact ⟨hnb0, hreach0⟩
    · have := (hV.par x hx).2; exact ⟨this.2.2, this.2.1⟩
  have hall : ∀ x, h.live x = true → x < bs.length → x ∈ 0 :: N := by
    intro x h1 h2
    rw [← hseen]
    apply sub_of_length hV.nodup hsub (by omega)
    simp [h1, h2]
  have F1 : ∀ x ∈ 0 :: N, x ≠ 0 → h.par x ∈ 0 :: N ∧ d.pre (h.par x) ≤ d.pre x ∧ d.post x ≤ d.post (h.par x) := by
    intro x hx hx0
    simp at hx
    rcases hx with rfl | hx
    · exact absurd rfl hx0
    · have := (hV.par x hx).1; exact ⟨this.1, by omega, by omega⟩
  have ancEnc : ∀ y x, Anc h.par y x → x ∈ 0 :: N → y ∈ 0 :: N ∧ d.pre y ≤ d.pre x ∧ d.post x ≤ d.post y := by
    intro y x ha
    induction ha with
    | refl => intro hx; exact ⟨hx, Nat.le_refl _, Nat.le_refl _⟩
    | @up x _ ih =>
      intro hx
      by_cases hx0 : x = 0
      · subst hx0; rw [hdom0] at ih; exact ih hx
      · have ⟨h1, h2, h3⟩ := F1 x hx hx0
        have ⟨h4, h5, h6⟩ := ih h1
        exact ⟨h4, by omega, by omega⟩
  have enc : ∀ a b, (a < bs.length ∧ h.live a = true ∧ d.pre a ≤ d.pre b ∧ d.post b ≤ d.post a) → Dom bs a b := by
    intro a b hab p hp
    induction hp generalizing a with
    | start =>
      have ha := hall a hab.2.1 hab.1
      have := hV.lam 0 (by simp) a ha hab.2.2.1 hab.2.2.2
      have := Anc.eq_zero hdom0 this rfl
      simp [this]
    | @step u v r hr' he ih =>
      by_cases hav : a = v
      · subst hav; simp
      · have hu := reachS u ⟨r, hr'⟩
        have hv := reachS v ⟨_, .step hr' he⟩
        have ha := hall a hab.2.1 hab.1
        have hvN := hall v hv.1 hv.2
        have hanc := (hV.lam v hvN a ha hab.2.2.1 hab.2.2.2).of_ne hav
        have ⟨_, _, k1, k2, k3, k4⟩ := (cert u hu.2).2 hu.1 v he.2
        have ⟨_, k5, k6⟩ := ancEnc a (h.par v) hanc (hall _ k2 k1)
        exact List.mem_cons_of_mem _ (ih a ⟨hab.1, hab.2.1, by omega, by omega⟩)
  intro a b hab
  simp only [Span.holds, Bool.and_eq_true, decide_eq_true_eq] at hab
  obtain ⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩ := hab
  simp only [Span.lo, Span.hi] at a5 a6
  rw [tabulate_get a1, tabulate_get a2] at a5 a6
  exact enc a b ⟨a1, a3, a5, a6⟩

theorem siteOk_def {v : Nat} {s : Site} (hs : siteOk bs.toArray v s = true) : IsDef bs v s := by
  cases s with
  | param b j =>
    simp only [siteOk, List.getElem?_toArray] at hs
    cases hb : bs[b]? with
    | none => rw [hb] at hs; cases hs
    | some B => rw [hb] at hs; exact ⟨lt_of_get hb, by rw [blockAt_of hb]; simpa using hs⟩
  | inst b i =>
    simp only [siteOk, List.getElem?_toArray] at hs
    cases hb : bs[b]? with
    | none => rw [hb] at hs; cases hs
    | some B =>
      rw [hb] at hs
      simp only [beq_iff_eq, Option.bind_eq_some_iff] at hs
      exact ⟨lt_of_get hb, by rw [blockAt_of hb]; exact hs⟩

theorem get_block {b : Nat} (hb : b < bs.length) : bs[b]? = some (blockAt bs b) := by simp [blockAt, hb]

theorem defs_to (hd : defsOk h bs = true) {v : Nat} {s : Site} (hs : IsDef bs v s) : h.at_ v = some s := by
  simp only [defsOk, Bool.and_eq_true] at hd
  cases s with
  | param b j =>
    obtain ⟨hb, hj⟩ := hs
    have := all_at hd.2 (get_block hb)
    simp only [Bool.and_eq_true] at this
    simpa using all_at this.1 hj
  | inst b i =>
    obtain ⟨hb, I, hi, hr⟩ := hs
    have := all_at hd.2 (get_block hb)
    simp only [Bool.and_eq_true] at this
    have := all_at this.2 hi
    simp only [hr] at this
    simpa using this

theorem defs_from (hd : defsOk h bs = true) {v : Nat} {s : Site} (hs : h.at_ v = some s) : IsDef bs v s := by
  simp only [defsOk, Bool.and_eq_true] at hd
  have hv : h.site.toList[v]? = some (some s) := by
    simp only [Hints.at_, Array.getD_eq_getD_getElem?] at hs
    rw [Array.getElem?_toList]
    cases e : h.site[v]? with
    | none => rw [e] at hs; cases hs
    | some x => rw [e] at hs; simp only [Option.getD_some] at hs; rw [hs]
  exact siteOk_def (all_at hd.1 hv)

theorem useOk_use (hs : ∀ a b, s.holds h bs.length a b = true → Dom bs a b) (hd : defsOk h bs = true) {b i v : Nat}
    (hu : useOk h s bs.length b i (.val v) = true) : ∃ s, IsDef bs v s ∧ DomUse bs s b i := by
  simp only [useOk] at hu
  split at hu
  · rename_i d j e
    exact ⟨_, defs_from hd e, hs _ _ hu⟩
  · rename_i d j e
    refine ⟨_, defs_from hd e, ?_⟩
    split at hu
    · rename_i hdb; exact .inl ⟨by simpa using hdb, by simpa using hu⟩
    · rename_i hdb; exact .inr ⟨by simpa using hdb, hs _ _ hu⟩
  · cases hu

theorem wf_of (hs : spanOf h bs = some s) (hd : defsOk h bs = true) (hu : usesOk h s bs = true) : WF bs := by
  obtain ⟨hne, hr, henc, h0⟩ := spanOf_spec hs
  refine ⟨fun e => by simp [e] at hne, h0, fun v s1 s2 h1 h2 => ?_, fun b i I v hb hbl hI hv => ?_, fun b v hb hbl hv => ?_⟩
  · have := (defs_to hd h1).symm.trans (defs_to hd h2)
    simpa using this
  all_goals
    have := all_at hu (get_block hbl)
    simp only [(hr b hb).1, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
  · exact useOk_use henc hd (List.all_eq_true.mp (all_at this.1 hI) _ hv)
  · exact useOk_use henc hd (List.all_eq_true.mp this.2 _ hv)

theorem test_wf (ht : test h bs = true) : WF bs := by
  unfold test at ht
  split at ht
  · rename_i s hs
    simp only [Bool.and_eq_true] at ht
    exact wf_of hs ht.1 ht.2
  · cases ht

end

theorem flatMap_zipIdx {α β : Type} (g : α × Nat → List β) (d : α) : ∀ (l : List α) (k : Nat),
    (l.zipIdx k).flatMap g = (List.range l.length).flatMap fun u => g ((l[u]?).getD d, u + k)
  | [], k => by simp
  | a :: l, k => by
    rw [List.zipIdx_cons, List.flatMap_cons, flatMap_zipIdx g d l (k + 1), List.length_cons, List.range_succ_eq_map,
      List.flatMap_cons, List.flatMap_map]
    simp [Nat.add_assoc, Nat.add_comm 1 k]

theorem into_get {nb v : Nat} (hv : v < nb) : ∀ es : List (Nat × Nat × Bool),
    (into nb es)[v]? = some ((es.filter (·.2.1 == v)).map fun e => (e.1, e.2.2))
  | [] => by simp [into, hv]
  | e :: es => by
    have ih := into_get hv es
    simp only [into, List.foldr_cons] at ih ⊢
    rw [Array.getElem?_modify, ih]
    by_cases he : e.2.1 = v <;> simp [he]

theorem arcs_into {bs : List Block} {live : Nat → Bool} {v : Nat} :
    ((arcs bs live).filter (·.2.1 == v)).map (fun e => (e.1, e.2.2)) = inEdges bs live v := by
  unfold arcs inEdges
  rw [flatMap_zipIdx _ ⟨[], [], .unreachable⟩]
  simp only [List.filter_flatMap, List.map_flatMap, Nat.add_zero]
  congr 1
  funext u
  show ((if live u then _ else _ : List (Nat × Nat × Bool)).filter _).map _ = _
  split
  · simp [blockAt, List.filter_map, Function.comp_def]
  · rfl

theorem context_ok {M : Module} {f : Nat} {h : Hints} {cx : Cx} (hc : context M f h = some cx) {w : FnWitness} (hw : w.func = f) :
    CxOk M w cx ∧ WF cx.bs ∧ cx.assume = false := by
  unfold context at hc
  split at hc
  · cases hc
  rename_i fn hfn
  split at hc
  · cases hc
  rename_i bs hbs
  split at hc
  · cases hc
  rename_i s hs
  split at hc
  case isFalse => cases hc
  rename_i ht
  simp only [Bool.and_eq_true] at ht
  obtain ⟨h1, h2, h3, h4⟩ := spanOf_spec hs
  dsimp only at hc
  cases hc
  have hin : ∀ v, (if v < bs.length then (into bs.length (arcs bs h.live)).getD v [] else inEdges bs h.live v) = inEdges bs h.live v := by
    intro v
    split
    · rename_i hv
      rw [getD_of (into_get hv _), arcs_into]
    · rfl
  refine ⟨⟨rfl, hw.symm, by rw [hw]; exact hfn, hbs, rfl, h1, rfl, rfl, fun {v q} hq => ?_, fun {v b} hb => ?_,
    fun v => congrArg _ (hin v), fun v => by dsimp only; rw [hin v], fun v => by dsimp only; rw [hin v], rfl, h2, fun a b hab => h3 a b ?_⟩, wf_of hs ht.1 ht.2, rfl⟩
  · dsimp only at hq
    split at hq
    · split at hq
      · rename_i x hx
        split at hq
        · rename_i hr
          cases hq
          rw [List.getElem?_toArray] at hx
          exact ⟨x.1, x.2.1, x.2.2, hx, by simpa using hr⟩
        · cases hq
      · cases hq
    · cases hq
  · dsimp only at hb
    split at hb
    · split at hb
      · rename_i hr
        cases hb
        simpa using hr
      · cases hb
    · cases hb
  · simp only [Cx.encloses, Bool.and_eq_true, decide_eq_true_eq] at hab
    simp only [Span.holds, Bool.and_eq_true, decide_eq_true_eq]
    exact hab

theorem context_prog {M : Module} {f : Nat} {h : Hints} {cx : Cx} (hc : context M f h = some cx) {fn : Fn} {bs : List Block}
    (hf : M.fns[f]? = some fn) (hb : fn.body = some bs) : cx.prog = ⟨M, fn, bs⟩ :=
  cx_prog (context_ok (w := ⟨f, [], [], [], [], [], [], [], [], [], [], [], []⟩) hc rfl).1 hf hb

end Checked.Fast
