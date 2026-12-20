import Checked.Check

/-!
# The DFS of the dominance certificate

`dfsVisit` over child lists whose entries `d` of `ch c` all have `dom d = c` numbers each
visited block with an interval `[pre, post]`. Intervals are nested exactly along the `dom`
chains: if one visited block's interval holds another's, the first is a `dom`-ancestor of
the second.
-/

namespace Checked

/-- `y` is reached from `x` by following `dom` zero or more times. -/
inductive Anc (dom : Nat → Nat) : Nat → Nat → Prop
  | refl (x : Nat) : Anc dom x x
  | up {y x : Nat} : Anc dom y (dom x) → Anc dom y x

theorem Anc.trans {dom : Nat → Nat} {a b c : Nat} (h1 : Anc dom a b) (h2 : Anc dom b c) : Anc dom a c := by
  induction h2 with
  | refl => exact h1
  | up _ ih => exact .up ih

theorem Anc.of_ne {dom : Nat → Nat} {y x : Nat} (h : Anc dom y x) (hne : y ≠ x) : Anc dom y (dom x) := by
  cases h with
  | refl => exact absurd rfl hne
  | up h => exact h

theorem Anc.eq_zero {dom : Nat → Nat} (h0 : dom 0 = 0) {y x : Nat} (h : Anc dom y x) (hx : x = 0) : y = 0 := by
  induction h with
  | refl => exact hx
  | up _ ih => exact ih (by rw [hx, h0])

section
variable (dom : Nat → Nat) (Q : Nat → Prop)

structure VisitSpec (c : Nat) (s s' : Dfs) (N : List Nat) : Prop where
  seen : s'.seen = s.seen ++ c :: N
  nodup : s'.seen.Nodup
  keep : ∀ x, x ∉ c :: N → s'.pre x = s.pre x ∧ s'.post x = s.post x
  preC : s'.pre c = s.clock
  postC : s'.post c + 1 = s'.clock
  ivl : ∀ x ∈ c :: N, s.clock ≤ s'.pre x ∧ s'.pre x < s'.post x ∧ s'.post x < s'.clock
  par : ∀ x ∈ N, (dom x ∈ c :: N ∧ s'.pre (dom x) < s'.pre x ∧ s'.post x < s'.post (dom x)) ∧ Q x
  lam : ∀ x ∈ c :: N, ∀ y ∈ c :: N, s'.pre y ≤ s'.pre x → s'.post x ≤ s'.post y → Anc dom y x
  anc : ∀ x ∈ c :: N, Anc dom c x

structure FoldSpec (c : Nat) (s1 s2 : Dfs) (M : List Nat) : Prop where
  seen : s2.seen = s1.seen ++ M
  nodup : s2.seen.Nodup
  keep : ∀ x, x ∉ M → s2.pre x = s1.pre x ∧ s2.post x = s1.post x
  clock : s1.clock ≤ s2.clock
  ivl : ∀ x ∈ M, s1.clock ≤ s2.pre x ∧ s2.pre x < s2.post x ∧ s2.post x < s2.clock
  par : ∀ x ∈ M, (dom x = c ∨ (dom x ∈ M ∧ s2.pre (dom x) < s2.pre x ∧ s2.post x < s2.post (dom x))) ∧ Q x
  lam : ∀ x ∈ M, ∀ y ∈ M, s2.pre y ≤ s2.pre x → s2.post x ≤ s2.post y → Anc dom y x
  anc : ∀ x ∈ M, Anc dom c x
end

theorem not_mem_of_nodup_append {A B : List Nat} {x : Nat} (h : (A ++ B).Nodup) (hx : x ∈ A) : x ∉ B :=
  fun hb => (List.nodup_append.mp h).2.2 x hx x hb rfl

theorem dfsVisit_spec {dom : Nat → Nat} {Q : Nat → Prop} {ch : Nat → List Nat}
    (hch : ∀ c d, d ∈ ch c → dom d = c ∧ Q d) :
    ∀ n c s s', dfsVisit ch n c s = .ok s' → c ∉ s.seen → s.seen.Nodup → ∃ N, VisitSpec dom Q c s s' N := by
  intro n
  induction n with
  | zero => intro c s s' h; simp [dfsVisit] at h
  | succ n ih =>
    intro c s s' h hc hnd
    let s1 : Dfs := { s with pre := upd s.pre c s.clock, clock := s.clock + 1, seen := s.seen ++ [c] }
    let f := fun (t : Dfs) (d : Nat) => if d ∈ t.seen then (Except.ok t : E Dfs) else dfsVisit ch n d t
    have hfold : ∀ (l : List Nat) (t t2 : Dfs) (M : List Nat), (∀ d ∈ l, d ∈ ch c) → FoldSpec dom Q c s1 t M →
        l.foldlM f t = .ok t2 → ∃ M', FoldSpec dom Q c s1 t2 M' := by
      intro l
      induction l with
      | nil => intro t t2 M _ hM h; simp at h; cases h; exact ⟨M, hM⟩
      | cons d l ihl =>
        intro t t2 M hl hM h
        rw [List.foldlM_cons] at h
        cases hfd : f t d with
        | error e => rw [hfd] at h; cases h
        | ok t' =>
          rw [hfd] at h
          simp only [bind, Except.bind] at h
          suffices hstep : ∃ M', FoldSpec dom Q c s1 t' M' by
            obtain ⟨M', hM'⟩ := hstep
            exact ihl t' t2 M' (fun d' hd' => hl d' (by simp [hd'])) hM' h
          simp only [f] at hfd
          by_cases hds : d ∈ t.seen
          · rw [iteT hds] at hfd; cases hfd; exact ⟨M, hM⟩
          · rw [iteF hds] at hfd
            obtain ⟨Nd, hV⟩ := ih d t t' hfd hds hM.nodup
            have ⟨hdc, hQd⟩ := hch c d (hl d (by simp))
            have hdisj : ∀ x ∈ M, x ∉ d :: Nd := by
              intro x hx
              have h2 := hV.nodup; rw [hV.seen] at h2
              exact not_mem_of_nodup_append h2 (by rw [hM.seen]; simp [hx])
            have hdc' : t.clock ≤ t'.pre d ∧ t'.pre d < t'.post d ∧ t'.post d < t'.clock := hV.ivl d (by simp)
            refine ⟨M ++ d :: Nd, ?_, hV.nodup, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hV.seen, hM.seen]; simp
            · intro x hx
              simp at hx
              have h1 := hV.keep x (by simp; exact ⟨hx.2.1, hx.2.2⟩)
              have h2 := hM.keep x hx.1
              exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
            · have := hM.clock; omega
            · intro x hx
              simp only [List.mem_append] at hx
              rcases hx with hx | hx
              · have ⟨k1, k2⟩ := hV.keep x (hdisj x hx)
                have := hM.ivl x hx; rw [k1, k2]; omega
              · have := hV.ivl x hx; have := hM.clock; omega
            · intro x hx
              simp only [List.mem_append] at hx
              rcases hx with hx | hx
              · refine ⟨?_, (hM.par x hx).2⟩
                rcases (hM.par x hx).1 with h | ⟨hm, h1, h2⟩
                · exact .inl h
                · have ⟨k1, k2⟩ := hV.keep x (hdisj x hx)
                  have ⟨k3, k4⟩ := hV.keep (dom x) (hdisj _ hm)
                  refine .inr ⟨by simp [hm], ?_, ?_⟩ <;> omega
              · simp at hx
                rcases hx with rfl | hx
                · exact ⟨.inl hdc, hQd⟩
                · have ⟨⟨hm, h1, h2⟩, hq⟩ := hV.par x hx
                  exact ⟨.inr ⟨List.mem_append_right M hm, h1, h2⟩, hq⟩
            · intro x hx y hy h1 h2
              simp only [List.mem_append] at hx hy
              rcases hx with hx | hx <;> rcases hy with hy | hy
              · have ⟨k1, k2⟩ := hV.keep x (hdisj x hx)
                have ⟨k3, k4⟩ := hV.keep y (hdisj y hy)
                exact hM.lam x hx y hy (by omega) (by omega)
              · have ⟨k1, k2⟩ := hV.keep x (hdisj x hx)
                have := hM.ivl x hx; have := hV.ivl y hy; omega
              · have ⟨k3, k4⟩ := hV.keep y (hdisj y hy)
                have := hM.ivl y hy; have := hV.ivl x hx; omega
              · exact hV.lam x hx y hy h1 h2
            · intro x hx
              simp only [List.mem_append] at hx
              rcases hx with hx | hx
              · exact hM.anc x hx
              · exact (Anc.up (by rw [hdc]; exact .refl c)).trans (hV.anc x hx)
    -- unfold the visit
    simp only [dfsVisit] at h
    cases hf : (ch c).foldlM f s1 with
    | error e =>
      simp only [f, s1] at hf
      rw [hf] at h; cases h
    | ok s2 =>
      simp only [f, s1] at hf
      rw [hf] at h
      simp only [bind, Except.bind, pure, Except.pure] at h
      cases h
      have hnd1 : (s.seen ++ [c]).Nodup := by
        rw [List.nodup_append]; refine ⟨hnd, by simp, ?_⟩; intro a ha b hb e; simp at hb; subst hb; subst e; exact hc ha
      have h0 : FoldSpec dom Q c s1 s1 [] :=
        ⟨by simp, hnd1, fun _ _ => ⟨rfl, rfl⟩, Nat.le_refl _, by simp, by simp, by simp, by simp⟩
      obtain ⟨M, hM⟩ := hfold (ch c) s1 s2 [] (fun _ h => h) h0 hf
      have hcM : c ∉ M := by
        have := hM.nodup; rw [hM.seen] at this
        exact not_mem_of_nodup_append this (by simp [s1])
      have hpreM : ∀ x ∈ M, x ≠ c := fun x hx e => hcM (e ▸ hx)
      have hs1c : s1.clock = s.clock + 1 := rfl
      have hc2 : s2.pre c = s.clock := by rw [(hM.keep c hcM).1]; simp [s1]
      refine ⟨M, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only; rw [hM.seen]; simp [s1]
      · exact hM.nodup
      · intro x hx
        simp at hx
        have ⟨k1, k2⟩ := hM.keep x hx.2
        simp only
        rw [upd_other _ _ hx.1, k1, k2]
        simp [s1, upd_other _ _ hx.1]
      · exact hc2
      · simp
      · intro x hx
        simp at hx
        have := hM.clock
        rcases hx with rfl | hx
        · simp; omega
        · have := hM.ivl x hx
          simp only; rw [upd_other _ _ (hpreM x hx)]; omega
      · intro x hx
        have ⟨hp, hq⟩ := hM.par x hx
        refine ⟨?_, hq⟩
        simp only
        rw [upd_other _ _ (hpreM x hx)]
        have := hM.ivl x hx
        rcases hp with hd | ⟨hm, h1, h2⟩
        · rw [hd]; simp; omega
        · rw [upd_other _ _ (hpreM _ hm)]; exact ⟨by simp [hm], h1, h2⟩
      · intro x hx y hy h1 h2
        simp only at h1 h2
        simp at hx hy
        rcases hy with rfl | hy
        · rcases hx with rfl | hx
          · exact .refl _
          · exact hM.anc x hx
        · rcases hx with rfl | hx
          · have := hM.ivl y hy; have := hM.clock; omega
          · rw [upd_other _ _ (hpreM x hx), upd_other _ _ (hpreM y hy)] at h2
            exact hM.lam x hx y hy h1 h2
      · intro x hx
        simp at hx
        rcases hx with rfl | hx
        · exact .refl _
        · exact hM.anc x hx

end Checked
