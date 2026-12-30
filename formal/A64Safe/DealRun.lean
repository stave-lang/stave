import A64Run.Out

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe

open A64 A64Run

def valsOnly (as : List Given) : Bool := as.all fun a => match a with | .own _ _ => false | .val _ _ => true

theorem cell_val {M z : Mem} {vs : List Got} {c : Nat × Nat × Width} {v : Got} (h : cellAt M z vs c = some v) : v.isVal = true := by
  unfold cellAt at h
  split at h
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
  · cases h

theorem cells_val {M z : Mem} {vs : List Got} : ∀ {cs : List (Nat × Nat × Width)} {l : List Got}, cellsAt M z vs cs = some l → ∀ g ∈ l, g.isVal = true
  | [], l, h, g, hg => by cases h; cases hg
  | c :: t, l, h, g, hg => by
    unfold cellsAt at h
    obtain ⟨v, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨l', h3, rfl⟩ := Option.map_eq_some_iff.1 h2
    rcases List.mem_cons.1 hg with rfl | hg
    · exact cell_val h1
    · exact cells_val h3 g hg

theorem all_val {D : Deal} {M z : Mem} {ρ : Env} {as : List Given} {vs : List Got} (ha : valsOnly as = true)
    (h : D.all M z (as.map (Given.ev ρ)) = some vs) : ∀ g ∈ vs, g.isVal = true := by
  unfold Deal.all at h
  obtain ⟨l, h1, rfl⟩ := Option.map_eq_some_iff.1 h
  intro g hg
  rcases List.mem_append.1 hg with hg | hg
  · obtain ⟨a, h2, rfl⟩ := List.mem_map.1 hg
    have h3 := List.all_eq_true.1 ha a h2
    cases a with
    | val w e => rfl
    | own n e => cases h3
  · exact cells_val h1 g hg

theorem argAt_val {vs : List Got} (h : ∀ g ∈ vs, g.isVal = true) (i : Nat) : (argAt vs i).isVal = true := by
  unfold argAt
  rw [List.getD_eq_getElem?_getD]
  cases hg : vs[i]? with
  | none => rfl
  | some g => exact h g (List.mem_of_getElem? hg)

theorem own_same {D : Deal} {M z : Mem} {vs : List Got} {up : Nat} {a : Answer} (h : ∀ g ∈ vs, g.isVal = true) : D.own M z vs up a = z := by
  funext x
  have h1 : (D.writes M z vs a.r).find? (ownHit x) = none := by
    rw [List.find?_eq_none]
    intro w hw
    obtain ⟨p, _, h2⟩ := List.mem_filterMap.1 hw
    unfold Span.write at h2
    split at h2
    · have h3 := argAt_val h p.at_
      dsimp only at h2
      split at h2
      · cases h2; exact Bool.false_ne_true
      · rename_i e; rw [e] at h3; cases h3
      · cases h2
    · cases h2
  unfold Deal.own
  rw [h1]

theorem own_ok {D : Deal} {M z : Mem} {vs : List Got} (h : ∀ g ∈ vs, g.isVal = true) : D.ownOk M z vs = true := by
  have h0 (i n : Nat) (o : BitVec 64) : argAt vs i ≠ .own n o := fun e => by
    have h1 := argAt_val h i
    rw [e] at h1
    cases h1
  unfold Deal.ownOk
  rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true, List.all_eq_true, List.all_eq_true]
  refine ⟨⟨fun p _ => ?_, fun i _ => ?_⟩, fun x _ => ?_⟩
  · unfold Span.ownOk
    rw [Bool.or_eq_true]
    right
    split
    · rename_i hc; exact absurd hc (h0 _ _ _)
    · rfl
  · unfold ownStr
    split
    · rename_i hc; exact absurd hc (h0 _ _ _)
    · rfl
  · dsimp only
    split
    · unfold pairOk
      rw [Bool.or_eq_true]
      right
      split
      · rfl
      · rename_i hc _; exact absurd hc (h0 _ _ _)
      · rfl
    · rfl

theorem deal_run {pc g : Nat} {D : Deal} {up : Nat} {as : List Given} (ha : valsOnly as = true) (s : Now) :
    (∃ e, (Move.deal pc g D up as).run s = .error e ∧ (e = .outside pc ∨ e = .asked ∨ e = .gone pc ∧ D.gone = true)) ∨
      D.gone = false ∧ ∃ (x : Answer) (M : Mem) (t : List Answer) (hp : HeapB), (Move.deal pc g D up as).run s =
        .ok ⟨s.n + 2, (s.ρ.set s.n (.x x.r)).set (s.n + 1) (.x x.d), M, t, s.z, hp⟩ := by
  unfold Move.run
  dsimp only
  cases h1 : D.all s.M s.z (as.map (Given.ev s.ρ)) with
  | none => exact .inl ⟨_, rfl, .inl rfl⟩
  | some vs =>
    dsimp only
    rw [ite_eq_left (own_ok (all_val ha h1))]
    split
    · split
      · rename_i hg; exact .inl ⟨_, rfl, .inr (.inr ⟨rfl, hg⟩)⟩
      · rename_i hg
        cases s.ans with
        | nil => exact .inl ⟨_, rfl, .inr (.inl rfl)⟩
        | cons a t =>
          dsimp only
          split
          · exact .inr ⟨Bool.eq_false_iff.2 hg, a, _, t, _, by rw [own_same (all_val ha h1)]⟩
          · exact .inl ⟨_, rfl, .inr (.inl rfl)⟩
    · exact .inl ⟨_, rfl, .inl rfl⟩

end A64Safe
