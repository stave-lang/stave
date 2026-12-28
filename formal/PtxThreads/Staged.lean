import PtxThreads.Barrier

namespace PtxThreads

variable {n : Nat} {Loc Byte Key W A : Type}

namespace Core

def bump (s : Fin n → Nat) (who : Fin n → Bool) : Fin n → Nat := fun j => if who j then s j + 1 else s j

structure Staged (C : Core n Loc Byte Key W A) where
  last : Nat
  code : Fin n → Nat → C.L
  mem : (Fin n → Nat) → Loc → Option Byte
  team : Nat → Fin n → Option (Fin n → Bool)
  self : ∀ {k i G}, team k i = some G → G i = true
  part : ∀ {k i j G}, team k i = some G → G j = true → team k j = some G
  go : ∀ {k i}, k < last → team k i = none → C.view (code i k) = .go
  asks : ∀ {k i G}, k < last → team k i = some G → ∃ r, C.view (code i k) = .ask r ∧ r.who = G
  alike : ∀ {k G i j r r'}, k < last → team k i = some G → G j = true → C.view (code i k) = .ask r →
    C.view (code j k) = .ask r' → r'.clear = r.clear ∧ r'.key = r.key
  ends : ∀ i, C.view (code i last) = .fin
  own : ∀ {k} (s : Fin n → Nat) (i : Fin n), (∀ k' i G, k' < last → team k' i = some G → ∀ j, G j = true → k' < s i → k' < s j) →
    k < last → team k i = none → s i = k → C.step (code i k) (mem s) = some (code i (k + 1), mem (bump s (one i)))
  gives : ∀ {k G} (s : Fin n → Nat) (i : Fin n), k < last → team k i = some G →
    (∀ j, G j = true → s j = k) → ∀ f : Fin n → Option C.L, (∀ j, G j = true → f j = some (code j k)) →
    (∀ j, G j = false → f j = none) → (∀ j, G j = true → C.gives f j = some (code j (k + 1))) ∧ mem (bump s G) = mem s
  fins : ∀ (s : Fin n → Nat) (i : Fin n), s i = last → mem (bump s (one i)) = mem s

namespace Staged

variable {C : Core n Loc Byte Key W A} (T : C.Staged)

def Even (s : Fin n → Nat) : Prop :=
  (∀ i, s i ≤ T.last + 1) ∧
    ∀ k i G, k < T.last → T.team k i = some G → ∀ j, G j = true → k < s i → k < s j

def block (s : Fin n → Nat) : Block C.machine :=
  ⟨fun i => if s i ≤ T.last then some (T.code i (s i)) else none, T.mem s⟩

theorem thr_iff {s : Fin n → Nat} {i : Fin n} {l : C.L} :
    (T.block s).thr i = some l ↔ s i ≤ T.last ∧ l = T.code i (s i) := by
  show (if s i ≤ T.last then some (T.code i (s i)) else none) = some l ↔ _
  split
  · rename_i h
    simp only [h, true_and, Option.some.injEq]
    exact ⟨Eq.symm, Eq.symm⟩
  · rename_i h; simp [h]

theorem even_start : T.Even (fun _ => 0) := ⟨fun _ => Nat.zero_le _, fun _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩

theorem even_own {s : Fin n → Nat} (h : T.Even s) {i : Fin n} (hk : s i ≤ T.last)
    (hn : s i < T.last → T.team (s i) i = none) : T.Even (bump s (one i)) := by
  refine ⟨fun j => ?_, fun k x G hk' hG y hxy hx => ?_⟩
  · have := h.1 j
    unfold bump; split
    · rename_i e; cases one_iff.1 e; omega
    · exact this
  · have mono : s y ≤ bump s (one i) y := by unfold bump; split <;> omega
    by_cases e : k < s x
    · exact Nat.lt_of_lt_of_le (h.2 k x G hk' hG y hxy e) mono
    · exfalso
      unfold bump at hx
      split at hx
      · rename_i e1
        have e2 := one_iff.1 e1
        rw [e2] at hx e
        have e3 : k = s i := by omega
        rw [e2, e3, hn (by omega)] at hG; cases hG
      · exact e hx

theorem even_meet {s : Fin n → Nat} (h : T.Even s) {k : Nat} {i : Fin n} {G : Fin n → Bool} (hk : k < T.last)
    (hG : T.team k i = some G) (hs : ∀ j, G j = true → s j = k) : T.Even (bump s G) := by
  refine ⟨fun j => ?_, fun k' x G' hk' hG' y hxy hx => ?_⟩
  · have := h.1 j
    unfold bump; split
    · rename_i e; have := hs j e; omega
    · exact this
  · have mono : s y ≤ bump s G y := by unfold bump; split <;> omega
    by_cases e : k' < s x
    · exact Nat.lt_of_lt_of_le (h.2 k' x G' hk' hG' y hxy e) mono
    · unfold bump at hx
      split at hx
      · rename_i e1
        have e2 := hs x e1
        have : k' = k := by omega
        subst this
        cases (T.part hG e1).symm.trans hG'
        have gy : G y = true := hxy
        unfold bump
        rw [gy, hs y gy]
        simp
      · exact absurd hx e

theorem over_code {s : Fin n → Nat} {who : Fin n → Bool} {g : Fin n → Option C.L}
    (h : ∀ j, who j = true → g j = if s j + 1 ≤ T.last then some (T.code j (s j + 1)) else none) :
    over who g (T.block s).thr = fun j => if bump s who j ≤ T.last then some (T.code j (bump s who j)) else none := by
  funext j
  cases hj : who j
  · refine (over_other hj).trans ?_
    simp [block, bump, hj]
    rfl
  · refine (over_same hj).trans ((h j hj).trans ?_)
    simp [bump, hj]

theorem keep {s : Fin n → Nat} (h : T.Even s) {a : Lab n} {b : Block C.machine}
    (st : Step C.machine (T.block s) a b) : ∃ s', T.Even s' ∧ b = T.block s' ∧ ∃ who i, s' = bump s who ∧ who i = true := by
  cases st with
  | @own i l l' m' t g o =>
    obtain ⟨hk, rfl⟩ := T.thr_iff.1 t
    rw [stand_go] at g
    have lt : s i < T.last := by
      rcases Nat.lt_or_ge (s i) T.last with h | h
      · exact h
      · have e : s i = T.last := Nat.le_antisymm hk h
        rw [e, T.ends] at g; cases g
    have tn : T.team (s i) i = none := by
      cases hG : T.team (s i) i with
      | none => rfl
      | some G => obtain ⟨r, v, _⟩ := T.asks lt hG; rw [g] at v; cases v
    have o' := T.own s i h.2 lt tn rfl
    have e := (show C.step (T.code i (s i)) (T.mem s) = some (l', m') from o).symm.trans o'
    cases e
    refine ⟨bump s (one i), T.even_own h hk (fun _ => tn), ?_, one i, i, rfl, one_self⟩
    refine ext (T.over_code (fun j hj => ?_)) rfl
    cases one_iff.1 hj
    exact (ite_eq_left (Nat.succ_le_of_lt lt)).symm
  | @fin i l t g =>
    obtain ⟨hk, rfl⟩ := T.thr_iff.1 t
    rw [stand_fin] at g
    have e : s i = T.last := by
      rcases Nat.lt_or_ge (s i) T.last with h | h
      · exfalso
        cases hG : T.team (s i) i with
        | none => rw [T.go h hG] at g; cases g
        | some G => obtain ⟨r, v, _⟩ := T.asks h hG; rw [g] at v; cases v
      · exact Nat.le_antisymm hk h
    refine ⟨bump s (one i), T.even_own h hk (fun h => by omega), ?_, one i, i, rfl, one_self⟩
    refine ext (T.over_code (fun j hj => ?_)) (T.fins s i e).symm
    cases one_iff.1 hj
    exact (ite_eq_right (by omega)).symm
  | @meet i l who c g t st w hr hg =>
    obtain ⟨hk, rfl⟩ := T.thr_iff.1 t
    obtain ⟨r, v, rw_, _⟩ := stand_meet.1 st
    have lt : s i < T.last := by
      rcases Nat.lt_or_ge (s i) T.last with h | h
      · exact h
      · have e : s i = T.last := Nat.le_antisymm hk h
        rw [e, T.ends] at v; cases v
    obtain ⟨G, hG⟩ : ∃ G, T.team (s i) i = some G := by
      cases hG : T.team (s i) i with
      | none => rw [T.go lt hG] at v; cases v
      | some G => exact ⟨G, rfl⟩
    obtain ⟨r1, v1, w1⟩ := T.asks lt hG
    cases v.symm.trans v1
    have hw : G = who := w1.symm.trans rw_
    subst hw
    have all : ∀ j, G j = true → s j = s i := by
      intro j hj
      have up : s i ≤ s j := by
        rcases Nat.lt_or_ge (s j) (s i) with hlt | hge
        · exfalso
          have hle : s j ≤ T.last := by omega
          have sj := hr j _ hj (T.thr_iff.2 ⟨hle, rfl⟩)
          obtain ⟨r2, v2, w2, _⟩ := stand_meet.1 sj
          have ltj : s j < T.last := by omega
          cases hG' : T.team (s j) j with
          | none => rw [T.go ltj hG'] at v2; cases v2
          | some G' =>
            obtain ⟨r3, v3, w3⟩ := T.asks ltj hG'
            cases v2.symm.trans v3
            have e : G' = G := w3.symm.trans w2
            subst e
            have hi' := T.self hG
            have := h.2 (s j) i G' ltj (T.part hG' hi') j (T.self hG') hlt
            omega
        · exact hge
      rcases Nat.lt_or_ge (s i) (s j) with hlt | hge
      · have := h.2 (s i) j G lt (T.part hG hj) i (T.self hG) hlt
        omega
      · omega
    have mask : alive G (T.block s).thr = G := by
      funext j
      cases hj : G j
      · simp [alive, hj]
      · have : (T.block s).thr j = some (T.code j (s j)) := T.thr_iff.2 ⟨by have := all j hj; omega, rfl⟩
        show (G j && ((T.block s).thr j).isSome) = true
        rw [this, hj]; rfl
    have hgv := T.gives s i lt hG all (only G (T.block s).thr)
      (fun j hj => (over_same hj).trans (T.thr_iff.2 ⟨by have := all j hj; omega, by rw [all j hj]⟩))
      (fun j hj => over_other hj)
    have hg' : g = C.gives (only G (T.block s).thr) := by
      have hg1 : C.meet G (only G (T.block s).thr) = some g := hg
      unfold meet at hg1
      split at hg1
      · exact (Option.some.inj hg1).symm
      · cases hg1
    subst hg'
    refine ⟨bump s G, T.even_meet h lt hG all, ?_, G, i, rfl, T.self hG⟩
    refine ext ?_ hgv.2.symm
    show over (alive G (T.block s).thr) _ (T.block s).thr = _
    rw [mask]
    refine T.over_code (fun j hj => ?_)
    rw [hgv.1 j hj, all j hj, ite_eq_left (Nat.succ_le_of_lt lt)]

theorem reach {s : Fin n → Nat} (h : T.Even s) {ks : List (Lab n)} {c : Block C.machine}
    (hr : Run C.machine (T.block s) ks c) : ∃ s', T.Even s' ∧ c = T.block s' := by
  generalize hb : T.block s = b at hr
  induction hr generalizing s with
  | nil => exact ⟨s, h, hb.symm⟩
  | cons st _ ih =>
    subst hb
    obtain ⟨s', h', e, _⟩ := T.keep h st
    exact ih h' e.symm

theorem result {ks : List (Lab n)} {c : Block C.machine} (hr : Run C.machine (T.block (fun _ => 0)) ks c)
    (hf : Final c) : c.mem = T.mem (fun _ => T.last + 1) := by
  obtain ⟨s, h, rfl⟩ := T.reach T.even_start hr
  have : s = fun _ => T.last + 1 := by
    funext i
    have h1 := h.1 i
    have h2 : (T.block s).thr i = none := hf i
    have h3 : ¬ s i ≤ T.last := by
      intro hle
      rw [T.thr_iff.2 ⟨hle, rfl⟩] at h2; cases h2
    omega
  rw [this]; rfl

theorem least {s : Fin n → Nat} (h : ∃ i, s i ≤ T.last) : ∃ i, s i ≤ T.last ∧ ∀ j, s i ≤ s j := by
  have : ∀ m, (∃ i, s i ≤ m) → ∃ i, s i ≤ m ∧ ∀ j, s i ≤ s j := by
    intro m
    induction m with
    | zero => rintro ⟨i, hi⟩; exact ⟨i, hi, fun j => by omega⟩
    | succ m ih =>
      rintro ⟨i, hi⟩
      by_cases hx : ∃ j, s j ≤ m
      · obtain ⟨j, h1, h2⟩ := ih hx; exact ⟨j, by omega, h2⟩
      · refine ⟨i, hi, fun j => ?_⟩
        have : ¬ s j ≤ m := fun hj => hx ⟨j, hj⟩
        omega
  exact this _ h

theorem moves {s : Fin n → Nat} (h : T.Even s) (hn : ∃ i, s i ≤ T.last) : ∃ a c, Step C.machine (T.block s) a c := by
  obtain ⟨i, hi, hmin⟩ := T.least hn
  have ti : (T.block s).thr i = some (T.code i (s i)) := T.thr_iff.2 ⟨hi, rfl⟩
  rcases Nat.lt_or_ge (s i) T.last with lt | ge
  · cases hG : T.team (s i) i with
    | none => exact ⟨_, _, .own ti (stand_go.2 (T.go lt hG)) (T.own s i h.2 lt hG rfl)⟩
    | some G =>
      have all : ∀ j, G j = true → s j = s i := by
        intro j hj
        rcases Nat.lt_or_ge (s i) (s j) with hlt | hge
        · have := h.2 (s i) j G lt (T.part hG hj) i (T.self hG) hlt
          omega
        · have := hmin j; omega
      have thr : ∀ j, G j = true → (T.block s).thr j = some (T.code j (s i)) := fun j hj =>
        T.thr_iff.2 ⟨by rw [all j hj]; exact hi, by rw [all j hj]⟩
      obtain ⟨r, v, w⟩ := T.asks lt hG
      have hgv := T.gives s i lt hG all (only G (T.block s).thr)
        (fun j hj => (over_same hj).trans (thr j hj)) (fun j hj => over_other hj)
      refine ⟨_, _, C.meets ti v (by rw [w]; exact T.self hG) ?_ ?_ (.inr ?_)⟩
      · intro j l' wj tj
        rw [w] at wj
        cases (thr j wj).symm.trans tj
        obtain ⟨r', v', w'⟩ := T.asks lt (T.part hG wj)
        obtain ⟨c1, k1⟩ := T.alike lt hG wj v v'
        exact ⟨r', v', by rw [w', w], c1, k1⟩
      · intro j l' wj _
        rw [w] at wj ⊢
        rw [hgv.1 j wj]; exact fun e => by cases e
      · intro j wj
        rw [w] at wj
        rw [thr j wj]; exact fun e => by cases e
  · have e : s i = T.last := Nat.le_antisymm hi ge
    exact ⟨_, _, .fin ti (stand_fin.2 (by rw [e]; exact T.ends i))⟩

theorem runs_on {ks : List (Lab n)} {c : Block C.machine} (hr : Run C.machine (T.block (fun _ => 0)) ks c) :
    Final c ∨ ∃ a c', Step C.machine c a c' := by
  obtain ⟨s, h, rfl⟩ := T.reach T.even_start hr
  by_cases hx : ∃ i, s i ≤ T.last
  · exact .inr (T.moves h hx)
  · refine .inl (fun i => ?_)
    show (if s i ≤ T.last then _ else none) = none
    exact ite_eq_right (fun hi => hx ⟨i, hi⟩)

end Staged

end Core

end PtxThreads
