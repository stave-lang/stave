import PtxThreads.Write

namespace PtxThreads.Core

variable {n : Nat} {Loc Byte Key W A : Type}

inductive Solo (C : Core n Loc Byte Key W A) (said : Key → Option A) :
    C.L → (Loc → Option Byte) → C.L → (Loc → Option Byte) → Prop where
  | here {l : C.L} {m : Loc → Option Byte} : Solo C said l m l m
  | own {l l1 l2 : C.L} {m m1 m2 : Loc → Option Byte} : C.view l = .go → C.step l m = some (l1, m1) →
      Solo C said l1 m1 l2 m2 → Solo C said l m l2 m2
  | pass {l l1 l2 : C.L} {m m2 : Loc → Option Byte} {r : Req n Key W} {w : A} : C.view l = .ask r →
      said r.key = some w → C.take l w = some l1 → Solo C said l1 m l2 m2 → Solo C said l m l2 m2

variable {C : Core n Loc Byte Key W A} {said : Key → Option A}

theorem Solo.one_end {l a b : C.L} {m m1 m2 : Loc → Option Byte} (h : Solo C said l m a m1) (k : Solo C said l m b m2)
    (ha : C.view a = .fin) (hb : C.view b = .fin) : a = b ∧ m1 = m2 := by
  induction h with
  | here =>
    cases k with
    | here => exact ⟨rfl, rfl⟩
    | own v _ _ => rw [ha] at v; cases v
    | pass v _ _ _ => rw [ha] at v; cases v
  | own v s _ ih =>
    cases k with
    | here => rw [hb] at v; cases v
    | own _ s' k => rw [s] at s'; cases s'; exact ih k ha
    | pass v' _ _ _ => rw [v] at v'; cases v'
  | pass v g t _ ih =>
    cases k with
    | here => rw [hb] at v; cases v
    | own v' _ _ => rw [v] at v'; cases v'
    | pass v' g' t' k =>
      rw [v] at v'; cases v'
      rw [g] at g'; cases g'
      rw [t] at t'; cases t'
      exact ih k ha

def Fixed (O : C.Owned) (said : Key → Option A) : Prop :=
  ∀ i l r, O.ok i l → C.view l = .ask r → ∀ ws a, C.answer r.key ws i = some a → said r.key = some a

theorem step_mem (O : C.Owned) {b b' : Block C.machine} {a : Lab n} (ho : O.All b) (s : Step C.machine b a b') {i : Fin n}
    (hi : a ≠ .own i) {x : Loc} (hx : ∀ j, j ≠ i → ¬ O.mine j x) : b'.mem x = b.mem x := by
  cases s with
  | @own k l l' m' t _ o =>
    have ne : k ≠ i := fun e => hi (by rw [e])
    exact C.still o x (fun hw => hx k ne (O.writes k l x (ho k l t) hw))
  | fin _ _ => rfl
  | meet _ _ _ _ _ => rfl

theorem ended_mem (O : C.Owned) {b c : Block C.machine} {ks : List (Lab n)} (h : Run C.machine b ks c) (ho : O.All b)
    {i : Fin n} (t : b.thr i = none) {x : Loc} (hx : ∀ j, j ≠ i → ¬ O.mine j x) : c.thr i = none ∧ c.mem x = b.mem x := by
  induction h with
  | nil => exact ⟨t, rfl⟩
  | @cons b b' _ a _ s _ ih =>
    have ne : a ≠ .own i := by
      rintro rfl
      cases s with
      | own t' _ _ => rw [t] at t'; cases t'
    obtain ⟨h1, h2⟩ := ih (O.keeps ho s) (ended_stays (.cons s .nil) t)
    exact ⟨h1, h2.trans (step_mem O ho s ne hx)⟩

theorem unowned_mem (O : C.Owned) {b c : Block C.machine} {ks : List (Lab n)} (h : Run C.machine b ks c) (ho : O.All b)
    {x : Loc} (hx : ∀ j, ¬ O.mine j x) : c.mem x = b.mem x := by
  induction h with
  | nil => rfl
  | @cons b b' _ a _ s _ ih =>
    refine (ih (O.keeps ho s)).trans ?_
    cases s with
    | @own k l l' m' t _ o => exact C.still o x (fun hw => hx k (O.writes k l x (ho k l t) hw))
    | fin _ _ => rfl
    | meet _ _ _ _ _ => rfl

theorem as_alone (O : C.Owned) (hf : Fixed O said) {b c : Block C.machine} {ks : List (Lab n)} (h : Run C.machine b ks c)
    (ho : O.All b) {i : Fin n} : ∀ {l : C.L} {m : Loc → Option Byte}, b.thr i = some l →
      (∀ x, (∀ j, j ≠ i → ¬ O.mine j x) → m x = b.mem x) →
      ∃ l' m', Solo C said l m l' m' ∧ (c.thr i = some l' ∨ c.thr i = none ∧ C.view l' = .fin) ∧
        ∀ x, (∀ j, j ≠ i → ¬ O.mine j x) → c.mem x = m' x := by
  induction h with
  | nil => intro l m t hm; exact ⟨l, m, .here, .inl t, fun x hx => (hm x hx).symm⟩
  | @cons b b' c a ks s hr ih =>
    intro l m t hm
    have hb := O.keeps ho s
    have okl := ho i l t
    by_cases e : a = .own i
    · subst e
      cases s with
      | @own _ l0 l1 m1 t0 g o =>
        cases Option.some.inj (t0.symm.trans t)
        obtain ⟨m1', s1, e1⟩ := C.sees (show C.step l b.mem = some (l1, m1) from o) (m' := m) (fun x hx => hm x (fun j ne hj => by
          rcases hx with hx | hx
          · exact O.reads i l x okl hx j ne hj
          · exact O.apart j i x ne hj (O.writes i l x okl hx)))
        obtain ⟨l', m', h1, h2, h3⟩ := ih hb (l := l1) (m := m1') (over_same (g := fun _ => some l1) one_self) (fun x hx => by
          rcases Classical.em (C.writes l x) with hw | hw
          · exact e1 x hw
          · exact (C.still s1 x hw).trans ((hm x hx).trans (C.still o x hw).symm))
        exact ⟨l', m', .own (stand_go.1 g) s1 h1, h2, h3⟩
    · have same : ∀ x, (∀ j, j ≠ i → ¬ O.mine j x) → m x = b'.mem x := fun x hx =>
        (hm x hx).trans (step_mem O ho s e hx).symm
      rcases Classical.em (In b a i) with hin | hin
      · cases s with
        | own t0 g o => cases hin; exact absurd rfl e
        | @fin k l0 t0 g =>
          cases hin
          cases Option.some.inj (t0.symm.trans t)
          have t1 : over (one i) (fun _ => none) b.thr i = none := over_same (g := fun _ => none) one_self
          exact ⟨l, m, .here, .inr ⟨ended_stays hr t1, stand_fin.1 g⟩, fun x hx =>
            (ended_mem O hr hb t1 hx).2.trans (hm x hx).symm⟩
        | @meet k l0 who cl g t0 st w hr' hg =>
          have hl : alive who b.thr i = true := by
            obtain ⟨l2, who2, c2, u1, u2, u3⟩ := hin
            cases Option.some.inj (t0.symm.trans u1)
            cases st.symm.trans u2
            exact u3
          have hw : who i = true := (alive_iff.1 hl).1
          obtain ⟨r, v, _⟩ := stand_meet.1 (hr' i l hw t)
          have hg : C.meet who (only who b.thr) = some g := hg
          unfold meet at hg
          split at hg
          · rename_i fits
            cases hg
            have hi : only who b.thr i = some l := (over_same (g := b.thr) hw).trans t
            have e1 := gives_ask hi v
            obtain ⟨l1, h1⟩ := Option.ne_none_iff_exists'.1 (fits.2.1 i l hi)
            obtain ⟨w1, h2, h3⟩ := Option.bind_eq_some_iff.1 (e1.symm.trans h1)
            have t1 : over (alive who b.thr) (C.gives (only who b.thr)) b.thr i = some l1 := (over_same (g := C.gives (only who b.thr)) hl).trans h1
            obtain ⟨l', m', k1, k2, k3⟩ := ih hb (l := l1) (m := m) t1 same
            exact ⟨l', m', .pass v (hf i l r okl v _ _ h2) h3 k1, k2, k3⟩
          · cases hg
      · exact ih hb ((step_other s hin).trans t) same

theorem launch_alone (O : C.Owned) (hf : Fixed O said) {b c : Block C.machine} {ks : List (Lab n)}
    (h : Run C.machine b ks c) (fc : Final c) (ho : O.All b) {i : Fin n} {l l' : C.L} {m' : Loc → Option Byte}
    (t : b.thr i = some l) (s : Solo C said l b.mem l' m') (e : C.view l' = .fin) :
    ∀ x, (∀ j, j ≠ i → ¬ O.mine j x) → c.mem x = m' x := by
  obtain ⟨u, mu, s1, h1, h2⟩ := as_alone O hf h ho t (fun _ _ => rfl)
  have eu : C.view u = .fin := by
    rcases h1 with h1 | h1
    · cases (fc i).symm.trans h1
    · exact h1.2
  obtain ⟨_, rfl⟩ := s.one_end s1 e eu
  exact h2

end PtxThreads.Core
