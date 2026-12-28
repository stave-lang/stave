namespace PtxThreads

inductive Stand (n : Nat) where
  | go
  | fin
  | meet (who : Fin n → Bool) (clear : Bool)

structure Machine (n : Nat) where
  L : Type
  M : Type
  stand : L → Stand n
  own : L → M → Option (L × M)
  meet : (Fin n → Bool) → (Fin n → Option L) → Option (Fin n → Option L)
  indep : L → L → Prop
  symm : ∀ {a b}, indep a b → indep b a
  comm : ∀ {a b a' b' m m1 m2}, indep a b → own a m = some (a', m1) → own b m = some (b', m2) →
    ∃ m3, own b m1 = some (b', m3) ∧ own a m2 = some (a', m3)

structure Block {n : Nat} (K : Machine n) where
  thr : Fin n → Option K.L
  mem : K.M

inductive Lab (n : Nat) where
  | own (i : Fin n)
  | fin (i : Fin n)
  | meet (i : Fin n)
deriving DecidableEq, Repr

def over {n : Nat} {α : Type} (who : Fin n → Bool) (g t : Fin n → α) : Fin n → α :=
  fun j => if who j then g j else t j

def one {n : Nat} (i : Fin n) : Fin n → Bool := fun j => decide (j = i)

def only {n : Nat} {α : Type} (who : Fin n → Bool) (t : Fin n → Option α) : Fin n → Option α :=
  over who t (fun _ => none)

def alive {n : Nat} {α : Type} (who : Fin n → Bool) (t : Fin n → Option α) : Fin n → Bool :=
  fun j => who j && (t j).isSome

variable {n : Nat} {K : Machine n}

inductive Step (K : Machine n) : Block K → Lab n → Block K → Prop where
  | own {b : Block K} {i : Fin n} {l l' : K.L} {m' : K.M} : b.thr i = some l → K.stand l = .go →
      K.own l b.mem = some (l', m') → Step K b (.own i) ⟨over (one i) (fun _ => some l') b.thr, m'⟩
  | fin {b : Block K} {i : Fin n} {l : K.L} : b.thr i = some l → K.stand l = .fin →
      Step K b (.fin i) ⟨over (one i) (fun _ => none) b.thr, b.mem⟩
  | meet {b : Block K} {i : Fin n} {l : K.L} {who : Fin n → Bool} {c : Bool} {g : Fin n → Option K.L} :
      b.thr i = some l → K.stand l = .meet who c → who i = true →
      (∀ j l', who j = true → b.thr j = some l' → K.stand l' = .meet who c) →
      K.meet who (only who b.thr) = some g → Step K b (.meet i) ⟨over (alive who b.thr) g b.thr, b.mem⟩

inductive Run (K : Machine n) : Block K → List (Lab n) → Block K → Prop where
  | nil {b : Block K} : Run K b [] b
  | cons {b b' f : Block K} {a : Lab n} {ls : List (Lab n)} : Step K b a b' → Run K b' ls f → Run K b (a :: ls) f

def Final (b : Block K) : Prop := ∀ i, b.thr i = none

def Syncs (b : Block K) (a : Lab n) (i j : Fin n) : Prop :=
  ∃ k l who, a = .meet k ∧ b.thr k = some l ∧ K.stand l = .meet who true ∧
    alive who b.thr i = true ∧ alive who b.thr j = true

inductive Later (K : Machine n) (i j : Fin n) (l : K.L) : Block K → List (Lab n) → Prop where
  | here {b : Block K} {ls : List (Lab n)} : b.thr j = some l → Later K i j l b (.own j :: ls)
  | later {b b' : Block K} {a : Lab n} {ls : List (Lab n)} : Step K b a b' → ¬ Syncs b a i j →
      Later K i j l b' ls → Later K i j l b (a :: ls)

inductive Race (K : Machine n) : Block K → List (Lab n) → Prop where
  | here {b b' : Block K} {i j : Fin n} {l l' : K.L} {ls : List (Lab n)} : b.thr i = some l →
      Step K b (.own i) b' → j ≠ i → Later K i j l' b' ls → ¬ K.indep l l' → Race K b (.own i :: ls)
  | there {b b' : Block K} {a : Lab n} {ls : List (Lab n)} : Step K b a b' → Race K b' ls → Race K b (a :: ls)

inductive Clean (K : Machine n) : Block K → List (Lab n) → Block K → Prop where
  | nil {b : Block K} : Clean K b [] b
  | cons {b b' f : Block K} {a : Lab n} {ls : List (Lab n)} : Step K b a b' →
      (∀ i l j l', a = .own i → b.thr i = some l → j ≠ i → Later K i j l' b' ls → K.indep l l') →
      Clean K b' ls f → Clean K b (a :: ls) f

theorem Clean.run {b f : Block K} {ls : List (Lab n)} (h : Clean K b ls f) : Run K b ls f := by
  induction h with
  | nil => exact .nil
  | cons s _ _ ih => exact .cons s ih

theorem over_same {α : Type} {who : Fin n → Bool} {g t : Fin n → α} {j : Fin n} (h : who j = true) :
    over who g t j = g j := by simp [over, h]

theorem over_other {α : Type} {who : Fin n → Bool} {g t : Fin n → α} {j : Fin n} (h : who j = false) :
    over who g t j = t j := by simp [over, h]

theorem one_self {i : Fin n} : one i i = true := by simp [one]

theorem one_iff {i j : Fin n} : one i j = true ↔ j = i := by simp [one]

theorem one_not {i j : Fin n} (h : ¬ j = i) : one i j = false := by simp [one, h]

theorem over_comm {α : Type} {who who' : Fin n → Bool} {g g' t : Fin n → α}
    (h : ∀ j, who j = true → who' j = false) : over who g (over who' g' t) = over who' g' (over who g t) := by
  funext j
  cases hj : who j
  · simp [over, hj]
  · simp [over, hj, h j hj]

theorem alive_iff {α : Type} {who : Fin n → Bool} {t : Fin n → Option α} {j : Fin n} :
    alive who t j = true ↔ who j = true ∧ ∃ l, t j = some l := by
  simp [alive, Option.isSome_iff_exists]

theorem only_congr {α : Type} {who : Fin n → Bool} {t t' : Fin n → Option α}
    (h : ∀ j, who j = true → t j = t' j) : only who t = only who t' := by
  funext j
  cases hj : who j
  · simp [only, over, hj]
  · simp [only, over, hj, h j hj]

theorem step_det {b b1 b2 : Block K} {a : Lab n} (h1 : Step K b a b1) (h2 : Step K b a b2) : b1 = b2 := by
  cases h1 with
  | own t s o =>
    cases h2 with
    | own t' s' o' =>
      rw [t] at t'; cases t'; rw [o] at o'; cases o'; rfl
  | fin t s => cases h2 with | fin t' s' => rfl
  | meet t s w r g =>
    cases h2 with
    | meet t' s' w' r' g' =>
      rw [t] at t'; cases t'; rw [s] at s'; cases s'; rw [g] at g'; cases g'; rfl

theorem run_det {b f : Block K} {ls : List (Lab n)} (h1 : Run K b ls f) : ∀ {g : Block K}, Run K b ls g → f = g := by
  induction h1 with
  | nil => intro g h; cases h; rfl
  | cons s _ ih => intro g h; cases h with | cons s' r' => cases step_det s s'; exact ih r'

def In (b : Block K) (a : Lab n) (j : Fin n) : Prop :=
  match a with
  | .own i => j = i
  | .fin i => j = i
  | .meet i => ∃ l who c, b.thr i = some l ∧ K.stand l = .meet who c ∧ alive who b.thr j = true

theorem step_other {b b' : Block K} {a : Lab n} (h : Step K b a b') {j : Fin n} (hj : ¬ In b a j) :
    b'.thr j = b.thr j := by
  cases h with
  | own t s o => exact over_other (g := fun _ => _) (one_not hj)
  | fin t s => exact over_other (g := fun _ => _) (one_not hj)
  | @meet i l who c g t s w r g' =>
    refine over_other ?_
    cases hw : alive who b.thr j
    · rfl
    · exact absurd ⟨l, who, c, t, s, hw⟩ hj

theorem go_not_in {b b' : Block K} {a : Lab n} (h : Step K b a b') {j : Fin n} {l : K.L} (t : b.thr j = some l)
    (g : K.stand l = .go) (ha : a ≠ .own j) : ¬ In b a j := by
  intro hin
  cases h with
  | own t' s o => cases hin; exact ha rfl
  | fin t' s => cases hin; rw [t] at t'; cases t'; rw [g] at s; cases s
  | meet t' s w r g' =>
    obtain ⟨l1, who1, c1, h1, h2, h3⟩ := hin
    rw [t'] at h1; cases h1; rw [s] at h2; cases h2
    have := r j l (alive_iff.1 h3).1 t
    rw [g] at this; cases this

theorem syncs_in {b : Block K} {a : Lab n} {i j : Fin n} (h : Syncs b a i j) : In b a i ∧ In b a j := by
  obtain ⟨k, l, who, rfl, t, s, hi, hj⟩ := h
  exact ⟨⟨l, who, true, t, s, hi⟩, ⟨l, who, true, t, s, hj⟩⟩

theorem self_in {b b' : Block K} {a : Lab n} (h : Step K b a b') : ∃ i, In b a i ∧ (b.thr i).isSome := by
  cases h with
  | own t s o => exact ⟨_, rfl, by simp [t]⟩
  | fin t s => exact ⟨_, rfl, by simp [t]⟩
  | @meet i l who c g t s w r g' => exact ⟨i, ⟨l, who, c, t, s, alive_iff.2 ⟨w, l, t⟩⟩, by simp [t]⟩

theorem final_stop {b b' : Block K} {a : Lab n} (hf : Final b) (h : Step K b a b') : False := by
  obtain ⟨i, _, h⟩ := self_in h
  rw [hf i] at h; cases h

theorem split {b b1 b2 : Block K} {a c : Lab n} (h1 : Step K b a b1) (h2 : Step K b c b2) :
    (b1 = b2 ∧ ∀ i j, Syncs b c i j → Syncs b a i j) ∨ ∀ j, In b a j → ¬ In b c j := by
  rcases Classical.em (∃ j, In b a j ∧ In b c j) with ⟨j, ha, hc⟩ | hn
  · refine .inl ?_
    cases h1 with
    | own t s o =>
      cases ha
      by_cases e : c = .own j
      · subst e; exact ⟨step_det (.own t s o) h2, fun _ _ h => h⟩
      · exact absurd hc (go_not_in h2 t s e)
    | fin t s =>
      cases ha
      cases h2 with
      | own t' s' o' => cases hc; rw [t] at t'; cases t'; rw [s] at s'; cases s'
      | fin t' s' => cases hc; exact ⟨rfl, fun _ _ h => h⟩
      | meet t' s' w' r' g' =>
        obtain ⟨l1, who1, c1, e1, e2, e3⟩ := hc
        rw [t'] at e1; cases e1; rw [s'] at e2; cases e2
        have := r' j _ (alive_iff.1 e3).1 t
        rw [s] at this; cases this
    | @meet i l who cl g t s w r hg =>
      obtain ⟨l1, who1, c1, e1, e2, e3⟩ := ha
      rw [t] at e1; cases e1; rw [s] at e2; cases e2
      cases h2 with
      | own t' s' o' =>
        cases hc
        have := r j _ (alive_iff.1 e3).1 t'
        rw [s'] at this; cases this
      | fin t' s' =>
        cases hc
        have := r j _ (alive_iff.1 e3).1 t'
        rw [s'] at this; cases this
      | @meet i' l' who' cl' g' t' s' w' r' hg' =>
        obtain ⟨l2, who2, c2, d1, d2, d3⟩ := hc
        rw [t'] at d1; cases d1; rw [s'] at d2; cases d2
        have same : who = who' ∧ cl = cl' := by
          obtain ⟨m1, lj, hj⟩ := alive_iff.1 e3
          have x := r j lj m1 hj
          have y := r' j lj (alive_iff.1 d3).1 hj
          rw [x] at y; cases y; exact ⟨rfl, rfl⟩
        obtain ⟨rfl, rfl⟩ := same
        rw [hg] at hg'; cases hg'
        refine ⟨rfl, ?_⟩
        rintro x y ⟨k, lk, wk, ek, tk, sk, hx, hy⟩
        cases ek
        rw [t'] at tk; cases tk; rw [s'] at sk; cases sk
        exact ⟨i, l, who, rfl, t, s, hx, hy⟩
  · exact .inr (fun j ha hc => hn ⟨j, ha, hc⟩)

theorem in_live {b b' : Block K} {a : Lab n} (h : Step K b a b') {j : Fin n} (hj : In b a j) : b.thr j ≠ none := by
  cases h with
  | own t s o => cases hj; simp [t]
  | fin t s => cases hj; simp [t]
  | meet t s w r g =>
    obtain ⟨_, _, _, _, _, h3⟩ := hj
    obtain ⟨_, l, hl⟩ := alive_iff.1 h3
    simp [hl]

def Alike (b b' : Block K) (a : Lab n) : Prop :=
  ∀ j, b'.thr j = b.thr j ∨ (¬ In b a j ∧ b.thr j ≠ none)

theorem alike {b b2 : Block K} {a c : Lab n} (h2 : Step K b c b2) (hd : ∀ j, In b a j → ¬ In b c j) :
    Alike b b2 a := by
  intro j
  rcases Classical.em (In b c j) with h | h
  · exact .inr ⟨fun ha => hd j ha h, in_live h2 h⟩
  · exact .inl (step_other h2 h)

theorem alike_in {b b' : Block K} {a : Lab n} (h : Alike b b' a) {j : Fin n} (hj : In b a j) : b'.thr j = b.thr j := by
  rcases h j with h | h
  · exact h
  · exact absurd hj h.1

theorem quiet {b b1 : Block K} {a : Lab n} (h : Step K b a b1) (ha : ∀ i, a ≠ .own i) :
    ∃ who g, (∀ j, who j = true ↔ In b a j) ∧ b1 = ⟨over who g b.thr, b.mem⟩ ∧
      ∀ b' : Block K, Alike b b' a → Step K b' a ⟨over who g b'.thr, b'.mem⟩ := by
  cases h with
  | own t s o => exact absurd rfl (ha _)
  | @fin i l t s =>
    refine ⟨one i, fun _ => none, fun j => one_iff, rfl, fun b' hb => ?_⟩
    exact .fin ((alike_in hb (show In b (.fin i) i from rfl)).trans t) s
  | @meet i l who c g t s w r hg =>
    have hin : ∀ j, alive who b.thr j = true ↔ In b (.meet i) j := by
      intro j
      constructor
      · intro h; exact ⟨l, who, c, t, s, h⟩
      · rintro ⟨l', who', c', t', s', h⟩
        rw [t] at t'; cases t'; rw [s] at s'; cases s'; exact h
    refine ⟨alive who b.thr, g, hin, rfl, fun b' hb => ?_⟩
    have eq : ∀ j, who j = true → b'.thr j = b.thr j := by
      intro j hj
      rcases hb j with h | ⟨h1, h2⟩
      · exact h
      · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 h2
        exact absurd ((hin j).1 (alive_iff.2 ⟨hj, x, hx⟩)) h1
    have mask : alive who b.thr = alive who b'.thr := by
      funext j
      cases hj : who j
      · simp [alive, hj]
      · simp [alive, hj, eq j hj]
    rw [mask]
    refine .meet ((eq i w).trans t) s w (fun j l' hj h => r j l' hj ((eq j hj).symm.trans h)) ?_
    rw [only_congr eq]; exact hg

theorem ext {b b' : Block K} (h1 : b.thr = b'.thr) (h2 : b.mem = b'.mem) : b = b' := by
  cases b; cases b'; cases h1; cases h2; rfl

theorem in_same {b b' : Block K} {a : Lab n} (h : Alike b b' a) (hs : ∃ b1, Step K b a b1) (j : Fin n) :
    In b' a j ↔ In b a j := by
  obtain ⟨b1, hs⟩ := hs
  cases hs with
  | own t s o => exact Iff.rfl
  | fin t s => exact Iff.rfl
  | @meet i l who c g t s w r hg =>
    have ti : b'.thr i = b.thr i := alike_in h ⟨l, who, c, t, s, alive_iff.2 ⟨w, l, t⟩⟩
    have mask : alive who b'.thr j = true ↔ alive who b.thr j = true := by
      rcases h j with e | ⟨h1, h2⟩
      · simp [alive, e]
      · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 h2
        have hw : who j = false := by
          cases hw : who j
          · rfl
          · exact absurd ⟨l, who, c, t, s, alive_iff.2 ⟨hw, x, hx⟩⟩ h1
        simp [alive, hw]
    constructor
    · rintro ⟨l', who', c', t', s', h'⟩
      rw [ti, t] at t'; cases t'; rw [s] at s'; cases s'
      exact ⟨l, who, c, t, s, mask.1 h'⟩
    · rintro ⟨l', who', c', t', s', h'⟩
      rw [t] at t'; cases t'; rw [s] at s'; cases s'
      exact ⟨l, who, c, ti.trans t, s, mask.2 h'⟩

theorem syncs_same {b b' : Block K} {a : Lab n} (h : Alike b b' a) (hs : ∃ b1, Step K b a b1) (i j : Fin n) :
    Syncs b' a i j → Syncs b a i j := by
  intro hx
  have ⟨xi, xj⟩ := syncs_in hx
  have yi := (in_same h hs i).1 xi
  have yj := (in_same h hs j).1 xj
  obtain ⟨k, l, who, rfl, t, s, hi, hj⟩ := hx
  obtain ⟨l1, who1, c1, t1, s1, h1⟩ := yi
  obtain ⟨l2, who2, c2, t2, s2, h2⟩ := yj
  have e12 := t1.symm.trans t2
  cases Option.some.inj e12
  have e13 := s1.symm.trans s2
  injection e13 with e13 _
  subst e13
  have hk : In b (.meet k) k := by
    obtain ⟨b1, hs⟩ := hs
    cases hs with
    | meet t' s' w' r' g' => exact ⟨_, _, _, t', s', alive_iff.2 ⟨w', _, t'⟩⟩
  have e14 := t1.symm.trans ((alike_in h hk).symm.trans t)
  cases Option.some.inj e14
  have e15 := s1.symm.trans s
  injection e15 with e15 e16
  subst e15 e16
  exact ⟨k, _, _, rfl, t1, s1, h1, h2⟩

theorem syncs_back {b b' : Block K} {a : Lab n} (h : Alike b b' a) (hs : ∃ b1, Step K b a b1) (i j : Fin n) :
    Syncs b a i j → Syncs b' a i j := by
  intro hx
  have ⟨xi, xj⟩ := syncs_in hx
  obtain ⟨k, l, who, rfl, t, s, hi, hj⟩ := hx
  have hk : In b (.meet k) k := by
    obtain ⟨b1, hs⟩ := hs
    cases hs with
    | meet t' s' w' r' g' => exact ⟨_, _, _, t', s', alive_iff.2 ⟨w', _, t'⟩⟩
  refine ⟨k, l, who, rfl, (alike_in h hk).trans t, s, ?_, ?_⟩
  · simpa [alive, alike_in h xi] using hi
  · simpa [alive, alike_in h xj] using hj

theorem diamond {b b1 b2 : Block K} {a c : Lab n} (h1 : Step K b a b1) (h2 : Step K b c b2)
    (hd : ∀ j, In b a j → ¬ In b c j)
    (hi : ∀ i k l l', a = .own i → c = .own k → b.thr i = some l → b.thr k = some l' → K.indep l l') :
    ∃ b3, Step K b1 c b3 ∧ Step K b2 a b3 := by
  have a2 : Alike b b2 a := alike h2 hd
  have a1 : Alike b b1 c := alike h1 (fun j hc ha => hd j ha hc)
  rcases Classical.em (∃ i, a = .own i) with ⟨i, rfl⟩ | ha
  · cases h1 with
    | @own _ l l' m' t s o =>
      rcases Classical.em (∃ k, c = .own k) with ⟨k, rfl⟩ | hc
      · cases h2 with
        | @own _ q q' w' t' s' o' =>
          obtain ⟨m3, x, y⟩ := K.comm (hi i k l q rfl rfl t t') o o'
          have ne : ¬ k = i := fun e => hd i rfl e.symm
          have ne' : ¬ i = k := fun e => ne e.symm
          refine ⟨⟨over (one k) (fun _ => some q') (over (one i) (fun _ => some l') b.thr), m3⟩, ?_, ?_⟩
          · exact .own ((over_other (g := fun _ => _) (one_not ne)).trans t') s' x
          · rw [over_comm (fun j hj => by rw [one_iff.1 hj]; exact one_not ne)]
            exact .own ((over_other (g := fun _ => _) (one_not ne')).trans t) s y
      · obtain ⟨who, g, hin, rfl, hq⟩ := quiet h2 (fun k e => hc ⟨k, e⟩)
        refine ⟨_, hq _ a1, ?_⟩
        rw [over_comm (g := g) (fun j hj => by
          cases hx : one i j
          · rfl
          · cases one_iff.1 hx; exact absurd ((hin i).1 hj) (hd i rfl))]
        exact .own ((alike_in a2 (show In b (.own i) i from rfl)).trans t) s o
  · obtain ⟨who, g, hin, rfl, hq⟩ := quiet h1 (fun k e => ha ⟨k, e⟩)
    rcases Classical.em (∃ k, c = .own k) with ⟨k, rfl⟩ | hc
    · cases h2 with
      | @own _ q q' w' t' s' o' =>
        refine ⟨_, ?_, hq _ a2⟩
        rw [over_comm (g := g) (fun j hj => by
          cases hx : one k j
          · rfl
          · cases one_iff.1 hx; exact absurd rfl (hd k ((hin k).1 hj)))]
        exact .own ((alike_in a1 (show In b (.own k) k from rfl)).trans t') s' o'
    · obtain ⟨who', g', hin', rfl, hq'⟩ := quiet h2 (fun k e => hc ⟨k, e⟩)
      refine ⟨_, hq' _ a1, ?_⟩
      rw [over_comm (g := g') (fun j hj => by
        cases hx : who j
        · rfl
        · exact absurd ((hin' j).1 hj) (hd j ((hin j).1 hx)))]
      exact hq _ a2

theorem must {b f : Block K} {ls : List (Lab n)} (h : Run K b ls f) (hf : Final f) :
    ∀ {i : Fin n} {l : K.L}, b.thr i = some l → K.stand l = .go → ∀ k, Later K k i l b ls := by
  induction h with
  | nil => intro i l t; rw [hf i] at t; cases t
  | @cons b b' f a ls s r ih =>
    intro i l t g k
    by_cases e : a = .own i
    · subst e; exact .here t
    · have hn := go_not_in s t g e
      exact .later s (fun h => hn (syncs_in h).2) (ih hf ((step_other s hn).trans t) g k)

theorem front {b f : Block K} {ls : List (Lab n)} (h : Clean K b ls f) (hf : Final f) :
    ∀ {a : Lab n} {b1 : Block K}, Step K b a b1 → ∃ ls', ls.length = ls'.length + 1 ∧ Clean K b1 ls' f ∧
      ∀ i j l, ¬ Syncs b a i j → Later K i j l b1 ls' → Later K i j l b ls := by
  induction h with
  | nil => intro a b1 s; exact (final_stop hf s).elim
  | @cons b b' f c ls s free r ih =>
    intro a b1 ha
    rcases split ha s with ⟨rfl, hs⟩ | hd
    · exact ⟨ls, rfl, r, fun i j l hn hl => .later s (fun h => hn (hs i j h)) hl⟩
    · have a2 : Alike b b' a := alike s hd
      have a1 : Alike b b1 c := alike ha (fun j hc h => hd j h hc)
      obtain ⟨b3, s1, s2⟩ := diamond ha s hd (by
        intro i k l l' ea ec ti tk
        subst ea ec
        have ne : i ≠ k := fun e => hd i rfl e
        have g : K.stand l = .go := by
          cases ha with | own t' s' o' => rw [ti] at t'; cases t'; exact s'
        have t2 : b'.thr i = some l := (step_other s ne).trans ti
        exact K.symm (free k l' i l rfl tk ne (must r.run hf t2 g k)))
      obtain ⟨ls', hlen, hc, hl⟩ := ih hf s2
      refine ⟨c :: ls', by simp [hlen], .cons s1 ?_ hc, ?_⟩
      · intro i l j l' e t hne hla
        subst e
        have hin : In b (.own i) i := rfl
        refine free i l j l' rfl ((alike_in a1 hin).symm.trans t) hne (hl i j l' ?_ hla)
        intro hsy
        have := (syncs_in (syncs_same a2 ⟨_, ha⟩ i j hsy)).1
        exact hd i this rfl
      · intro i j l hn hla
        cases hla with
        | @here _ _ t =>
          have hin : In b (.own j) j := rfl
          exact .here ((alike_in a1 hin).symm.trans t)
        | later st hns hla' =>
          cases step_det s1 st
          refine .later s ?_ (hl i j l (fun h => hn (syncs_same a2 ⟨_, ha⟩ i j h)) hla')
          exact fun h => hns (syncs_back a1 ⟨_, s⟩ i j h)

theorem clean_split {b f : Block K} {ls : List (Lab n)} : Clean K b ls f ↔ Run K b ls f ∧ ¬ Race K b ls := by
  constructor
  · intro h
    refine ⟨h.run, ?_⟩
    induction h with
    | nil => intro r; cases r
    | cons s free _ ih =>
      intro r
      cases r with
      | here t st ne la hx => cases step_det s st; exact hx (free _ _ _ _ rfl t ne la)
      | there st r => cases step_det s st; exact ih r
  · rintro ⟨h, hr⟩
    induction h with
    | nil => exact .nil
    | cons s _ ih =>
      refine .cons s ?_ (ih (fun r => hr (.there s r)))
      rintro i l j l' rfl t ne la
      exact Classical.byContradiction (fun hx => hr (.here t s ne la hx))

theorem any_prefix {b f c : Block K} {ls ks : List (Lab n)} (h : Clean K b ls f) (hf : Final f)
    (hk : Run K b ks c) : ∃ rest, Clean K c rest f ∧ ls.length = ks.length + rest.length := by
  induction hk generalizing ls with
  | nil => exact ⟨ls, h, by simp⟩
  | cons s _ ih =>
    obtain ⟨ls', hlen, hc, _⟩ := front h hf s
    obtain ⟨rest, hr, hl⟩ := ih hc
    exact ⟨rest, hr, by simp only [List.length_cons]; omega⟩

theorem any_schedule {b f c : Block K} {ls ks : List (Lab n)} (h : Clean K b ls f) (hf : Final f)
    (hk : Run K b ks c) (hc : Final c) : c = f ∧ ks.length = ls.length := by
  obtain ⟨rest, hr, hl⟩ := any_prefix h hf hk
  cases hr with
  | nil => exact ⟨rfl, by simp at hl; exact hl.symm⟩
  | cons s _ _ => exact (final_stop hc s).elim

theorem no_longer {b f c : Block K} {ls ks : List (Lab n)} (h : Clean K b ls f) (hf : Final f)
    (hk : Run K b ks c) : ks.length ≤ ls.length := by
  obtain ⟨rest, _, hl⟩ := any_prefix h hf hk
  omega

theorem never_stuck {b f c : Block K} {ls ks : List (Lab n)} (h : Clean K b ls f) (hf : Final f)
    (hk : Run K b ks c) : Final c ∨ ∃ a c', Step K c a c' := by
  obtain ⟨rest, hr, _⟩ := any_prefix h hf hk
  cases hr with
  | nil => exact .inl hf
  | cons s _ _ => exact .inr ⟨_, _, s⟩

theorem free_pair {b f : Block K} {ls : List (Lab n)} (h : Clean K b ls f) (hf : Final f) : ∀ {i j : Fin n} {l l' : K.L},
    b.thr i = some l → K.stand l = .go → j ≠ i → Later K i j l' b ls → K.indep l l' := by
  induction h with
  | nil => intro i j l l' t; rw [hf i] at t; cases t
  | @cons b b' f a ls s free r ih =>
    intro i j l l' t g ne la
    by_cases e : a = .own i
    · subst e
      cases la with
      | here _ => exact absurd rfl ne
      | later s' _ la => cases step_det s s'; exact free i l j l' rfl t ne la
    · have t' : b'.thr i = some l := (step_other s (go_not_in s t g e)).trans t
      cases la with
      | here tj => exact K.symm (free j l' i l rfl tj (Ne.symm ne) (must r.run hf t' g j))
      | later s' _ la => cases step_det s s'; exact ih hf t' g ne la

theorem later_any {b f : Block K} {ls ks : List (Lab n)} (h : Clean K b ls f) (hf : Final f) {i j : Fin n} {l : K.L}
    {c : Block K} (hk : Run K b ks c) (la : Later K i j l b ks) : Later K i j l b ls := by
  induction hk generalizing ls with
  | nil => cases la
  | cons s _ ih =>
    cases la with
    | here t =>
      have g : K.stand l = .go := by
        cases s with | own t' s' _ => rw [t] at t'; cases t'; exact s'
      exact must h.run hf t g i
    | later s' ns la =>
      cases step_det s s'
      obtain ⟨ls', _, hc, hl⟩ := front h hf s
      exact hl i j l ns (ih hc la)

theorem clean_any {b f c : Block K} {ls ks : List (Lab n)} (h : Clean K b ls f) (hf : Final f)
    (hk : Run K b ks c) : Clean K b ks c := by
  induction hk generalizing ls with
  | nil => exact .nil
  | cons s r ih =>
    obtain ⟨ls', _, hc, hl⟩ := front h hf s
    refine .cons s ?_ (ih hc)
    rintro i l j l' rfl t ne la
    have g : K.stand l = .go := by
      cases s with | own t' s' _ => rw [t] at t'; cases t'; exact s'
    refine free_pair h hf t g ne (hl i j l' ?_ (later_any hc hf r la))
    rintro ⟨_, _, _, e, _⟩
    cases e

theorem race_any {b f c : Block K} {ls ks : List (Lab n)} (h : Run K b ls f) (hr : Race K b ls)
    (hk : Run K b ks c) (hc : Final c) : Race K b ks :=
  Classical.byContradiction fun no => (clean_split.1 (clean_any (clean_split.2 ⟨hk, no⟩) hc h)).2 hr

end PtxThreads
