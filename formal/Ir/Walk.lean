import Ir.Sim
set_option autoImplicit false

namespace Ir

variable {W : World} {I O : Module} {P : State → State → Prop}

structure Turn (W : World) (I O : Module) (Q : State → State → Prop) (K : State → State → Prop) (s t : State) : Prop where
  next : ∀ {c t'}, step W.toFixed O c t = .next t' → Q s t'
  fin : ∀ {c e}, step W.toFixed O c t = .fin e → (∃ e', Ends W I s [] e' ∧ e'.Less e) ∨ WrongBy W I s []
  ask : ∀ {c o as k}, step W.toFixed O c t = .ask o as k →
    (∃ s1 c' k', Runs W I s [] s1 ∧ step W.toFixed I c' s1 = .ask o as k' ∧ s1.mem.Less t.mem ∧
      ∀ r seen m', W.outside o as t.mem r seen m' → ∃ n', W.outside o as s1.mem r seen n' ∧ K (k' r n') (k r m')) ∨
    WrongBy W I s []

def Walk (W : World) (I O : Module) (P : State → State → Prop) : Nat → Bool → Bool → State → State → Prop
  | 0, i, o, s, t => i = true ∧ o = true ∧ P s t
  | n + 1, i, o, s, t =>
    (i = true ∧ o = true ∧ P s t) ∨ WrongBy W I s [] ∨ (∃ x, Plus W I s x ∧ Walk W I O P n true o x t) ∨
    Turn W I O (Walk W I O P n i true) (Walk W I O P n true true) s t

theorem Turn.imp {Q Q' K K' : State → State → Prop} {s t : State} (h : Turn W I O Q K s t)
    (hq : ∀ x y, Q x y → Q' x y) (hk : ∀ x y, K x y → K' x y) : Turn W I O Q' K' s t where
  next e := hq _ _ (h.next e)
  fin e := h.fin e
  ask e := (h.ask e).imp_left fun ⟨s1, c', k', a, b, c, d⟩ => ⟨s1, c', k', a, b, c, fun r seen m' w =>
    have ⟨n', x, y⟩ := d r seen m' w
    ⟨n', x, hk _ _ y⟩⟩

theorem Plus.trans {M : Module} {a b c : State} (h : Plus W M a b) (k : Plus W M b c) : Plus W M a c := by
  obtain ⟨x, h1, h2⟩ := h
  exact ⟨x, h1, h2.silent k.runs⟩

theorem Runs.plus {M : Module} {a b c : State} (h : Runs W M a [] b) (k : Plus W M b c) : Plus W M a c := by
  generalize he : ([] : List Event) = e at h
  cases h with
  | here => exact k
  | more x y =>
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp he.symm
    exact ⟨_, x, y.silent k.runs⟩

theorem Walk.up {n : Nat} : ∀ {i o i' o' : Bool} {s t : State}, (i = true → i' = true) → (o = true → o' = true) →
    Walk W I O P n i o s t → Walk W I O P (n + 1) i' o' s t := by
  induction n with
  | zero => exact fun hi ho h => .inl ⟨hi h.1, ho h.2.1, h.2.2⟩
  | succ n ih =>
    intro i o i' o' s t hi ho h
    rcases h with h | h | ⟨x, hp, h⟩ | h
    · exact .inl ⟨hi h.1, ho h.2.1, h.2.2⟩
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl ⟨x, hp, ih id ho h⟩))
    · exact .inr (.inr (.inr (h.imp (fun _ _ => ih hi id) (fun _ _ => ih id id))))

theorem Walk.mono {n k : Nat} {i o i' o' : Bool} {s t : State} (hi : i = true → i' = true) (ho : o = true → o' = true)
    (h : Walk W I O P n i o s t) (hk : n < k) : Walk W I O P k i' o' s t := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hn : n = k
    · exact hn ▸ h.up hi ho
    · exact (ih (by omega)).up id id

variable {N : Nat}

theorem Walk.norm (hP : ∀ s t, P s t → Walk W I O P N false false s t) {n : Nat} : ∀ {i o : Bool} {s t : State},
    Walk W I O P n i o s t → Walk W I O P (n + N + 1) false true s t := by
  induction n with
  | zero => exact fun h => (hP _ _ h.2.2).mono (by simp) (by simp) (by omega)
  | succ n ih =>
    intro i o s t h
    rcases h with h | h | ⟨x, hp, h⟩ | h
    · exact (hP _ _ h.2.2).mono (by simp) (by simp) (by omega)
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl ⟨x, hp, h.mono id (by simp) (by omega)⟩))
    · refine .inr (.inr (.inr (h.imp (fun _ _ k => ?_) (fun _ _ k => k.mono id id (by omega)))))
      have := ih k
      rwa [show n + N + 1 = n + 1 + N by omega] at this

abbrev Meet (W : World) (I O : Module) (P : State → State → Prop) (n : Nat) (i : Bool) (s t : State) : Prop :=
  Turn W I O (Walk W I O P n i true) (Walk W I O P n true true) s t

theorem Meet.up {n : Nat} {i : Bool} {s t : State} (h : Meet W I O P n i s t) : Meet W I O P (n + 1) true s t :=
  h.imp (fun _ _ => Walk.up (by simp) id) (fun _ _ => Walk.up id id)

theorem Walk.fresh {n : Nat} : ∀ {i : Bool} {s t : State}, Walk W I O P n i false s t →
    WrongBy W I s [] ∨ (∃ j < n, Meet W I O P j i s t) ∨ ∃ x j, Plus W I s x ∧ Meet W I O P j true x t := by
  induction n with
  | zero => exact fun h => by cases h.2.1
  | succ n ih =>
    intro i s t h
    rcases h with h | h | ⟨x, hp, h⟩ | h
    · cases h.2.1
    · exact .inl h
    · rcases ih h with hw | ⟨j, _, hm⟩ | ⟨y, j, hq, hm⟩
      · exact .inl (by simpa using hw.pre hp.runs)
      · exact .inr (.inr ⟨x, j, hp, hm⟩)
      · exact .inr (.inr ⟨y, j, hp.trans hq, hm⟩)
    · exact .inr (.inl ⟨n, by omega, h⟩)

theorem Walk.meet (hP : ∀ s t, P s t → Walk W I O P N false false s t) {n : Nat} : ∀ {i o : Bool} {s t : State},
    Walk W I O P n i o s t → WrongBy W I s [] ∨ ∃ x j, Runs W I s [] x ∧ Meet W I O P j true x t := by
  have hc : ∀ {s t}, P s t → WrongBy W I s [] ∨ ∃ x j, Runs W I s [] x ∧ Meet W I O P j true x t := fun {s t} h => by
    rcases (hP s t h).fresh with hw | ⟨j, _, hm⟩ | ⟨x, j, hp, hm⟩
    · exact .inl hw
    · exact .inr ⟨s, j + 1, .here s, Meet.up hm⟩
    · exact .inr ⟨x, j, hp.runs, hm⟩
  induction n with
  | zero => exact fun h => hc h.2.2
  | succ n ih =>
    intro i o s t h
    rcases h with h | h | ⟨x, hp, h⟩ | h
    · exact hc h.2.2
    · exact .inl h
    · rcases ih h with hw | ⟨y, j, hq, hm⟩
      · exact .inl (by simpa using hw.pre hp.runs)
      · exact .inr ⟨y, j, hp.runs.silent hq, hm⟩
    · exact .inr ⟨s, n + 1, .here s, Meet.up h⟩

theorem Walk.sim (hP : ∀ s t, P s t → Walk W I O P N false false s t) :
    Sim W I O fun n s t => Walk W I O P n false true s t where
  next {n s t c t'} h e := by
    cases n with
    | zero => cases h.1
    | succ n =>
      rcases h with h | h | ⟨x, hp, h⟩ | h
      · cases h.1
      · exact .inr (.inr h)
      · rcases h.meet hP with hw | ⟨y, j, hq, hm⟩
        · exact .inr (.inr (by simpa using hw.pre hp.runs))
        · obtain ⟨z, h1, h2⟩ := hp
          exact .inl ⟨y, _, ⟨z, h1, h2.silent hq⟩, (hm.next e).norm hP⟩
      · exact .inr (.inl ⟨n, by omega, h.next e⟩)
  ask {n s t c o as k} h e := by
    rcases h.meet hP with hw | ⟨x, j, hr, hm⟩
    · exact .inr hw
    · rcases hm.ask e with ⟨s1, c', k', h1, h2, h3, h4⟩ | hw
      · refine .inl ⟨s1, c', k', hr.silent h1, h2, h3, fun r seen m' w => ?_⟩
        obtain ⟨n', a, b⟩ := h4 r seen m' w
        exact ⟨n', _, a, b.norm hP⟩
      · exact .inr (by simpa using hw.pre hr)
  fin {n s t c e} h he := by
    rcases h.meet hP with hw | ⟨x, j, hr, hm⟩
    · exact .inr hw
    · rcases hm.fin he with ⟨e', h1, h2⟩ | hw
      · exact .inl ⟨e', by simpa using h1.pre hr, h2⟩
      · exact .inr (by simpa using hw.pre hr)

theorem Walk.follows (hP : ∀ s t, P s t → Walk W I O P N false false s t) {s t : State} (h : P s t) :
    Follows W I s O t :=
  (Walk.sim hP).follows ((hP s t h).mono (by simp) (by simp) (Nat.lt_succ_self N))

structure Reached (W : World) (M : Module) (s : State) : Prop where
  intro ::
  from_start : ∃ f as m c t tr, ArgsOk M f as ∧ m.Ok ∧ start M c f as m = some t ∧ Runs W M t tr s

theorem Reached.runs {M : Module} {s s' : State} {tr : List Event} (h : Reached W M s) (k : Runs W M s tr s') :
    Reached W M s' := by
  obtain ⟨f, as, m, c, t, tr', a, b, d, e⟩ := h
  exact ⟨f, as, m, c, t, tr' ++ tr, a, b, d, e.append k⟩

theorem Reached.step {M : Module} {s s' : State} {tr : List Event} (h : Reached W M s) (k : Step W M s tr s') :
    Reached W M s' := h.runs (.one k)

theorem Fine.at {M : Module} (h : Fine W M) {s : State} (k : Reached W M s) :
    s.mem.Ok ∧ ∀ fr, s.frames.head? = some fr → fr.Fine M := by
  obtain ⟨f, as, m, c, t, tr, a, b, d, e⟩ := k
  exact h f as m c t tr s a b d e

def Both (W : World) (I O : Module) (P : State → State → Prop) (s t : State) : Prop :=
  P s t ∧ Reached W I s ∧ Reached W O t

theorem Walk.keep {n : Nat} : ∀ {i o : Bool} {s t : State}, Walk W I O P n i o s t → Reached W I s → Reached W O t →
    Walk W I O (Both W I O P) n i o s t := by
  induction n with
  | zero => exact fun h hs ht => ⟨h.1, h.2.1, h.2.2, hs, ht⟩
  | succ n ih =>
    intro i o s t h hs ht
    rcases h with h | h | ⟨x, hp, h⟩ | h
    · exact .inl ⟨h.1, h.2.1, h.2.2, hs, ht⟩
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl ⟨x, hp, ih h (hs.runs hp.runs) ht⟩))
    · refine .inr (.inr (.inr ⟨fun e => ih (h.next e) hs (ht.step (.silent e)), h.fin, fun e => ?_⟩))
      refine (h.ask e).imp_left fun ⟨s1, c', k', a, b, d, g⟩ => ⟨s1, c', k', a, b, d, fun r seen m' w => ?_⟩
      obtain ⟨n', x, y⟩ := g r seen m' w
      exact ⟨n', x, ih y ((hs.runs a).step (.outside b x)) (ht.step (.outside e w))⟩

theorem RefinesOn.of_walk {Q : FnId → Prop} (tab : I.tab = O.tab)
    (head : ∀ f h, Q f → I.head? f = some h → O.head? f = some h)
    (starts : ∀ f as, Q f → ArgsOk I f as → I.Starts f as → O.Starts f as)
    (enter : ∀ f as m c t, Q f → ArgsOk I f as → m.Ok → start O c f as m = some t →
      ∃ c' s, start I c' f as m = some s ∧ P s t)
    (walk : ∀ s t, P s t → Reached W I s → Reached W O t → Walk W I O P N false false s t) : RefinesOn Q W I O where
  tab := tab
  head := head
  starts := starts
  run f as m c t hq ha hm ht := by
    obtain ⟨c', s, hs, hp⟩ := enter f as m c t hq ha hm ht
    have hb : ArgsOk O f as := by
      obtain ⟨x, hx, hl, hv⟩ := ha
      exact ⟨x, head f x hq hx, hl, tab ▸ hv⟩
    exact ⟨c', s, hs, Walk.follows (P := Both W I O P) (fun s t h => (walk s t h.1 h.2.1 h.2.2).keep h.2.1 h.2.2)
      ⟨hp, ⟨f, as, m, c', s, [], ha, hm, hs, .here s⟩, ⟨f, as, m, c, t, [], hb, hm, ht, .here t⟩⟩⟩

theorem Refines.of_walk (tab : I.tab = O.tab) (head : ∀ f h, I.head? f = some h → O.head? f = some h)
    (starts : ∀ f as, ArgsOk I f as → I.Starts f as → O.Starts f as)
    (enter : ∀ f as m c t, ArgsOk I f as → m.Ok → start O c f as m = some t → ∃ c' s, start I c' f as m = some s ∧ P s t)
    (walk : ∀ s t, P s t → Reached W I s → Reached W O t → Walk W I O P N false false s t) : Refines W I O :=
  RefinesOn.of_walk tab (fun f h _ => head f h) (fun f as _ => starts f as) (fun f as m c t _ => enter f as m c t) walk

end Ir
