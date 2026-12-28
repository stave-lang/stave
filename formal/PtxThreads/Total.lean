import PtxThreads.Alone

namespace PtxThreads

structure Stop (n : Nat) (Key : Type) where
  who : Fin n → Bool
  clear : Bool
  key : Key

def Req.stop {n : Nat} {Key W : Type} (r : Req n Key W) : Stop n Key := ⟨r.who, r.clear, r.key⟩

def total {n : Nat} (cost : Fin n → Nat) : Nat := ((List.finRange n).map cost).sum

theorem total_lt {n : Nat} {c c' : Fin n → Nat} (h : ∀ j, c' j ≤ c j) {i : Fin n} (hi : c' i < c i) : total c' < total c := by
  have le : ∀ l : List (Fin n), (l.map c').sum ≤ (l.map c).sum := by
    intro l
    induction l with
    | nil => exact Nat.le_refl _
    | cons a l ih => have := h a; simp only [List.map_cons, List.sum_cons]; omega
  have lt : ∀ l : List (Fin n), i ∈ l → (l.map c').sum < (l.map c).sum := by
    intro l
    induction l with
    | nil => intro hm; cases hm
    | cons a l ih =>
      intro hm
      have h1 := h a
      have h2 := le l
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.1 hm with rfl | hm
      · omega
      · have := ih hm; omega
  exact lt _ (List.mem_finRange i)

namespace Core

variable {n : Nat} {Loc Byte Key W A : Type}

inductive Trip (C : Core n Loc Byte Key W A) (said : Key → Option A) :
    C.L → (Loc → Option Byte) → List (Stop n Key) → Nat → Prop where
  | fin {l : C.L} {m : Loc → Option Byte} : C.view l = .fin → Trip C said l m [] 0
  | own {l l1 : C.L} {m m1 : Loc → Option Byte} {ks : List (Stop n Key)} {k : Nat} : C.view l = .go →
      C.step l m = some (l1, m1) → Trip C said l1 m1 ks k → Trip C said l m ks (k + 1)
  | pass {l l1 : C.L} {m : Loc → Option Byte} {r : Req n Key W} {w : A} {ks : List (Stop n Key)} {k : Nat} :
      C.view l = .ask r → said r.key = some w → C.take l w = some l1 → Trip C said l1 m ks k →
      Trip C said l m (r.stop :: ks) (k + 1)

variable {C : Core n Loc Byte Key W A} {said : Key → Option A}

def Sure (C : Core n Loc Byte Key W A) (said : Key → Option A) : Prop :=
  ∀ key a ws i, said key = some a → C.answer key ws i = some a

def Seen (O : C.Owned) (i : Fin n) (x : Loc) : Prop := ∀ j, j ≠ i → ¬ O.mine j x

structure Ready (O : C.Owned) (said : Key → Option A) (b : Block C.machine) (rem : Fin n → List (Stop n Key))
    (cost : Fin n → Nat) : Prop where
  ok : O.All b
  live : ∀ i l, b.thr i = some l →
    ∃ m k, (∀ x, Seen O i x → m x = b.mem x) ∧ Trip C said l m (rem i) k ∧ cost i = k + 1
  dead : ∀ i, b.thr i = none → rem i = [] ∧ cost i = 0
  team : ∀ i s, s ∈ rem i → s.who i = true ∧ ∀ j, s.who j = true → rem j = rem i

theorem seen_touch (O : C.Owned) {i : Fin n} {l : C.L} (h : O.ok i l) {x : Loc} (hx : C.reads l x ∨ C.writes l x) :
    Seen O i x := fun j ne hj => by
  rcases hx with hx | hx
  · exact O.reads i l x h hx j ne hj
  · exact O.apart j i x ne hj (O.writes i l x h hx)

theorem step_seen (O : C.Owned) {i : Fin n} {l l' : C.L} {m p p' : Loc → Option Byte} (h : O.ok i l)
    (hm : ∀ x, Seen O i x → m x = p x) (o : C.step l p = some (l', p')) :
    ∃ m', C.step l m = some (l', m') ∧ ∀ x, Seen O i x → m' x = p' x := by
  obtain ⟨m', s, e⟩ := C.sees o (m' := m) (fun x hx => hm x (seen_touch O h hx))
  refine ⟨m', s, fun x hx => ?_⟩
  rcases Classical.em (C.writes l x) with hw | hw
  · exact e x hw
  · exact (C.still s x hw).trans ((hm x hx).trans (C.still o x hw).symm)

variable {O : C.Owned} {b b' : Block C.machine} {rem : Fin n → List (Stop n Key)} {cost : Fin n → Nat}

theorem Ready.asks (h : Ready O said b rem cost) {i : Fin n} {l : C.L} (t : b.thr i = some l) {r : Req n Key W}
    (v : C.view l = .ask r) : ∃ ks w l1 k m, rem i = r.stop :: ks ∧ said r.key = some w ∧ C.take l w = some l1 ∧
      Trip C said l1 m ks k ∧ (∀ x, Seen O i x → m x = b.mem x) ∧ cost i = k + 2 := by
  obtain ⟨m, k, hm, tr, hc⟩ := h.live i l t
  generalize he : rem i = q at tr
  cases tr with
  | fin v' => rw [v] at v'; cases v'
  | own v' _ _ => rw [v] at v'; cases v'
  | pass v' g tk tr =>
    rw [v] at v'; cases v'
    exact ⟨_, _, _, _, m, rfl, g, tk, tr, hm, hc⟩

theorem Ready.moves (hs : Sure C said) (h : Ready O said b rem cost) (hn : ¬ Final b) :
    ∃ a b', Step C.machine b a b' := by
  by_cases hx : ∃ i l, b.thr i = some l ∧ ∀ r, C.view l ≠ .ask r
  · obtain ⟨i, l, t, no⟩ := hx
    obtain ⟨m, k, hm, tr, _⟩ := h.live i l t
    generalize rem i = q at tr
    cases tr with
    | fin v => exact ⟨_, _, .fin t (stand_fin.2 v)⟩
    | own v s _ =>
      obtain ⟨m', s', _⟩ := step_seen O (h.ok i l t) (fun x hx => (hm x hx).symm) s
      exact ⟨_, _, .own t (stand_go.2 v) s'⟩
    | pass v _ _ _ => exact absurd v (no _)
  · have all : ∀ i l, b.thr i = some l → ∃ r, C.view l = .ask r := by
      intro i l t
      exact Classical.byContradiction fun no => hx ⟨i, l, t, fun r e => no ⟨r, e⟩⟩
    obtain ⟨i, hi⟩ := Classical.not_forall.1 hn
    obtain ⟨l, t⟩ := Option.ne_none_iff_exists'.1 hi
    obtain ⟨r, v⟩ := all i l t
    obtain ⟨ks, w, l1, k, m, e, g, tk, _⟩ := h.asks t v
    have hd : r.stop ∈ rem i := by rw [e]; exact List.mem_cons_self
    obtain ⟨wi, same⟩ := h.team i _ hd
    refine ⟨_, _, C.meets t v wi ?_ ?_ (.inr ?_)⟩
    · intro j l' wj tj
      obtain ⟨r', v'⟩ := all j l' tj
      obtain ⟨_, _, _, _, _, e', _⟩ := h.asks tj v'
      have e2 := e'.symm.trans ((same j wj).trans e)
      injection e2 with e2 _
      injection e2 with e3 e4 e5
      exact ⟨r', v', e3, e4, e5⟩
    · intro j l' wj tj
      obtain ⟨r', v'⟩ := all j l' tj
      obtain ⟨_, w', l1', _, _, _, g', tk', _⟩ := h.asks tj v'
      have gv : C.gives (only r.who b.thr) j = some l1' :=
        (gives_ask (f := only r.who b.thr) ((over_same (g := b.thr) wj).trans tj) v').trans
          (by rw [hs _ _ _ _ g', Option.bind_some, tk'])
      exact fun e => by cases gv.symm.trans e
    · intro j wj tj
      have := (h.dead j tj).1.symm.trans ((same j wj).trans e)
      cases this

theorem Ready.step (hs : Sure C said) (h : Ready O said b rem cost) {a : Lab n} (s : Step C.machine b a b') :
    ∃ rem' cost', Ready O said b' rem' cost' ∧ total cost' < total cost := by
  have ok' := O.keeps h.ok s
  cases s with
  | @own i l l' m' t g o =>
    obtain ⟨m, k, hm, tr, hc⟩ := h.live i l t
    have g := stand_go.1 g
    have o : C.step l b.mem = some (l', m') := o
    obtain ⟨m1, s1, e1⟩ := step_seen O (h.ok i l t) hm o
    have tr' : ∃ k', k = k' + 1 ∧ Trip C said l' m1 (rem i) k' := by
      generalize rem i = q at tr
      cases tr with
      | fin v => rw [g] at v; cases v
      | own _ s2 tr => rw [s1] at s2; cases s2; exact ⟨_, rfl, tr⟩
      | pass v _ _ _ => rw [g] at v; cases v
    obtain ⟨k', rfl, tr'⟩ := tr'
    refine ⟨rem, fun j => if j = i then k' + 1 else cost j, ⟨ok', ?_, ?_, h.team⟩, total_lt (i := i) ?_ ?_⟩
    · intro j lj tj
      by_cases e : j = i
      · subst e
        have := (over_same (g := fun _ => some l') (t := b.thr) (one_self (i := j))).symm.trans tj
        cases this
        exact ⟨m1, k', e1, tr', ite_eq_left rfl⟩
      · have tj := (over_other (g := fun _ => some l') (t := b.thr) (one_not e)).symm.trans tj
        obtain ⟨mj, kj, a1, a2, a3⟩ := h.live j lj tj
        refine ⟨mj, kj, fun x hx => (a1 x hx).trans (C.still o x fun hw => ?_).symm, a2, (ite_eq_right e).trans a3⟩
        exact hx i (fun e' => e e'.symm) (O.writes i l x (h.ok i l t) hw)
    · intro j tj
      by_cases e : j = i
      · subst e
        have := (over_same (g := fun _ => some l') (t := b.thr) (one_self (i := j))).symm.trans tj
        cases this
      · have := h.dead j ((over_other (g := fun _ => some l') (t := b.thr) (one_not e)).symm.trans tj)
        exact ⟨this.1, (ite_eq_right e).trans this.2⟩
    · intro j; split
      · rename_i e; subst e; omega
      · exact Nat.le_refl _
    · rw [ite_eq_left rfl]; omega
  | @fin i l t g =>
    obtain ⟨m, k, hm, tr, hc⟩ := h.live i l t
    have g := stand_fin.1 g
    have e0 : rem i = [] := by
      generalize rem i = q at tr
      cases tr with
      | fin v => rfl
      | own v _ _ => rw [g] at v; cases v
      | pass v _ _ _ => rw [g] at v; cases v
    refine ⟨rem, fun j => if j = i then 0 else cost j, ⟨ok', ?_, ?_, h.team⟩, total_lt (i := i) ?_ ?_⟩
    · intro j lj tj
      by_cases e : j = i
      · subst e
        have := (over_same (g := fun _ => none) (t := b.thr) (one_self (i := j))).symm.trans tj
        cases this
      · obtain ⟨mj, kj, a1, a2, a3⟩ := h.live j lj
          ((over_other (g := fun _ => none) (t := b.thr) (one_not e)).symm.trans tj)
        exact ⟨mj, kj, a1, a2, (ite_eq_right e).trans a3⟩
    · intro j tj
      by_cases e : j = i
      · subst e; exact ⟨e0, ite_eq_left rfl⟩
      · have := h.dead j ((over_other (g := fun _ => none) (t := b.thr) (one_not e)).symm.trans tj)
        exact ⟨this.1, (ite_eq_right e).trans this.2⟩
    · intro j; split <;> omega
    · rw [ite_eq_left rfl]; omega
  | @meet i l who cl g t st w hr hg =>
    obtain ⟨r, v, rw1, rc1⟩ := stand_meet.1 st
    subst rw1
    obtain ⟨ks, w0, l1, k, m, e, g0, tk, tr, hm, hc⟩ := h.asks t v
    have hd : r.stop ∈ rem i := by rw [e]; exact List.mem_cons_self
    obtain ⟨_, same⟩ := h.team i _ hd
    have up : ∀ j, r.who j = true → ∃ l', b.thr j = some l' := by
      intro j wj
      cases tj : b.thr j with
      | some l' => exact ⟨l', rfl⟩
      | none => have := (h.dead j tj).1.symm.trans ((same j wj).trans e); cases this
    have al : ∀ j, alive r.who b.thr j = r.who j := by
      intro j
      cases wj : r.who j
      · simp [alive, wj]
      · obtain ⟨l', tj⟩ := up j wj; simp [alive, wj, tj]
    have hg : g = C.gives (only r.who b.thr) := by
      have hg1 : C.meet r.who (only r.who b.thr) = some g := hg
      unfold meet at hg1
      split at hg1
      · exact (Option.some.inj hg1).symm
      · cases hg1
    subst hg
    have pops : ∀ j, r.who j = true → ∃ l2 kj mj, C.gives (only r.who b.thr) j = some l2 ∧ Trip C said l2 mj ks kj ∧
        (∀ x, Seen O j x → mj x = b.mem x) ∧ cost j = kj + 2 := by
      intro j wj
      obtain ⟨l', tj⟩ := up j wj
      obtain ⟨r', v', _⟩ := stand_meet.1 (hr j l' wj tj)
      obtain ⟨ks', w', l2, kj, mj, e', g', tk', tr', hm', hc'⟩ := h.asks tj v'
      have e2 := e'.symm.trans ((same j wj).trans e)
      injection e2 with _ e2
      subst e2
      exact ⟨l2, kj, mj, (gives_ask (f := only r.who b.thr) ((over_same (g := b.thr) wj).trans tj) v').trans
        (by rw [hs _ _ _ _ g', Option.bind_some, tk']), tr', hm', hc'⟩
    refine ⟨fun j => if r.who j then ks else rem j, fun j => if r.who j then cost j - 1 else cost j,
      ⟨ok', ?_, ?_, ?_⟩, total_lt (i := i) ?_ ?_⟩
    · intro j lj tj
      cases wj : r.who j
      · have tj := (over_other (g := C.gives (only r.who b.thr)) (t := b.thr) ((al j).trans wj)).symm.trans tj
        obtain ⟨mj, kj, a1, a2, a3⟩ := h.live j lj tj
        exact ⟨mj, kj, a1, by simpa [wj] using a2, by simpa [wj] using a3⟩
      · obtain ⟨l2, kj, mj, p1, p2, p3, p4⟩ := pops j wj
        have tj := (over_same (g := C.gives (only r.who b.thr)) (t := b.thr) ((al j).trans wj)).symm.trans tj
        cases p1.symm.trans tj
        exact ⟨mj, kj, p3, by simpa [wj] using p2, by simp [p4]⟩
    · intro j tj
      cases wj : r.who j
      · have := h.dead j ((over_other (g := C.gives (only r.who b.thr)) (t := b.thr) ((al j).trans wj)).symm.trans tj)
        simpa [wj] using this
      · obtain ⟨l2, _, _, p1, _⟩ := pops j wj
        have tj := (over_same (g := C.gives (only r.who b.thr)) (t := b.thr) ((al j).trans wj)).symm.trans tj
        cases p1.symm.trans tj
    · intro j s hj
      cases wj : r.who j
      · rw [wj] at hj
        have hj : s ∈ rem j := hj
        obtain ⟨a1, a2⟩ := h.team j s hj
        refine ⟨a1, fun q hq => ?_⟩
        have wq : r.who q = false := by
          cases wq : r.who q
          · rfl
          · have e3 : rem j = rem i := (a2 q hq).symm.trans (same q wq)
            have := (h.team j r.stop (by rw [e3]; exact hd)).1
            exact absurd (wj.symm.trans this) (by decide)
        simpa [wq] using a2 q hq
      · rw [wj] at hj
        have hj : s ∈ ks := hj
        have hj' : s ∈ rem j := by rw [same j wj, e]; exact List.mem_cons_of_mem _ hj
        obtain ⟨a1, a2⟩ := h.team j s hj'
        refine ⟨a1, fun q hq => ?_⟩
        have wq : r.who q = true :=
          (h.team q r.stop (by rw [a2 q hq, same j wj]; exact hd)).1
        simp [wq]
    · intro j; split <;> omega
    · rw [w]; simp only [ite_true]; omega

theorem Ready.completes (hs : Sure C said) : ∀ (N : Nat) {b : Block C.machine} {rem : Fin n → List (Stop n Key)}
    {cost : Fin n → Nat}, Ready O said b rem cost → total cost ≤ N → ∃ ks f, Run C.machine b ks f ∧ Final f := by
  intro N
  induction N with
  | zero =>
    intro b rem cost h hN
    by_cases hf : Final b
    · exact ⟨[], b, .nil, hf⟩
    · obtain ⟨a, b', s⟩ := h.moves hs hf
      obtain ⟨_, _, _, lt⟩ := h.step hs s
      omega
  | succ N ih =>
    intro b rem cost h hN
    by_cases hf : Final b
    · exact ⟨[], b, .nil, hf⟩
    · obtain ⟨a, b', s⟩ := h.moves hs hf
      obtain ⟨_, _, h', lt⟩ := h.step hs s
      obtain ⟨ks, f, r, ff⟩ := ih h' (by omega)
      exact ⟨a :: ks, f, .cons s r, ff⟩

theorem launch_total (hs : Sure C said) (h : Ready O said b rem cost) : ∃ ks f, Run C.machine b ks f ∧ Final f ∧
    ∀ js c, Run C.machine b js c → js.length ≤ ks.length ∧ (Final c ∨ ∃ a c', Step C.machine c a c') ∧
      (Final c → c.mem = f.mem) := by
  obtain ⟨ks, f, r, ff⟩ := h.completes hs _ (Nat.le_refl _)
  refine ⟨ks, f, r, ff, fun js c hj => ?_⟩
  have free := O.free h.ok (ls := ks)
  exact ⟨(C.always_ends r ff free hj).1, (C.always_ends r ff free hj).2, C.same_memory r ff free hj⟩

end Core

end PtxThreads
