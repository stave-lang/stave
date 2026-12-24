import Core.Heap

namespace Core.Heap

theorem laid_unique : ∀ (ts us : List Tile) {m : Mem} {a : Nat} {b b' : Bool} {z : Nat} {e e' : Bool}, Laid m a b ts z e → Laid m a b' us z e' → ts = us
  | [], [], _, _, _, _, _, _, _, _, _ => rfl
  | [], (n, _) :: us, _, _, _, _, _, _, _, h, g => by
    have := laid_end _ g; have := g.1; have := h.1; simp only [span] at *; omega
  | (n, _) :: ts, [], _, _, _, _, _, _, _, h, g => by
    have := laid_end _ h; have := h.1; have := g.1; simp only [span] at *; omega
  | (n, _) :: ts, (k, _) :: us, _, _, _, _, _, _, _, h, g => by
    have e1 := h.2.1.symm.trans g.2.1
    simp only [Cell.head.injEq] at e1
    obtain ⟨rfl, rfl, _⟩ := e1
    rw [laid_unique ts us h.2.2.2 g.2.2.2]

def Inner : Nat → List Tile → Nat → Prop
  | _, [], _ => False
  | a, (n, h) :: ts, x => (a < x ∧ x < a + n ∧ (h = false → x < a + n - 8)) ∨ Inner (a + n) ts x

theorem inner_low : ∀ (ts : List Tile) {a x : Nat}, Inner a ts x → a < x ∧ x < a + span ts
  | [], _, _, h => h.elim
  | (n, _) :: ts, a, x, h => by
    simp only [span]
    rcases h with h | h
    · omega
    · have := inner_low ts h; omega

theorem laid_inner : ∀ (ts : List Tile) {m : Mem} {a : Nat} {b : Bool} {z : Nat} {e : Bool} {x : Nat} (c : Cell), Laid m a b ts z e → Inner a ts x →
    Laid (m.set x c) a b ts z e
  | [], _, _, _, _, _, _, _, _, h => h.elim
  | (n, held) :: ts, m, a, _, _, _, x, c, h, hx => by
    obtain ⟨h1, h2, h3, h4⟩ := h
    have hne : ∀ y, y ≠ x → (m.set x c) y = m y := fun y hy => by simp [Mem.set, hy]
    rcases hx with ⟨h5, h6, h7⟩ | hx
    · exact ⟨h1, by rw [hne _ (by omega), h2], fun e => ⟨(h3 e).1, by rw [hne _ (by have := h7 e; omega), (h3 e).2]⟩,
        laid_frame ts h4 (fun y hy _ => hne y (by omega))⟩
    · have := (inner_low ts hx).1
      exact ⟨h1, by rw [hne _ (by omega), h2], fun e => ⟨(h3 e).1, by rw [hne _ (by omega), (h3 e).2]⟩, laid_inner ts c h4 hx⟩

theorem held_inner : ∀ (ts : List Tile) {a x : Nat} {p : Nat × Nat}, p ∈ helds a ts → p.1 < x → x < p.1 + p.2 → Inner a ts x
  | [], _, _, p, hp, _, _ => by simp [helds] at hp
  | (n, true) :: ts, a, x, p, hp, h1, h2 => by
    simp only [helds, ite_true] at hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact .inl ⟨h1, h2, fun e => by cases e⟩
    · exact .inr (held_inner ts hp h1 h2)
  | (n, false) :: ts, a, x, p, hp, h1, h2 => .inr (held_inner ts (by simpa [helds] using hp) h1 h2)

theorem inner_append : ∀ (xs : List Tile) {ys : List Tile} {a x : Nat}, Inner (a + span xs) ys x → Inner a (xs ++ ys) x
  | [], _, _, _, h => h
  | (n, _) :: xs, _, _, _, h => .inr (inner_append xs (by simpa only [span, Nat.add_assoc] using h))

theorem held_wide : ∀ (ts : List Tile) {m : Mem} {a : Nat} {b : Bool} {z : Nat} {e : Bool} {p : Nat × Nat}, Laid m a b ts z e → p ∈ helds a ts → 32 ≤ p.2
  | [], _, _, _, _, _, _, _, hp => by simp [helds] at hp
  | (n, held) :: ts, _, _, _, _, _, p, h, hp => by
    simp only [helds] at hp
    split at hp
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact h.1
      · exact held_wide ts h.2.2.2 hp
    · exact held_wide ts h.2.2.2 hp

theorem held_split : ∀ (ts : List Tile) {a at_ n : Nat}, (at_, n) ∈ helds a ts → ∃ xs ys, ts = xs ++ (n, true) :: ys ∧ at_ = a + span xs
  | [], _, _, _, h => by simp [helds] at h
  | (k, held) :: ts, a, at_, n, h => by
    have next : (at_, n) ∈ helds (a + k) ts → ∃ xs ys, (k, held) :: ts = xs ++ (n, true) :: ys ∧ at_ = a + span xs := by
      intro h
      obtain ⟨xs, ys, rfl, h2⟩ := held_split ts h
      exact ⟨(k, held) :: xs, ys, rfl, by simp only [span]; omega⟩
    simp only [helds] at h
    split at h
    · rename_i hh
      rcases List.mem_cons.mp h with h | h
      · cases h; exact ⟨[], ts, by rw [hh]; rfl, rfl⟩
      · exact next h
    · exact next h

structure State where
  mem : Mem
  cur : Nat
  live : Nat × Nat → Prop

variable (lo : Nat)

inductive Top (s : State) : Nat → Prop
  | held {ts} : Laid s.mem lo true ts s.cur true → Top s s.cur
  | idle {ts k} : Laid s.mem lo true (ts ++ [(k, false)]) s.cur false → Top s (s.cur - k)

inductive Move : State → Option (Nat × Nat) → State → Prop
  | take {s xs n ys e start need m' k} : Laid s.mem lo true (xs ++ (n, false) :: ys) s.cur e → 32 ≤ need →
      start = lo + span xs ∨ lo + span xs + 32 ≤ start → start + need ≤ lo + span xs + n → carve s.mem s.cur (lo + span xs) start need = some (m', k) →
      Move s (some (start, k)) ⟨m', s.cur, fun p => s.live p ∨ p = (start, k)⟩
  | grow {s low start need} : Top lo s low → 32 ≤ need → start = low ∨ low + 32 ≤ start →
      Move s (some (start, need)) ⟨(raise s.mem low start need).1, (raise s.mem low start need).2, fun p => s.live p ∨ p = (start, need)⟩
  | give {s at_ n m' k} : s.live (at_, n) → give s.mem s.cur at_ = some (m', k) → Move s none ⟨m', s.cur, fun p => s.live p ∧ p ≠ (at_, n)⟩
  | link {s xs n ys e x c} : Laid s.mem lo true (xs ++ (n, false) :: ys) s.cur e → x = lo + span xs + 8 ∨ x = lo + span xs + 16 →
      Move s none ⟨s.mem.set x c, s.cur, s.live⟩

inductive Step : State → State → Prop
  | heap {s o t} : Move lo s o t → Step s t
  | write {s p x c} : s.live p → p.1 < x → x < p.1 + p.2 → Step s ⟨s.mem.set x c, s.cur, s.live⟩

inductive Steps : State → State → Prop
  | refl {s} : Steps s s
  | step {s t u} : Steps s t → Step lo t u → Steps s u

def Good (s : State) : Prop := ∃ ts e, Laid s.mem lo true ts s.cur e ∧ ∀ p, s.live p ↔ p ∈ helds lo ts

def empty (m : Mem) : State := ⟨m, lo, fun _ => False⟩

theorem good_empty (m : Mem) : Good lo (empty lo m) := ⟨[], true, ⟨rfl, rfl⟩, fun p => by simp [empty, helds]⟩

theorem laid_middle {xs ys : List Tile} {n : Nat} {held : Bool} {m : Mem} {z : Nat} {e : Bool} (h : Laid m lo true (xs ++ (n, held) :: ys) z e) :
    ∃ b, Laid m lo true xs (lo + span xs) b ∧ 32 ≤ n ∧ m (lo + span xs) = .head n held b ∧ (held = false → b = true) ∧
      Laid m (lo + span xs + n) held ys z e := by
  obtain ⟨b, h1, h2, h3, h4, h5⟩ := (laid_append xs).mp h
  exact ⟨b, h1, h2, h3, fun e => (h4 e).1, h5⟩

structure Next (s : State) (o : Option (Nat × Nat)) (t : State) : Prop where
  good : Good lo t
  same : ∀ p, s.live p → t.live p → ∀ x, p.1 < x → x < p.1 + p.2 → t.mem x = s.mem x
  got : ∀ q, o = some q → t.live q ∧ ¬ s.live q ∧ ∀ p, s.live p → p.1 + p.2 ≤ q.1 ∨ q.1 + q.2 ≤ p.1

theorem got_ok {ts us : List Tile} {xs ys : List (Nat × Nat)} {q : Nat × Nat} (h1 : helds lo ts = xs ++ ys) (h2 : helds lo us = xs ++ q :: ys)
    (hq : 0 < q.2) : (¬ q ∈ helds lo ts) ∧ ∀ p ∈ helds lo ts, p.1 + p.2 ≤ q.1 ∨ q.1 + q.2 ≤ p.1 := by
  have ha := helds_apart us lo
  rw [h2, List.pairwise_append] at ha
  obtain ⟨_, a2, a3⟩ := ha
  have key : ∀ p ∈ helds lo ts, p.1 + p.2 ≤ q.1 ∨ q.1 + q.2 ≤ p.1 := by
    intro p hp
    rw [h1, List.mem_append] at hp
    rcases hp with hp | hp
    · exact .inl (a3 p hp q List.mem_cons_self)
    · exact .inr ((List.pairwise_cons.mp a2).1 p hp)
  exact ⟨fun h => by have := key q h; omega, key⟩

theorem move_good {s t : State} {o : Option (Nat × Nat)} (h : Good lo s) (hs : Move lo s o t) : Next lo s o t := by
  obtain ⟨ts, e, hl, hp⟩ := h
  cases hs with
  | @take xs n ys e' start need m' k g1 g2 g3 g4 g5 =>
    cases laid_unique _ _ hl g1
    obtain ⟨b, h1, h2, h3, h4, h5⟩ := laid_middle lo g1
    cases h4 rfl
    obtain ⟨m₁, us, k₁, e₁, c1, c2, c3, c4, c5⟩ := carve_ok h1 h2 h3 h5 g2 g3 g4
    rw [g5] at c1; cases c1
    have hh : helds lo (xs ++ (n, false) :: ys) = helds lo xs ++ helds (lo + span xs + n) ys := by rw [helds_append]; simp [helds]
    have hg := got_ok lo hh c4 (by simp only; omega)
    refine ⟨⟨us, e₁, c3, fun p => ?_⟩, fun p h _ => c5 p (by rw [← hh]; exact (hp p).mp h), fun q hq => ?_⟩
    case refine_2 =>
      cases hq
      exact ⟨.inr rfl, fun h => hg.1 ((hp _).mp h), fun p h => hg.2 p ((hp p).mp h)⟩
    simp only [hp p, c4, hh, List.mem_append, List.mem_cons]
    constructor
    · rintro ((h | h) | h)
      · exact .inl h
      · exact .inr (.inr h)
      · exact .inr (.inl h)
    · rintro (h | h | h)
      · exact .inl (.inl h)
      · exact .inr h
      · exact .inl (.inr h)
  | @grow low start need g1 g2 g3 =>
    obtain ⟨us, c1, c2⟩ : ∃ us, Laid s.mem lo true us low true ∧ helds lo ts = helds lo us := by
      cases g1 with
      | held g => cases laid_unique _ _ hl g; exact ⟨_, g, rfl⟩
      | idle g =>
        cases laid_unique _ _ hl g
        obtain ⟨us, k, h1, _, _, h2, _, _⟩ := laid_snoc g
        obtain ⟨rfl, h3⟩ := List.append_inj' h1 rfl
        cases h3
        exact ⟨_, h2, by rw [helds_append]; simp [helds]⟩
    obtain ⟨vs, d1, d2, d3⟩ := raise_ok c1 g2 g3
    have hg := got_ok (ys := []) (q := (start, need)) lo (by rw [c2, List.append_nil]) d2 (by simp only; omega)
    refine ⟨⟨vs, true, d1, fun p => ?_⟩, fun p h _ => d3 p (by rw [← c2]; exact (hp p).mp h), fun q hq => ?_⟩
    case refine_2 =>
      cases hq
      exact ⟨.inr rfl, fun h => hg.1 ((hp _).mp h), fun p h => hg.2 p ((hp p).mp h)⟩
    simp only [hp p, d2, c2, List.mem_append, List.mem_singleton]
  | @give at_ n m' k g1 g2 =>
    obtain ⟨xs, ys, rfl, rfl⟩ := held_split ts ((hp _).mp g1)
    obtain ⟨b, h1, h2, h3, _, h5⟩ := laid_middle lo hl
    obtain ⟨m₁, us, e₁, c1, c2, c3, c4⟩ := give_ok h1 h2 h3 h5
    rw [g2] at c1; cases c1
    have hh : helds lo (xs ++ (n, true) :: ys) = helds lo xs ++ (lo + span xs, n) :: helds (lo + span xs + n) ys := by
      rw [helds_append]; simp [helds]
    have key : ∀ p, (s.live p ∧ p ≠ (lo + span xs, n)) ↔ p ∈ helds lo us := by
      intro p
      rw [hp p, hh, c3, List.mem_append, List.mem_append, List.mem_cons]
      constructor
      · rintro ⟨h | h | h, hne⟩
        · exact .inl h
        · exact absurd h hne
        · exact .inr h
      · rintro (h | h)
        · exact ⟨.inl h, by rintro rfl; have := helds_in _ _ _ h; simp only at this; omega⟩
        · exact ⟨.inr (.inr h), by rintro rfl; have := helds_in _ _ _ h; simp only at this; omega⟩
    exact ⟨⟨us, e₁, c2, key⟩, fun p _ h => c4 p ((key p).mp h), fun _ hq => by cases hq⟩
  | @link xs n ys e' x c g1 g2 =>
    cases laid_unique _ _ hl g1
    obtain ⟨b, h1, h2, h3, _, h5⟩ := laid_middle lo g1
    have hx : lo + span xs < x ∧ x < lo + span xs + n := by omega
    refine ⟨⟨_, e, laid_inner _ c hl (inner_append xs (.inl ⟨hx.1, hx.2, fun _ => by omega⟩)), hp⟩, fun q hq _ y h1 h2 => ?_, fun _ hq => by cases hq⟩
    have := (hp q).mp hq
    rw [helds_append] at this
    simp only [helds, Bool.false_eq_true, ite_false, List.mem_append] at this
    simp only [Mem.set]
    refine ite_eq_right ?_
    rintro rfl
    rcases this with h | h <;> have := helds_in _ _ _ h <;> omega

theorem write_good {s : State} (h : Good lo s) {p : Nat × Nat} {x : Nat} (c : Cell) (hp : s.live p) (h1 : p.1 < x) (h2 : x < p.1 + p.2) :
    Good lo ⟨s.mem.set x c, s.cur, s.live⟩ ∧ ∀ q, s.live q → q ≠ p → ∀ y, q.1 < y → y < q.1 + q.2 → (s.mem.set x c) y = s.mem y := by
  obtain ⟨ts, e, hl, hh⟩ := h
  refine ⟨⟨ts, e, laid_inner ts c hl (held_inner ts ((hh p).mp hp) h1 h2), hh⟩, fun q hq hne y h3 h4 => ?_⟩
  simp only [Mem.set]
  refine ite_eq_right ?_
  rintro rfl
  obtain ⟨i, hi, e1⟩ := List.getElem_of_mem ((hh p).mp hp)
  obtain ⟨j, hj, e2⟩ := List.getElem_of_mem ((hh q).mp hq)
  have ha := List.pairwise_iff_getElem.mp (helds_apart ts lo)
  rcases Nat.lt_trichotomy i j with g | g | g
  · have := ha i j hi hj g; rw [e1, e2] at this; omega
  · subst g; exact hne (e2.symm.trans e1)
  · have := ha j i hj hi g; rw [e1, e2] at this; omega

theorem step_good {s t : State} (h : Good lo s) (hs : Step lo s t) : Good lo t := by
  cases hs with
  | heap hm => exact (move_good lo h hm).good
  | write h1 h2 h3 => exact (write_good lo h _ h1 h2 h3).1

theorem steps_good {s t : State} (h : Good lo s) (hs : Steps lo s t) : Good lo t := by
  induction hs with
  | refl => exact h
  | step _ hs ih => exact step_good lo ih hs

theorem live_blocks_apart {m : Mem} {s : State} (hs : Steps lo (empty lo m) s) {p q : Nat × Nat} (hp : s.live p) (hq : s.live q) (hne : p ≠ q) :
    p.1 + p.2 ≤ q.1 ∨ q.1 + q.2 ≤ p.1 := by
  obtain ⟨ts, e, _, h⟩ := steps_good lo (good_empty lo m) hs
  have h1 := (h p).mp hp
  have h2 := (h q).mp hq
  have := helds_apart ts lo
  obtain ⟨i, hi, e1⟩ := List.getElem_of_mem h1
  obtain ⟨j, hj, e2⟩ := List.getElem_of_mem h2
  rcases Nat.lt_trichotomy i j with g | g | g
  · have := List.pairwise_iff_getElem.mp this i j hi hj g; rw [e1, e2] at this; exact .inl this
  · subst g; exact absurd (e1.symm.trans e2) hne
  · have := List.pairwise_iff_getElem.mp this j i hj hi g; rw [e1, e2] at this; exact .inr this

theorem a_block_that_is_got_is_new {m : Mem} {s t : State} {q : Nat × Nat} (hs : Steps lo (empty lo m) s) (hm : Move lo s (some q) t) :
    t.live q ∧ ¬ s.live q ∧ ∀ p, s.live p → p.1 + p.2 ≤ q.1 ∨ q.1 + q.2 ≤ p.1 :=
  (move_good lo (steps_good lo (good_empty lo m) hs) hm).got q rfl

theorem the_heap_keeps_what_live_blocks_hold {m : Mem} {s t : State} {o : Option (Nat × Nat)} (hs : Steps lo (empty lo m) s) (hm : Move lo s o t)
    {p : Nat × Nat} (h1 : s.live p) (h2 : t.live p) {x : Nat} (h3 : p.1 < x) (h4 : x < p.1 + p.2) : t.mem x = s.mem x :=
  (move_good lo (steps_good lo (good_empty lo m) hs) hm).same p h1 h2 x h3 h4

theorem live_blocks_inside {m : Mem} {s : State} (hs : Steps lo (empty lo m) s) {p : Nat × Nat} (hp : s.live p) : lo ≤ p.1 ∧ p.1 + p.2 ≤ s.cur := by
  obtain ⟨ts, e, hl, h⟩ := steps_good lo (good_empty lo m) hs
  have := helds_in _ _ _ ((h p).mp hp)
  rw [laid_end _ hl] at this
  exact this

theorem a_live_block_can_be_given {m : Mem} {s : State} (hs : Steps lo (empty lo m) s) {at_ n : Nat} (hp : s.live (at_, n)) :
    ∃ m', give s.mem s.cur at_ = some (m', n) := by
  obtain ⟨ts, e, hl, h⟩ := steps_good lo (good_empty lo m) hs
  obtain ⟨xs, ys, rfl, rfl⟩ := held_split ts ((h _).mp hp)
  obtain ⟨b, h1, h2, h3, _, h5⟩ := laid_middle lo hl
  obtain ⟨m', _, _, c, _⟩ := give_ok h1 h2 h3 h5
  exact ⟨m', c⟩

def aligned (at_ al : Nat) : Nat :=
  if al ≤ 16 then at_ else
    let p := (at_ + 16 + al - 1) / al * al
    if p - 16 - at_ ≠ 0 ∧ p - 16 - at_ < 32 then p + al - 16 else p - 16

theorem aligned_leaves_room (at_ al : Nat) (h : al ≤ 16 ∨ 32 ≤ al) : aligned at_ al = at_ ∨ at_ + 32 ≤ aligned at_ al := by
  unfold aligned
  split
  · exact .inl rfl
  · have h1 : at_ + 16 ≤ (at_ + 16 + al - 1) / al * al := by
      have := Nat.lt_div_mul_add (a := at_ + 16 + al - 1) (b := al) (by omega)
      omega
    simp only
    generalize (at_ + 16 + al - 1) / al * al = p at *
    split <;> omega

end Core.Heap
