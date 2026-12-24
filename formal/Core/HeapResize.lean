import Core.HeapLinks

namespace Core.Links

open Core.Heap

def rise (w : Work) (to : Nat) : Option Work :=
  if w.at_ + w.size ≠ w.cur ∨ to < w.cur then none else some { w with cur := to, size := w.size + (to - w.cur) }

def resize (s : Spot) (m : Mem) (cur at_ need : Nat) (room : Bool) : Option (Bool × Mem × Nat × Nat) := do
  let h ← headAt m at_
  if need ≤ h.1 ∧ h.1 - need < 32 then some (true, m, cur, h.1) else do
    let w : Work := ⟨m, cur, at_, h.1, h.2.2⟩
    let j ← spare s w
    if h.1 + j < need ∧ (at_ + (h.1 + j) ≠ cur ∨ room = false) then do
      let (m, _, k) ← fillHeld s w 0 h.1
      some (false, m, cur, k)
    else do
      let w ← swallowUp s w
      let w ← if h.1 + j < need then rise w (at_ + need) else some w
      let (m, _, k) ← fillHeld s w 0 need
      some (true, m, w.cur, k)

theorem set_self {m : Mem} {x : Nat} {c : Cell} (h : m x = c) : m.set x c = m := by
  funext y
  by_cases hy : y = x
  · rw [hy, set_eq, h]
  · exact set_ne _ hy

theorem held_again {s : Spot} {m : Mem} {cur n : Nat} {b : Bool} {xs ys : List Tile} {x : Nat} (hm : m x = .head n true b) (hn : 32 ≤ n)
    (o : Open s ⟨m, cur, x, n, b⟩ true xs ys) : fillHeld s ⟨m, cur, x, n, b⟩ 0 n = some (m, x, n) := by
  obtain ⟨_, ⟨e, high, roof⟩, _, _⟩ := o
  simp only at high roof
  have e2 := laid_end _ high
  have ha : ∃ h, headAt m (above s ⟨m, cur, x, n, b⟩) = some h ∧ m (above s ⟨m, cur, x, n, b⟩) = .head h.1 h.2.1 true := by
    cases ys with
    | nil =>
      simp only [span] at e2
      rw [show above s ⟨m, cur, x, n, b⟩ = s.roof from ite_eq_left (by simp only; omega)]
      have : true = e := high.2
      exact ⟨(0, true, e), by simp [headAt, roof], by rw [roof, this]⟩
    | cons t ys =>
      have := high.1
      simp only [span] at e2
      rw [show above s ⟨m, cur, x, n, b⟩ = x + n from ite_eq_right (by simp only; omega)]
      exact ⟨(t.1, t.2, true), by simp [headAt, high.2.1], high.2.1⟩
  obtain ⟨h, h1, h2⟩ := ha
  have hr : fillRest s ⟨m, cur, x, n, b⟩ n = some ⟨m, cur, x, n, b⟩ := by
    unfold fillRest
    rw [ite_eq_right (by simp only; omega), ite_eq_right (by simp only; omega)]
    simp only [markAbove, h1, Option.bind_eq_bind, Option.bind_some, set_self h2]
  simp only [fillHeld, fillGap, Nat.lt_irrefl, gt_iff_lt, ite_false, Option.bind_eq_bind, Option.bind_some, hr]
  rw [ite_eq_right (by omega), set_self hm]

structure Resized (s : Spot) (m : Mem) (cur x n need : Nat) (xs ys : List Tile) (ok : Bool) (m' : Mem) (cur' k : Nat) : Prop where
  whole : ∃ ts, Whole s m' cur' ts ∧ helds s.lo ts = helds s.lo xs ++ (x, k) :: helds (x + n) ys
  up : cur ≤ cur'
  kept : Kept m m' (helds s.lo xs ++ helds (x + n) ys)
  data : ∀ y, x < y → y < x + n → y < x + k → m' y = m y
  fits : ok = true → need ≤ k
  refused : ok = false → m' = m ∧ cur' = cur ∧ k = n

theorem resize_ok {s : Spot} (hs : s.Fits) {m : Mem} {cur n need : Nat} {xs ys : List Tile} (o : Whole s m cur (xs ++ (n, true) :: ys)) (hn : 32 ≤ need) (room : Bool) :
    ∃ ok m' cur' k, resize s m cur (s.lo + span xs) need room = some (ok, m', cur', k) ∧ Resized s m cur (s.lo + span xs) n need xs ys ok m' cur' k := by
  obtain ⟨b, h1, h2, q⟩ := own_ok o
  have hh : helds s.lo (xs ++ (n, true) :: ys) = helds s.lo xs ++ (s.lo + span xs, n) :: helds (s.lo + span xs + n) ys := by rw [helds_append]; simp [helds]
  unfold resize
  simp only [h1, Option.bind_eq_bind, Option.bind_some]
  by_cases c1 : need ≤ n ∧ n - need < 32
  · exact ⟨true, m, cur, n, ite_eq_left c1, ⟨_, o, hh⟩, Nat.le_refl _, fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ => c1.1, fun h => by cases h⟩
  · rw [ite_eq_right c1]
    obtain ⟨m₁, j, c', ys', a0, a1, a2, a3, a4, a5, a6⟩ := swallow_up_ok hs q (by simp only; omega)
    simp only at a1 a2 a4 a5 a6
    simp only [a0, Option.bind_some]
    by_cases c2 : n + j < need ∧ (s.lo + span xs + (n + j) ≠ cur ∨ room = false)
    · have hm : m (s.lo + span xs) = .head n true b := by
        unfold headAt at h1
        split at h1
        · rename_i e; rw [e]; cases h1; rfl
        · cases h1
      rw [ite_eq_left c2, held_again hm h2 q]
      exact ⟨false, m, cur, n, rfl, ⟨_, o, hh⟩, Nat.le_refl _, fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun h => (by cases h), fun _ => ⟨rfl, rfl, rfl⟩⟩
    · rw [ite_eq_right c2, a1]
      simp only [Option.bind_some]
      by_cases c3 : n + j < need
      · have hc : s.lo + span xs + (n + j) = cur := by
          by_cases h : s.lo + span xs + (n + j) = cur
          · exact h
          · exact absurd ⟨c3, .inl h⟩ c2
        rw [ite_eq_left c3, show rise ⟨m₁, cur, s.lo + span xs, n + j, b⟩ (s.lo + span xs + need) =
            some ⟨m₁, s.lo + span xs + need, s.lo + span xs, n + j + (s.lo + span xs + need - cur), b⟩ from ite_eq_right (by simp only; omega)]
        obtain ⟨low, ⟨e, high, roof⟩, last, L, l⟩ := a2
        simp only at low high roof last l
        have hy : ys' = [] := by
          cases ys' with
          | nil => rfl
          | cons t ts => have := laid_end _ high; have := high.1; simp only [span] at *; omega
        subst hy
        have hz : s.lo + span xs + (n + j + (s.lo + span xs + need - cur)) = s.lo + span xs + need := by omega
        have q' : Open s ⟨m₁, s.lo + span xs + need, s.lo + span xs, n + j + (s.lo + span xs + need - cur), b⟩ c' xs [] :=
          ⟨low, ⟨e, ⟨hz, high.2⟩, roof⟩, last, L, linked_same l fun p => by simp [freeOf, frees]⟩
        obtain ⟨m₂, k, ts, b1, b2, b3, b4, b5, b6, b7, b8⟩ := fill_held_ok hs q' (gap := 0) hn (.inl rfl) (by simp only; omega) (.inl trivial)
        simp only [Nat.add_zero] at b1 b3 b4 b5 b6 b7 b8
        simp only [helds] at a4 b6 b7
        rw [a4] at b6 b7
        refine ⟨true, m₂, _, k, by simp only [Option.bind_some, b1], ⟨ts, b5, b6⟩, by omega, a5.trans b7, fun y y1 y2 y3 => ?_, fun _ => b2, fun h => by cases h⟩
        exact (b8 y y1 y3).trans (a6 y (by omega) y2)
      · rw [ite_eq_right c3]
        obtain ⟨m₂, k, ts, b1, b2, b3, b4, b5, b6, b7, b8⟩ := fill_held_ok hs a2 (gap := 0) hn (.inl rfl) (by simp only; omega) (.inl a3)
        simp only [Nat.add_zero] at b1 b3 b4 b5 b6 b7 b8
        rw [a4] at b6 b7
        exact ⟨true, m₂, cur, k, by simp only [Option.bind_some, b1], ⟨ts, b5, b6⟩, Nat.le_refl _, a5.trans b7, fun y y1 y2 y3 => (b8 y y1 y3).trans (a6 y (by omega) y2),
          fun _ => b2, fun h => by cases h⟩

theorem whole_write {s : Spot} (hs : s.Fits) {m : Mem} {cur : Nat} {ts : List Tile} (o : Whole s m cur ts) {p : Nat × Nat} (hp : p ∈ helds s.lo ts) {x : Nat}
    (h1 : p.1 < x) (h2 : x < p.1 + p.2) (c : Cell) : Whole s (m.set x c) cur ts := by
  obtain ⟨⟨e, laid, roof⟩, last, L, l⟩ := o
  have b2 := hs.bins_low
  have b3 := hs.none_low
  have b4 := hs.roof_low
  have p1 := helds_in _ _ _ hp
  have hd : Spread s (fun p => p ∈ frees s.lo ts) := by
    have := free_spread (s := s) (m₂ := m) (ys := []) (a₂ := cur) (z := cur) (c := e) laid ⟨rfl, rfl⟩ (Nat.le_refl _)
    exact ⟨fun p h => this.low p (.inl h), fun p h => this.wide p (.inl h), fun p q h g => this.apart p q (.inl h) (.inl g)⟩
  refine ⟨⟨e, laid_inner ts c laid (held_inner ts hp h1 h2), (set_ne _ (by omega)).trans roof⟩, (set_ne _ (by omega)).trans last, L, linked_frame l (fun y _ hy => set_ne _ ?_) hs hd⟩
  rintro rfl
  refine not_place hs (by omega) (fun q hq => ?_) hy
  have := free_held_apart _ hq hp
  have := hd.wide q hq
  omega

structure Run where
  mem : Mem
  cur : Nat
  live : Nat × Nat → Prop

inductive Call (s : Spot) : Run → Run → Prop
  | found {r b i x h gap need m' y k} : b < 64 → walk r.mem s.none (s.bins + 8 * b) i = some x → x ≠ s.none → headAt r.mem x = some h → 32 ≤ need →
      gap = 0 ∨ 32 ≤ gap → gap + need ≤ h.1 → takeFound s r.mem r.cur x gap need = some (m', y, k) →
      Call s r ⟨m', r.cur, fun p => r.live p ∨ p = (y, k)⟩
  | top {r gap need m' cur' y k} : 32 ≤ need → gap = 0 ∨ 32 ≤ gap → takeTop s r.mem r.cur gap need = some (.got m' cur' y k) →
      Call s r ⟨m', cur', fun p => r.live p ∨ p = (y, k)⟩
  | give {r x n m'} : r.live (x, n) → give s r.mem r.cur x = some m' → Call s r ⟨m', r.cur, fun p => r.live p ∧ p ≠ (x, n)⟩
  | resize {r x n need room ok m' cur' k} : r.live (x, n) → 32 ≤ need → resize s r.mem r.cur x need room = some (ok, m', cur', k) →
      Call s r ⟨m', cur', fun p => (r.live p ∧ p ≠ (x, n)) ∨ p = (x, k)⟩
  | write {r p x c} : r.live p → p.1 < x → x < p.1 + p.2 → Call s r ⟨r.mem.set x c, r.cur, r.live⟩

inductive Calls (s : Spot) : Run → Run → Prop
  | refl {r} : Calls s r r
  | step {r t u} : Calls s r t → Call s t u → Calls s r u

def Sane (s : Spot) (r : Run) : Prop := ∃ ts, Whole s r.mem r.cur ts ∧ ∀ p, r.live p ↔ p ∈ helds s.lo ts

theorem not_twice {ts : List Tile} {a : Nat} {p : Nat × Nat} {us vs : List (Nat × Nat)} (h : helds a ts = us ++ p :: vs) (hp : 0 < p.2) : p ∉ us ∧ p ∉ vs := by
  have ha := helds_apart ts a
  rw [h, List.pairwise_append] at ha
  obtain ⟨_, a2, a3⟩ := ha
  exact ⟨fun h => by have := a3 p h p List.mem_cons_self; omega, fun h => by have := (List.pairwise_cons.mp a2).1 p h; omega⟩

theorem call_sane {s : Spot} (hs : s.Fits) {r t : Run} (g : Sane s r) (h : Call s r t) : Sane s t := by
  obtain ⟨ts, o, hl⟩ := g
  cases h with
  | @found b i x h gap need m' y k h1 h2 h3 h4 h5 h6 h7 h8 =>
    obtain ⟨x', w1, w2⟩ := a_link_names_a_free_block_or_the_end hs o h1 i
    rw [h2] at w1; cases w1
    obtain ⟨n, w2, _⟩ := w2.resolve_left h3
    obtain ⟨xs, ys, rfl, rfl⟩ := free_split ts w2
    obtain ⟨⟨e, laid, _⟩, _⟩ := id o
    obtain ⟨b', _, n1, hm, _, _⟩ := laid_middle s.lo laid
    simp only [headAt, hm, Option.some.injEq] at h4
    subst h4
    obtain ⟨m₁, k', us, a1, _, _, a4, a5, _⟩ := take_found_ok hs o h5 h6 h7
    rw [h8] at a1; cases a1
    refine ⟨us, a4, fun p => ?_⟩
    have hh : helds s.lo (xs ++ (n, false) :: ys) = helds s.lo xs ++ helds (s.lo + span xs + n) ys := by rw [helds_append]; simp [helds]
    simp only [hl p, hh, a5, List.mem_append, List.mem_cons]
    constructor
    · rintro ((h | h) | h)
      · exact .inl h
      · exact .inr (.inr h)
      · exact .inr (.inl h)
    · rintro (h | h | h)
      · exact .inl (.inl h)
      · exact .inr h
      · exact .inl (.inr h)
  | @top gap need m' cur' y k h1 h2 h3 =>
    rcases take_top_ok hs o h1 h2 with ⟨_, _, a, _⟩ | ⟨m₁, c₁, x₁, us, a1, _, _, a4, a5, _⟩
    · rw [h3] at a; cases a
    · rw [h3] at a1; cases a1
      exact ⟨us, a4, fun p => by simp only [hl p, a5, List.mem_append, List.mem_singleton]⟩
  | @give x n m' h1 h2 =>
    obtain ⟨xs, ys, rfl, rfl⟩ := held_split ts ((hl _).mp h1)
    obtain ⟨m₁, us, a1, a2, a3, _⟩ := give_ok hs o
    rw [h2] at a1; cases a1
    have hh : helds s.lo (xs ++ (n, true) :: ys) = helds s.lo xs ++ (s.lo + span xs, n) :: helds (s.lo + span xs + n) ys := by rw [helds_append]; simp [helds]
    obtain ⟨_, n1, _⟩ := own_ok o |>.choose_spec
    obtain ⟨u1, u2⟩ := not_twice hh (by simp only; omega)
    refine ⟨us, a2, fun p => ?_⟩
    simp only [hl p, hh, a3, List.mem_append, List.mem_cons]
    constructor
    · rintro ⟨h | h | h, g⟩
      · exact .inl h
      · exact absurd h g
      · exact .inr h
    · rintro (h | h)
      · exact ⟨.inl h, by rintro rfl; exact u1 h⟩
      · exact ⟨.inr (.inr h), by rintro rfl; exact u2 h⟩
  | @resize x n need room ok m' cur' k h1 h2 h3 =>
    obtain ⟨xs, ys, rfl, rfl⟩ := held_split ts ((hl _).mp h1)
    obtain ⟨ok', m₁, c₁, k₁, a1, a2⟩ := resize_ok hs o h2 room
    rw [h3] at a1; cases a1
    obtain ⟨us, a3, a4⟩ := a2.whole
    have hh : helds s.lo (xs ++ (n, true) :: ys) = helds s.lo xs ++ (s.lo + span xs, n) :: helds (s.lo + span xs + n) ys := by rw [helds_append]; simp [helds]
    obtain ⟨_, n1, _⟩ := own_ok o |>.choose_spec
    obtain ⟨u1, u2⟩ := not_twice hh (by simp only; omega)
    refine ⟨us, a3, fun p => ?_⟩
    simp only [hl p, hh, a4, List.mem_append, List.mem_cons]
    constructor
    · rintro (⟨h | h | h, g⟩ | h)
      · exact .inl h
      · exact absurd h g
      · exact .inr (.inr h)
      · exact .inr (.inl h)
    · rintro (h | h | h)
      · exact .inl ⟨.inl h, by rintro rfl; exact u1 h⟩
      · exact .inr h
      · exact .inl ⟨.inr (.inr h), by rintro rfl; exact u2 h⟩
  | write h1 h2 h3 => exact ⟨ts, whole_write hs o ((hl _).mp h1) h2 h3 _, hl⟩

theorem calls_sane {s : Spot} (hs : s.Fits) {r t : Run} (g : Sane s r) (h : Calls s r t) : Sane s t := by
  induction h with
  | refl => exact g
  | step _ h ih => exact call_sane hs ih h

def fresh (s : Spot) (m : Mem) : Run := ⟨started s m, s.lo, fun _ => False⟩

structure Loaded (s : Spot) (m : Mem) : Prop where
  fits : s.Fits
  none : m s.none = .head 0 true true
  roof : m s.roof = .head 0 true true

theorem fresh_sane {s : Spot} {m : Mem} (h : Loaded s m) : Sane s (fresh s m) := ⟨[], start_ok h.fits h.none h.roof, fun p => by simp [fresh, helds]⟩

theorem blocks_apart {s : Spot} {m : Mem} (h : Loaded s m) {r : Run} (hr : Calls s (fresh s m) r) {p q : Nat × Nat} (hp : r.live p) (hq : r.live q) (hne : p ≠ q) :
    p.1 + p.2 ≤ q.1 ∨ q.1 + q.2 ≤ p.1 := by
  obtain ⟨ts, _, hl⟩ := calls_sane h.fits (fresh_sane h) hr
  obtain ⟨i, hi, e1⟩ := List.getElem_of_mem ((hl p).mp hp)
  obtain ⟨j, hj, e2⟩ := List.getElem_of_mem ((hl q).mp hq)
  have ha := List.pairwise_iff_getElem.mp (helds_apart ts s.lo)
  rcases Nat.lt_trichotomy i j with g | g | g
  · have := ha i j hi hj g; rw [e1, e2] at this; exact .inl this
  · subst g; exact absurd (e1.symm.trans e2) hne
  · have := ha j i hj hi g; rw [e1, e2] at this; exact .inr this

theorem a_block_is_live_or_in_one_list {s : Spot} {m : Mem} (h : Loaded s m) {r : Run} (hr : Calls s (fresh s m) r) : ∃ ts,
    (∃ e, Laid r.mem s.lo true ts r.cur e) ∧ (∀ p, r.live p ↔ p ∈ helds s.lo ts) ∧ ∃ L : Nat → List Nat,
      (∀ b, b < 64 → Chain r.mem s.none (s.bins + 8 * b) (L b) ∧ (L b).Nodup) ∧ (∀ b, b < 64 → ∀ x ∈ L b, ∃ n, (x, n) ∈ frees s.lo ts) ∧
      ∀ x n, (x, n) ∈ frees s.lo ts → ∃ b, b < 64 ∧ x ∈ L b ∧ ∀ c, c < 64 → x ∈ L c → c = b := by
  obtain ⟨ts, o, hl⟩ := calls_sane h.fits (fresh_sane h) hr
  exact ⟨ts, o.laid.imp fun _ h => h.1, hl, each_free_block_is_in_one_list o⟩

theorem new_of_parts {s : Spot} {us : List Tile} {as bs : List (Nat × Nat)} {q : Nat × Nat} (h : helds s.lo us = as ++ q :: bs) :
    ∀ p ∈ as ++ bs, p.1 + p.2 ≤ q.1 ∨ q.1 + q.2 ≤ p.1 := by
  have ap := helds_apart us s.lo
  rw [h, List.pairwise_append] at ap
  obtain ⟨_, a2, a3⟩ := ap
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact .inl (a3 p hp q List.mem_cons_self)
  · exact .inr ((List.pairwise_cons.mp a2).1 p hp)

theorem a_block_from_a_list_is_new {s : Spot} (hs : s.Fits) {r : Run} (g : Sane s r) {x n gap need y k : Nat} {m' : Mem}
    (hx : ∀ ts, Whole s r.mem r.cur ts → (x, n) ∈ frees s.lo ts) (hn : 32 ≤ need) (hg : gap = 0 ∨ 32 ≤ gap) (hf : gap + need ≤ n)
    (h : takeFound s r.mem r.cur x gap need = some (m', y, k)) :
    ∀ p, r.live p → (p.1 + p.2 ≤ y ∨ y + k ≤ p.1) ∧ ∀ z, p.1 < z → z < p.1 + p.2 → m' z = r.mem z := by
  obtain ⟨ts, o, hl⟩ := g
  obtain ⟨xs, ys, rfl, rfl⟩ := free_split ts (hx ts o)
  obtain ⟨m₁, k₁, us, a1, _, _, _, a5, a6⟩ := take_found_ok hs o hn hg hf
  rw [h] at a1; cases a1
  have hh : helds s.lo (xs ++ (n, false) :: ys) = helds s.lo xs ++ helds (s.lo + span xs + n) ys := by rw [helds_append]; simp [helds]
  intro p hp
  have hp := (hl p).mp hp
  rw [hh] at hp
  exact ⟨new_of_parts a5 p hp, a6 p hp⟩

theorem a_block_from_the_top_is_new {s : Spot} (hs : s.Fits) {r : Run} (g : Sane s r) {gap need cur' y k : Nat} {m' : Mem}
    (hn : 32 ≤ need) (hg : gap = 0 ∨ 32 ≤ gap) (h : takeTop s r.mem r.cur gap need = some (.got m' cur' y k)) :
    ∀ p, r.live p → (p.1 + p.2 ≤ y ∨ y + k ≤ p.1) ∧ ∀ z, p.1 < z → z < p.1 + p.2 → m' z = r.mem z := by
  obtain ⟨ts, o, hl⟩ := g
  rcases take_top_ok hs o hn hg with ⟨_, _, a, _⟩ | ⟨m₁, c₁, x₁, us, a1, _, _, _, a5, a6⟩
  · rw [h] at a; cases a
  · rw [h] at a1; cases a1
    intro p hp
    have hp := (hl p).mp hp
    exact ⟨new_of_parts (bs := []) a5 p (by simpa using hp), a6 p hp⟩

theorem a_live_block_can_change_its_size {s : Spot} {m : Mem} (h : Loaded s m) {r : Run} (hr : Calls s (fresh s m) r) {x n need : Nat} (hx : r.live (x, n))
    (hn : 32 ≤ need) (room : Bool) : ∃ ok m' cur' k, resize s r.mem r.cur x need room = some (ok, m', cur', k) ∧ (ok = true → need ≤ k) ∧
      (ok = false → m' = r.mem ∧ cur' = r.cur ∧ k = n) ∧ (∀ y, x < y → y < x + n → y < x + k → m' y = r.mem y) ∧
      ∀ q, r.live q → q ≠ (x, n) → (x + k ≤ q.1 ∨ q.1 + q.2 ≤ x) ∧ ∀ y, q.1 < y → y < q.1 + q.2 → m' y = r.mem y := by
  obtain ⟨ts, o, hl⟩ := calls_sane h.fits (fresh_sane h) hr
  obtain ⟨xs, ys, rfl, rfl⟩ := held_split ts ((hl _).mp hx)
  obtain ⟨ok, m', cur', k, a1, a2⟩ := resize_ok h.fits o hn room
  refine ⟨ok, m', cur', k, a1, a2.fits, a2.refused, a2.data, fun q hq hne => ?_⟩
  have hh : helds s.lo (xs ++ (n, true) :: ys) = helds s.lo xs ++ (s.lo + span xs, n) :: helds (s.lo + span xs + n) ys := by rw [helds_append]; simp [helds]
  have hq := (hl q).mp hq
  rw [hh, List.mem_append, List.mem_cons] at hq
  obtain ⟨us, _, a4⟩ := a2.whole
  have ap := helds_apart us s.lo
  rw [a4, List.pairwise_append] at ap
  obtain ⟨_, p2, p3⟩ := ap
  rcases hq with hq | hq | hq
  · exact ⟨.inr (p3 q hq _ List.mem_cons_self), a2.kept q (List.mem_append.mpr (.inl hq))⟩
  · exact absurd hq hne
  · exact ⟨.inl ((List.pairwise_cons.mp p2).1 q hq), a2.kept q (List.mem_append.mpr (.inr hq))⟩

theorem a_live_block_can_go {s : Spot} {m : Mem} (h : Loaded s m) {r : Run} (hr : Calls s (fresh s m) r) {x n : Nat} (hx : r.live (x, n)) :
    ∃ m', give s r.mem r.cur x = some m' ∧ ∀ q, r.live q → q ≠ (x, n) → ∀ y, q.1 < y → y < q.1 + q.2 → m' y = r.mem y := by
  obtain ⟨ts, o, hl⟩ := calls_sane h.fits (fresh_sane h) hr
  obtain ⟨xs, ys, rfl, rfl⟩ := held_split ts ((hl _).mp hx)
  obtain ⟨m', us, a1, _, _, a4⟩ := give_ok h.fits o
  refine ⟨m', a1, fun q hq hne => a4 q ?_⟩
  have hh : helds s.lo (xs ++ (n, true) :: ys) = helds s.lo xs ++ (s.lo + span xs, n) :: helds (s.lo + span xs + n) ys := by rw [helds_append]; simp [helds]
  have hq := (hl q).mp hq
  rw [hh, List.mem_append, List.mem_cons] at hq
  rcases hq with hq | hq | hq
  · exact List.mem_append.mpr (.inl hq)
  · exact absurd hq hne
  · exact List.mem_append.mpr (.inr hq)

theorem loaded : Loaded small ((void.set 512 (.head 0 true true)).set 544 (.head 0 true true)) := ⟨small_fits, rfl, rfl⟩

def atTop (m : Mem) (cur need : Nat) : Option (Mem × Nat × Nat) := match takeTop small m cur 0 need with
  | some (.got m cur x _) => some (m, cur, x)
  | _ => none

def life : Option (List Nat) := do
  let (m, cur, x) ← atTop bare 1024 48
  let (m, cur, y) ← atTop m cur 48
  let (no, m, cur, k₁) ← resize small m cur x 96 true
  let (yes, m, cur, k₂) ← resize small m cur y 96 true
  let (_, m, cur, k₃) ← resize small m cur y 32 true
  let rest ← walk m 512 (8 * bin 64) 0
  let m ← give small m cur y
  let whole ← walk m 512 (8 * bin 96) 0
  let (_, m, cur, k₄) ← resize small m cur x 144 false
  let none_left ← walk m 512 (8 * bin 96) 0
  some [x, y, no.toNat, k₁, yes.toNat, k₂, k₃, rest, whole, k₄, none_left, cur]

theorem a_life_of_two_blocks : life = some [1024, 1072, 0, 48, 1, 96, 32, 1104, 1072, 144, 512, 1168] := by decide +kernel

end Core.Links
