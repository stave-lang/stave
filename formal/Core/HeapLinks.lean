import Core.HeapRuns

namespace Core.Links

open Core.Heap

structure Spot where
  lo : Nat
  bins : Nat
  none : Nat
  roof : Nat

structure Spot.Fits (s : Spot) : Prop where
  bins_low : s.bins + 512 ≤ s.lo
  none_low : s.none + 32 ≤ s.lo
  roof_low : s.roof + 8 ≤ s.lo
  bins_none : s.bins + 512 ≤ s.none ∨ s.none + 32 ≤ s.bins
  bins_roof : s.bins + 512 ≤ s.roof ∨ s.roof + 8 ≤ s.bins
  none_roof : s.none + 32 ≤ s.roof ∨ s.roof + 8 ≤ s.none

def bin (n : Nat) : Nat := if n < 64 then (if n < 48 then 0 else 1) else min (2 * (n.log2 - 5) + n / 2 ^ (n.log2 - 1) % 2) 63

theorem bin_lt (n : Nat) : bin n < 64 := by
  unfold bin
  split
  · split <;> omega
  · omega

def frees : Nat → List Tile → List (Nat × Nat)
  | _, [] => []
  | a, (n, h) :: ts => if h then frees (a + n) ts else (a, n) :: frees (a + n) ts

theorem frees_append : ∀ (xs ys : List Tile) (a : Nat), frees a (xs ++ ys) = frees a xs ++ frees (a + span xs) ys
  | [], _, _ => by simp [frees, span]
  | (n, h) :: xs, ys, a => by
    simp only [List.cons_append, frees, span, frees_append xs ys, Nat.add_assoc]
    split <;> rfl

theorem frees_in : ∀ (ts : List Tile) (a : Nat), ∀ p ∈ frees a ts, a ≤ p.1 ∧ p.1 + p.2 ≤ a + span ts
  | [], _, p, hp => by simp [frees] at hp
  | (n, h) :: ts, a, p, hp => by
    simp only [frees] at hp
    simp only [span]
    split at hp
    · have := frees_in ts _ p hp; omega
    · rcases List.mem_cons.mp hp with rfl | hp
      · simp only; omega
      · have := frees_in ts _ p hp; omega

theorem frees_apart : ∀ (ts : List Tile) (a : Nat), (frees a ts).Pairwise fun p q => p.1 + p.2 ≤ q.1
  | [], _ => .nil
  | (n, h) :: ts, a => by
    simp only [frees]
    split
    · exact frees_apart ts _
    · exact List.pairwise_cons.mpr ⟨fun q hq => (frees_in ts _ q hq).1, frees_apart ts _⟩

theorem free_wide : ∀ (ts : List Tile) {m : Mem} {a : Nat} {b : Bool} {z : Nat} {e : Bool} {p : Nat × Nat}, Laid m a b ts z e → p ∈ frees a ts → 32 ≤ p.2
  | [], _, _, _, _, _, _, _, hp => by simp [frees] at hp
  | (n, held) :: ts, _, _, _, _, _, p, h, hp => by
    simp only [frees] at hp
    split at hp
    · exact free_wide ts h.2.2.2 hp
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact h.1
      · exact free_wide ts h.2.2.2 hp

theorem free_split : ∀ (ts : List Tile) {a x n : Nat}, (x, n) ∈ frees a ts → ∃ xs ys, ts = xs ++ (n, false) :: ys ∧ x = a + span xs
  | [], _, _, _, h => by simp [frees] at h
  | (k, held) :: ts, a, x, n, h => by
    have next : (x, n) ∈ frees (a + k) ts → ∃ xs ys, (k, held) :: ts = xs ++ (n, false) :: ys ∧ x = a + span xs := by
      intro h
      obtain ⟨xs, ys, rfl, h2⟩ := free_split ts h
      exact ⟨(k, held) :: xs, ys, rfl, by simp only [span]; omega⟩
    simp only [frees] at h
    split at h
    · exact next h
    · rename_i hh
      rcases List.mem_cons.mp h with h | h
      · cases h; exact ⟨[], ts, by simp only [Bool.not_eq_true] at hh; rw [hh]; rfl, rfl⟩
      · exact next h

theorem free_held_apart : ∀ (ts : List Tile) {a : Nat} {p q : Nat × Nat}, p ∈ frees a ts → q ∈ helds a ts → p.1 + p.2 ≤ q.1 ∨ q.1 + q.2 ≤ p.1
  | [], _, _, _, h, _ => by simp [frees] at h
  | (n, held) :: ts, a, p, q, h1, h2 => by
    cases held with
    | true =>
      simp only [frees, helds, ite_true] at h1 h2
      rcases List.mem_cons.mp h2 with rfl | h2
      · have := frees_in _ _ _ h1; simp only; omega
      · exact free_held_apart ts h1 h2
    | false =>
      simp only [frees, helds, Bool.false_eq_true, ite_false] at h1 h2
      rcases List.mem_cons.mp h1 with rfl | h1
      · have := helds_in _ _ _ h2; simp only; omega
      · exact free_held_apart ts h1 h2

theorem mem_apart {ts : List Tile} {a : Nat} {p q : Nat × Nat} (hp : p ∈ frees a ts) (hq : q ∈ frees a ts) : p = q ∨ p.1 + p.2 ≤ q.1 ∨ q.1 + q.2 ≤ p.1 := by
  obtain ⟨i, hi, e1⟩ := List.getElem_of_mem hp
  obtain ⟨j, hj, e2⟩ := List.getElem_of_mem hq
  have ha := List.pairwise_iff_getElem.mp (frees_apart ts a)
  rcases Nat.lt_trichotomy i j with g | g | g
  · have := ha i j hi hj g; rw [e1, e2] at this; exact .inr (.inl this)
  · subst g; exact .inl (e1.symm.trans e2)
  · have := ha j i hj hi g; rw [e1, e2] at this; exact .inr (.inr this)

theorem laid_far : ∀ (ts : List Tile) {m m' : Mem} {a : Nat} {b : Bool} {z : Nat} {e : Bool}, Laid m a b ts z e →
    (∀ y, a ≤ y → y < z → (∀ p ∈ frees a ts, y ≠ p.1 + 8 ∧ y ≠ p.1 + 16) → m' y = m y) → Laid m' a b ts z e
  | [], _, _, _, _, _, _, h, _ => h
  | (n, h) :: ts, _, _, a, _, z, _, hl, hf => by
    have hz := laid_end _ hl
    simp only [span] at hz
    obtain ⟨h1, h2, h3, h4⟩ := hl
    have hp : ∀ p ∈ frees a ((n, h) :: ts), p = (a, n) ∨ (p ∈ frees (a + n) ts ∧ a + n ≤ p.1) := by
      intro p hp
      simp only [frees] at hp
      split at hp
      · exact .inr ⟨hp, (frees_in _ _ _ hp).1⟩
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact .inl rfl
        · exact .inr ⟨hp, (frees_in _ _ _ hp).1⟩
    refine ⟨h1, ?_, fun e => ⟨(h3 e).1, ?_⟩, laid_far ts h4 fun y h5 h6 h7 => hf y (by omega) h6 fun p h8 => ?_⟩
    · rw [hf a (Nat.le_refl _) (by omega) fun p h8 => ?_, h2]
      rcases hp p h8 with rfl | ⟨_, h9⟩
      · simp only; omega
      · omega
    · rw [hf (a + n - 8) (by omega) (by omega) fun p h8 => ?_, (h3 e).2]
      rcases hp p h8 with rfl | ⟨_, h9⟩
      · simp only; omega
      · omega
    · rcases hp p h8 with rfl | ⟨h9, _⟩
      · simp only; omega
      · exact h7 p h9

def Chain (m : Mem) (z : Nat) : Nat → List Nat → Prop
  | l, [] => m l = .raw z
  | l, x :: xs => m l = .raw x ∧ m (x + 8) = .raw l ∧ Chain m z (x + 16) xs

def tip : Nat → List Nat → Nat
  | l, [] => l
  | _, x :: xs => tip (x + 16) xs

def first (z : Nat) : List Nat → Nat
  | [] => z
  | x :: _ => x

theorem set_ne {m : Mem} {x y : Nat} (c : Cell) (h : y ≠ x) : m.set x c y = m y := ite_eq_right h

theorem set_eq (m : Mem) (x : Nat) (c : Cell) : m.set x c x = c := ite_eq_left rfl

theorem tip_mem : ∀ (xs : List Nat) (l : Nat), tip l xs = l ∨ ∃ x ∈ xs, tip l xs = x + 16
  | [], _ => .inl rfl
  | x :: xs, l => by
    rcases tip_mem xs (x + 16) with h | ⟨y, h1, h2⟩
    · exact .inr ⟨x, List.mem_cons_self, h⟩
    · exact .inr ⟨y, List.mem_cons_of_mem _ h1, h2⟩

theorem first_mem (z : Nat) : ∀ (xs : List Nat), first z xs = z ∨ first z xs ∈ xs
  | [] => .inl rfl
  | _ :: _ => .inr List.mem_cons_self

theorem chain_first {m : Mem} {z : Nat} : ∀ {xs : List Nat} {l : Nat}, Chain m z l xs → m l = .raw (first z xs)
  | [], _, h => h
  | _ :: _, _, h => h.1

theorem chain_frame {m m' : Mem} {z : Nat} : ∀ {xs : List Nat} {l : Nat}, Chain m z l xs → m' l = m l →
    (∀ x ∈ xs, m' (x + 8) = m (x + 8) ∧ m' (x + 16) = m (x + 16)) → Chain m' z l xs
  | [], _, h, h1, _ => h1.trans h
  | x :: _, _, h, h1, h2 =>
    ⟨h1.trans h.1, (h2 x List.mem_cons_self).1.trans h.2.1, chain_frame h.2.2 (h2 x List.mem_cons_self).2 fun y hy => h2 y (List.mem_cons_of_mem _ hy)⟩

theorem chain_at {m : Mem} {z x : Nat} {ys : List Nat} : ∀ {xs : List Nat} {l : Nat}, Chain m z l (xs ++ x :: ys) →
    m (x + 8) = .raw (tip l xs) ∧ m (x + 16) = .raw (first z ys)
  | [], _, h => ⟨h.2.1, chain_first h.2.2⟩
  | _ :: xs, _, h => chain_at (z := z) (xs := xs) h.2.2

structure Clear (z l : Nat) (xs : List Nat) : Prop where
  once : xs.Nodup
  wide : ∀ x ∈ xs, ∀ y ∈ xs, x = y ∨ x + 32 ≤ y ∨ y + 32 ≤ x
  start : ∀ x ∈ xs, l ≠ x + 8 ∧ l ≠ x + 16 ∧ z + 8 ≠ x + 8 ∧ z + 8 ≠ x + 16
  last : z + 8 ≠ l

def cut (m : Mem) (back next : Nat) : Mem := (m.set (next + 8) (.raw back)).set back (.raw next)

theorem chain_cut {m : Mem} {z x : Nat} {ys : List Nat} : ∀ {xs : List Nat} {l : Nat}, Chain m z l (xs ++ x :: ys) → Clear z l (xs ++ x :: ys) →
    Chain (cut m (tip l xs) (first z ys)) z l (xs ++ ys)
  | [], l, h, c => by
    simp only [List.nil_append, tip] at h c ⊢
    cases ys with
    | nil => exact set_eq _ _ _
    | cons y ys =>
      have hy : y ∈ x :: y :: ys := by simp
      have c1 := c.start y hy
      have far : ∀ a ∈ ys, y + 32 ≤ a ∨ a + 32 ≤ y := fun a ha => by
        rcases c.wide y hy a (by simp [ha]) with rfl | h
        · exact absurd ha (List.nodup_cons.mp (List.nodup_cons.mp c.once).2).1
        · exact h
      refine ⟨set_eq _ _ _, ?_, chain_frame h.2.2.2.2 ?_ fun a ha => ⟨?_, ?_⟩⟩
      · simp only [cut, first]; rw [set_ne _ (by omega), set_eq]
      · simp only [cut, first]; rw [set_ne _ (by omega), set_ne _ (by omega)]
      · have := c.start a (by simp [ha]); have := far a ha
        simp only [cut, first]; rw [set_ne _ (by omega), set_ne _ (by omega)]
      · have := c.start a (by simp [ha]); have := far a ha
        simp only [cut, first]; rw [set_ne _ (by omega), set_ne _ (by omega)]
  | w :: xs, l, h, c => by
    have hw : w ∈ w :: (xs ++ x :: ys) := List.mem_cons_self
    have nd := List.nodup_cons.mp c.once
    have far : ∀ a ∈ xs ++ x :: ys, w + 32 ≤ a ∨ a + 32 ≤ w := fun a ha => by
      rcases c.wide w hw a (List.mem_cons_of_mem _ ha) with rfl | h
      · exact absurd ha nd.1
      · exact h
    have c1 := c.start w hw
    have ih := chain_cut (xs := xs) (l := w + 16) h.2.2 ⟨nd.2, fun a ha b hb => c.wide a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb),
      fun a ha => by have := far a ha; have := c.start a (List.mem_cons_of_mem _ ha); omega, by omega⟩
    have h1 : (l ≠ first z ys + 8 ∧ w + 8 ≠ first z ys + 8) := by
      rcases first_mem z ys with e | e
      · rw [e]; have := c.last; omega
      · have := c.start (first z ys) (by simp [e]); have := far (first z ys) (by simp [e]); omega
    have h2 : l ≠ tip (w + 16) xs ∧ w + 8 ≠ tip (w + 16) xs := by
      rcases tip_mem xs (w + 16) with e | ⟨a, ha, e⟩
      · rw [e]; omega
      · rw [e]; have := c.start a (by simp [ha]); have := far a (by simp [ha]); omega
    refine ⟨?_, ?_, ih⟩
    · simp only [tip, cut]; rw [set_ne _ h2.1, set_ne _ h1.1]; exact h.1
    · simp only [tip, cut]; rw [set_ne _ h2.2, set_ne _ h1.2]; exact h.2.1

def linked (m : Mem) (x l next : Nat) : Mem := (((m.set (x + 8) (.raw l)).set (x + 16) (.raw next)).set (next + 8) (.raw (x + 16))).set l (.raw x)

theorem chain_link {m : Mem} {z l x : Nat} {xs : List Nat} (h : Chain m z l xs) (c : Clear z l (x :: xs)) :
    Chain (linked m x l (first z xs)) z l (x :: xs) := by
  have nd := List.nodup_cons.mp c.once
  have far : ∀ a ∈ xs, x + 32 ≤ a ∨ a + 32 ≤ x := fun a ha => by
    rcases c.wide x List.mem_cons_self a (List.mem_cons_of_mem _ ha) with rfl | h
    · exact absurd ha nd.1
    · exact h
  have c1 := c.start x List.mem_cons_self
  have c2 := c.last
  refine ⟨set_eq _ _ _, ?_, ?_⟩
  · have : x + 8 ≠ first z xs + 8 := by
      rcases first_mem z xs with e | e
      · rw [e]; omega
      · have := far _ e; omega
    simp only [linked]; rw [set_ne _ (by omega), set_ne _ this, set_ne _ (by omega), set_eq]
  · cases xs with
    | nil => simp only [first] at *; show linked _ _ _ _ _ = _; simp only [linked]; rw [set_ne _ (by omega), set_ne _ (by omega), set_eq]
    | cons y ys =>
      have d1 := far y List.mem_cons_self
      have d2 := c.start y (by simp)
      have far' : ∀ a ∈ ys, y + 32 ≤ a ∨ a + 32 ≤ y := fun a ha => by
        rcases c.wide y (by simp) a (by simp [ha]) with rfl | h
        · exact absurd ha (List.nodup_cons.mp nd.2).1
        · exact h
      refine ⟨?_, ?_, chain_frame h.2.2 ?_ fun a ha => ?_⟩
      · simp only [linked, first]; rw [set_ne _ (by omega), set_ne _ (by omega), set_eq]
      · simp only [linked, first]; rw [set_ne _ (by omega), set_eq]
      · simp only [linked, first]; rw [set_ne _ (by omega), set_ne _ (by omega), set_ne _ (by omega), set_ne _ (by omega)]
      · have e1 := far a (List.mem_cons_of_mem _ ha)
        have e2 := far' a ha
        have e3 := c.start a (by simp [ha])
        constructor <;> simp only [linked, first] <;> rw [set_ne _ (by omega), set_ne _ (by omega), set_ne _ (by omega), set_ne _ (by omega)]

structure Linked (s : Spot) (m : Mem) (F : Nat × Nat → Prop) (L : Nat → List Nat) : Prop where
  chain : ∀ b, b < 64 → Chain m s.none (s.bins + 8 * b) (L b)
  once : ∀ b, b < 64 → (L b).Nodup
  same : ∀ b, b < 64 → ∀ x, x ∈ L b ↔ ∃ n, F (x, n) ∧ bin n = b

structure Spread (s : Spot) (F : Nat × Nat → Prop) : Prop where
  low : ∀ p, F p → s.lo ≤ p.1
  wide : ∀ p, F p → 32 ≤ p.2
  apart : ∀ p q, F p → F q → p = q ∨ p.1 + p.2 ≤ q.1 ∨ q.1 + q.2 ≤ p.1

def Place (s : Spot) (F : Nat × Nat → Prop) (y : Nat) : Prop :=
  y = s.none + 8 ∨ (∃ b, b < 64 ∧ y = s.bins + 8 * b) ∨ ∃ p, F p ∧ (y = p.1 + 8 ∨ y = p.1 + 16)

theorem linked_frame {s : Spot} {m m' : Mem} {F : Nat × Nat → Prop} {L : Nat → List Nat} (l : Linked s m F L)
    (h : ∀ y, y ≠ s.none + 8 → Place s F y → m' y = m y) (hs : s.Fits) (d : Spread s F) : Linked s m' F L := by
  refine ⟨fun b hb => chain_frame (l.chain b hb) (h _ ?_ (.inr (.inl ⟨b, hb, rfl⟩))) fun x hx => ?_, l.once, l.same⟩
  · have := hs.bins_none; omega
  · obtain ⟨n, h1, _⟩ := (l.same b hb x).mp hx
    have h2 := d.low _ h1
    have h3 := hs.none_low
    simp only at h2
    exact ⟨h _ (by omega) (.inr (.inr ⟨_, h1, .inl rfl⟩)), h _ (by omega) (.inr (.inr ⟨_, h1, .inr rfl⟩))⟩

theorem the_back_word_of_the_end_may_hold_anything {s : Spot} {m : Mem} {F : Nat × Nat → Prop} {L : Nat → List Nat} (hs : s.Fits) (d : Spread s F)
    (l : Linked s m F L) (c : Cell) : Linked s (m.set (s.none + 8) c) F L :=
  linked_frame l (fun _ hy _ => set_ne _ hy) hs d

theorem linked_clear {s : Spot} {m : Mem} {F : Nat × Nat → Prop} {L : Nat → List Nat} (hs : s.Fits) (d : Spread s F) (l : Linked s m F L) {b : Nat} (hb : b < 64) :
    Clear s.none (s.bins + 8 * b) (L b) := by
  have h1 := hs.bins_low
  have h2 := hs.none_low
  refine ⟨l.once b hb, fun x hx y hy => ?_, fun x hx => ?_, by have := hs.bins_none; omega⟩
  · obtain ⟨n, a1, _⟩ := (l.same b hb x).mp hx
    obtain ⟨k, a2, _⟩ := (l.same b hb y).mp hy
    have w1 := d.wide _ a1
    have w2 := d.wide _ a2
    rcases d.apart _ _ a1 a2 with h | h
    · exact .inl (congrArg Prod.fst h)
    · simp only at h w1 w2; omega
  · obtain ⟨n, a1, _⟩ := (l.same b hb x).mp hx
    have := d.low _ a1
    simp only at this; omega

theorem linked_other {s : Spot} {m : Mem} {F : Nat × Nat → Prop} {L : Nat → List Nat} (d : Spread s F) (l : Linked s m F L) {b c : Nat} (hb : b < 64) (hc : c < 64)
    (hne : c ≠ b) {x y : Nat} (hx : x ∈ L b) (hy : y ∈ L c) : x + 32 ≤ y ∨ y + 32 ≤ x := by
  obtain ⟨n, a1, a2⟩ := (l.same b hb x).mp hx
  obtain ⟨k, a3, a4⟩ := (l.same c hc y).mp hy
  have w1 := d.wide _ a1
  have w2 := d.wide _ a3
  rcases d.apart _ _ a1 a3 with h | h
  · cases h; exact absurd (a4.symm.trans a2) hne
  · simp only at h w1 w2; omega

def wordAt (m : Mem) (x : Nat) : Option Nat := match m x with
  | .raw v => some v
  | _ => none

def unlink (m : Mem) (x : Nat) : Option Mem := do
  let back ← wordAt m (x + 8)
  let next ← wordAt m (x + 16)
  some (cut m back next)

theorem unlink_ok {s : Spot} {m : Mem} {F F' : Nat × Nat → Prop} {L : Nat → List Nat} (hs : s.Fits) (d : Spread s F) (l : Linked s m F L) {x n : Nat}
    (hx : F (x, n)) (hF : ∀ p, F' p ↔ F p ∧ p.1 ≠ x) :
    ∃ m' L', unlink m x = some m' ∧ Linked s m' F' L' ∧ ∀ y, ¬ Place s F y → m' y = m y := by
  have hb := bin_lt n
  have hin : x ∈ L (bin n) := (l.same _ hb x).mpr ⟨n, hx, rfl⟩
  obtain ⟨as, bs, hL⟩ := List.append_of_mem hin
  have ch := l.chain _ hb
  have cl := linked_clear hs d l hb
  have od := l.once _ hb
  rw [hL] at ch cl od
  obtain ⟨h1, h2⟩ := chain_at ch
  have sub : ∀ a, a ∈ as ∨ a ∈ bs → a ∈ L (bin n) := fun a ha => by rw [hL]; rcases ha with h | h <;> simp [h]
  have hfirst : first s.none bs = s.none ∨ first s.none bs ∈ L (bin n) := (first_mem s.none bs).imp id fun h => sub _ (.inr h)
  have htip : tip (s.bins + 8 * bin n) as = s.bins + 8 * bin n ∨ ∃ a ∈ L (bin n), tip (s.bins + 8 * bin n) as = a + 16 :=
    (tip_mem as _).imp id fun ⟨a, ha, h⟩ => ⟨a, sub _ (.inl ha), h⟩
  have b1 := hs.bins_none
  have b2 := hs.bins_low
  have b3 := hs.none_low
  refine ⟨cut m (tip (s.bins + 8 * bin n) as) (first s.none bs), fun c => if c = bin n then as ++ bs else L c, ?_, ⟨fun c hc => ?_, fun c hc => ?_, fun c hc y => ?_⟩, fun y hy => ?_⟩
  · simp [unlink, wordAt, h1, h2]
  · by_cases hcb : c = bin n
    · subst hcb; rw [ite_eq_left rfl]; exact chain_cut ch cl
    · rw [ite_eq_right hcb]
      have cc := linked_clear hs d l hc
      refine chain_frame (l.chain c hc) ?_ fun y hy => ?_
      · simp only [cut]
        rw [set_ne, set_ne]
        · rcases hfirst with e | e
          · rw [e]; omega
          · obtain ⟨k, k1, _⟩ := (l.same _ hb _).mp e; have := d.low _ k1; simp only at this; omega
        · rcases htip with e | ⟨a, ha, e⟩
          · rw [e]; omega
          · obtain ⟨k, k1, _⟩ := (l.same _ hb _).mp ha; have := d.low _ k1; simp only at this; omega
      · obtain ⟨k, k1, _⟩ := (l.same _ hc _).mp hy
        have k2 := d.low _ k1
        simp only at k2
        have e1 : y + 8 ≠ first s.none bs + 8 ∧ y + 16 ≠ first s.none bs + 8 := by
          rcases hfirst with e | e
          · rw [e]; omega
          · have := linked_other d l hb hc hcb e hy; omega
        have e2 : y + 8 ≠ tip (s.bins + 8 * bin n) as ∧ y + 16 ≠ tip (s.bins + 8 * bin n) as := by
          rcases htip with e | ⟨a, ha, e⟩
          · rw [e]; omega
          · rw [e]; have := linked_other d l hb hc hcb ha hy; omega
        simp only [cut]
        exact ⟨by rw [set_ne _ e2.1, set_ne _ e1.1], by rw [set_ne _ e2.2, set_ne _ e1.2]⟩
  · by_cases hcb : c = bin n
    · simp only [hcb, ite_true]
      exact od.sublist (List.Sublist.append_left (List.sublist_cons_self _ _) _)
    · simp only [hcb, ite_false]; exact l.once c hc
  · by_cases hcb : c = bin n
    · simp only [hcb, ite_true]
      have e1 : y ∈ as ++ bs ↔ y ∈ L (bin n) ∧ y ≠ x := by
        rw [hL]
        obtain ⟨_, o1, o2⟩ := List.nodup_append.mp od
        have : ¬ (x ∈ as ∨ x ∈ bs) := by
          rintro (h | h)
          · exact o2 x h x List.mem_cons_self rfl
          · exact (List.nodup_cons.mp o1).1 h
        simp only [List.mem_append, List.mem_cons] at this ⊢
        constructor
        · intro h; exact ⟨h.imp id .inr, by rintro rfl; exact this h⟩
        · rintro ⟨h | h | h, h'⟩
          · exact .inl h
          · exact absurd h h'
          · exact .inr h
      rw [e1, l.same _ hb]
      constructor
      · rintro ⟨⟨k, k1, k2⟩, h⟩; exact ⟨k, (hF _).mpr ⟨k1, h⟩, k2⟩
      · rintro ⟨k, k1, k2⟩; exact ⟨⟨k, ((hF _).mp k1).1, k2⟩, ((hF _).mp k1).2⟩
    · simp only [hcb, ite_false]
      rw [l.same c hc]
      constructor
      · rintro ⟨k, k1, k2⟩
        refine ⟨k, (hF _).mpr ⟨k1, ?_⟩, k2⟩
        rintro rfl
        rcases d.apart _ _ hx k1 with h | h
        · cases h; exact hcb k2.symm
        · have := d.wide _ hx; have := d.wide _ k1; simp only at *; omega
      · rintro ⟨k, k1, k2⟩; exact ⟨k, ((hF _).mp k1).1, k2⟩
  · simp only [cut]
    rw [set_ne, set_ne]
    · rintro rfl
      rcases hfirst with e | e
      · exact hy (.inl (by rw [e]))
      · obtain ⟨k, k1, _⟩ := (l.same _ hb _).mp e; exact hy (.inr (.inr ⟨_, k1, .inl rfl⟩))
    · rintro rfl
      rcases htip with e | ⟨a, ha, e⟩
      · exact hy (.inr (.inl ⟨_, hb, e⟩))
      · obtain ⟨k, k1, _⟩ := (l.same _ hb _).mp ha; exact hy (.inr (.inr ⟨_, k1, .inr e⟩))

def link (s : Spot) (m : Mem) (x b : Nat) : Option Mem := do
  let m := m.set (x + 8) (.raw (s.bins + 8 * b))
  let next ← wordAt m (s.bins + 8 * b)
  some (((m.set (x + 16) (.raw next)).set (next + 8) (.raw (x + 16))).set (s.bins + 8 * b) (.raw x))

theorem link_ok {s : Spot} {m : Mem} {F F' : Nat × Nat → Prop} {L : Nat → List Nat} (hs : s.Fits) (d' : Spread s F') (l : Linked s m F L) {x n : Nat}
    (hF : ∀ p, F' p ↔ F p ∨ p = (x, n)) (new : ∀ p, F p → p.1 ≠ x) :
    ∃ m' L', link s m x (bin n) = some m' ∧ Linked s m' F' L' ∧ ∀ y, ¬ Place s F y → y ≠ x + 8 → y ≠ x + 16 → m' y = m y := by
  have d : Spread s F := ⟨fun p h => d'.low p ((hF p).mpr (.inl h)), fun p h => d'.wide p ((hF p).mpr (.inl h)),
    fun p q h g => d'.apart p q ((hF p).mpr (.inl h)) ((hF q).mpr (.inl g))⟩
  have hx : F' (x, n) := (hF _).mpr (.inr rfl)
  have hb := bin_lt n
  have x1 := d'.low _ hx
  have x2 := d'.wide _ hx
  simp only at x1 x2
  have b1 := hs.bins_none
  have b2 := hs.bins_low
  have b3 := hs.none_low
  have far : ∀ c, c < 64 → ∀ a ∈ L c, s.lo ≤ a ∧ (x + 32 ≤ a ∨ a + 32 ≤ x) := by
    intro c hc a ha
    obtain ⟨k, k1, _⟩ := (l.same c hc a).mp ha
    have k2 := d.low _ k1
    have k3 := d.wide _ k1
    have k4 := new _ k1
    rcases d'.apart _ _ hx ((hF _).mpr (.inl k1)) with h | h
    · cases h; exact absurd rfl k4
    · simp only at *; omega
  have cl := linked_clear hs d l hb
  have ch := l.chain _ hb
  have hn := chain_first ch
  have hfirst := first_mem s.none (L (bin n))
  refine ⟨linked m x (s.bins + 8 * bin n) (first s.none (L (bin n))), fun c => if c = bin n then x :: L c else L c, ?_, ⟨fun c hc => ?_, fun c hc => ?_, fun c hc y => ?_⟩, fun y hy y1 y2 => ?_⟩
  · have : (m.set (x + 8) (.raw (s.bins + 8 * bin n))) (s.bins + 8 * bin n) = .raw (first s.none (L (bin n))) := by rw [set_ne _ (by omega)]; exact hn
    simp [link, wordAt, this, linked]
  · by_cases hcb : c = bin n
    · subst hcb
      rw [ite_eq_left rfl]
      refine chain_link ch ⟨List.nodup_cons.mpr ⟨fun h => ?_, cl.once⟩, fun a ha b hb' => ?_, fun a ha => ?_, cl.last⟩
      · have := far _ hb _ h; omega
      · rcases List.mem_cons.mp ha with h1 | h1 <;> rcases List.mem_cons.mp hb' with h2 | h2
        · exact .inl (h1.trans h2.symm)
        · rw [h1]; exact .inr (far _ hb _ h2).2
        · rw [h2]; exact .inr (far _ hb _ h1).2.symm
        · exact cl.wide a h1 b h2
      · rcases List.mem_cons.mp ha with h1 | h1
        · omega
        · exact cl.start a h1
    · rw [ite_eq_right hcb]
      refine chain_frame (l.chain c hc) ?_ fun y hy => ?_
      · have : s.bins + 8 * c ≠ first s.none (L (bin n)) + 8 := by
          rcases hfirst with e | e
          · rw [e]; omega
          · have := far _ hb _ e; omega
        simp only [linked]; rw [set_ne _ (by omega), set_ne _ this, set_ne _ (by omega), set_ne _ (by omega)]
      · have y1 := far _ hc _ hy
        have y2 : y + 8 ≠ first s.none (L (bin n)) + 8 ∧ y + 16 ≠ first s.none (L (bin n)) + 8 := by
          rcases hfirst with e | e
          · rw [e]; omega
          · have := linked_other d l hb hc hcb e hy; omega
        simp only [linked]
        exact ⟨by rw [set_ne _ (by omega), set_ne _ y2.1, set_ne _ (by omega), set_ne _ (by omega)], by rw [set_ne _ (by omega), set_ne _ y2.2, set_ne _ (by omega), set_ne _ (by omega)]⟩
  · by_cases hcb : c = bin n
    · subst hcb; simp only [ite_true]
      exact List.nodup_cons.mpr ⟨fun h => by have := far _ hb _ h; omega, l.once _ hb⟩
    · simp only [hcb, ite_false]; exact l.once c hc
  · by_cases hcb : c = bin n
    · subst hcb
      simp only [ite_true, List.mem_cons, l.same _ hb]
      constructor
      · rintro (rfl | ⟨k, k1, k2⟩)
        · exact ⟨n, hx, rfl⟩
        · exact ⟨k, (hF _).mpr (.inl k1), k2⟩
      · rintro ⟨k, k1, k2⟩
        rcases (hF _).mp k1 with h | h
        · exact .inr ⟨k, h, k2⟩
        · cases h; exact .inl rfl
    · simp only [hcb, ite_false, l.same c hc]
      constructor
      · rintro ⟨k, k1, k2⟩; exact ⟨k, (hF _).mpr (.inl k1), k2⟩
      · rintro ⟨k, k1, k2⟩
        rcases (hF _).mp k1 with h | h
        · exact ⟨k, h, k2⟩
        · cases h; exact absurd k2.symm hcb
  · simp only [linked]
    rw [set_ne, set_ne, set_ne _ y2, set_ne _ y1]
    · rintro rfl
      rcases hfirst with e | e
      · exact hy (.inl (by rw [e]))
      · obtain ⟨k, k1, _⟩ := (l.same _ hb _).mp e; exact hy (.inr (.inr ⟨_, k1, .inl rfl⟩))
    · rintro rfl; exact hy (.inr (.inl ⟨_, hb, rfl⟩))

def freeOf (s : Spot) (xs : List Tile) (a : Nat) (ys : List Tile) : Nat × Nat → Prop := fun p => p ∈ frees s.lo xs ∨ p ∈ frees a ys

theorem free_spread {s : Spot} {m₁ m₂ : Mem} {xs ys : List Tile} {a₁ a₂ z : Nat} {b c e : Bool} (low : Laid m₁ s.lo true xs a₁ b) (high : Laid m₂ a₂ c ys z e)
    (h : a₁ ≤ a₂) : Spread s (freeOf s xs a₂ ys) := by
  have e1 := laid_end _ low
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p q hp hq => ?_⟩
  · rcases hp with hp | hp <;> have := frees_in _ _ _ hp <;> omega
  · rcases hp with hp | hp
    · exact free_wide _ low hp
    · exact free_wide _ high hp
  · rcases hp with hp | hp <;> rcases hq with hq | hq
    · exact mem_apart hp hq
    · have := frees_in _ _ _ hp; have := frees_in _ _ _ hq; omega
    · have := frees_in _ _ _ hp; have := frees_in _ _ _ hq; omega
    · exact mem_apart hp hq

theorem _root_.Core.Heap.Kept.trans {m m' m'' : Mem} {ps : List (Nat × Nat)} (h : Kept m m' ps) (h' : Kept m' m'' ps) : Kept m m'' ps :=
  fun p hp x h1 h2 => (h' p hp x h1 h2).trans (h p hp x h1 h2)

theorem not_place {s : Spot} (hs : s.Fits) {F : Nat × Nat → Prop} {y : Nat} (h1 : s.lo ≤ y) (h2 : ∀ p, F p → y ≠ p.1 + 8 ∧ y ≠ p.1 + 16) : ¬ Place s F y := by
  have b2 := hs.bins_low
  have b3 := hs.none_low
  rintro (h | ⟨b, hb, h⟩ | ⟨p, hp, h⟩)
  · omega
  · omega
  · have := h2 p hp; omega

theorem frame {s : Spot} (hs : s.Fits) {m m' : Mem} {xs ys : List Tile} {a₁ a₂ z : Nat} {b c e : Bool} (low : Laid m s.lo true xs a₁ b)
    (high : Laid m a₂ c ys z e) (h : a₁ ≤ a₂) (hf : ∀ y, ¬ Place s (freeOf s xs a₂ ys) y → ¬ (a₁ ≤ y ∧ y < a₂) → m' y = m y) :
    Laid m' s.lo true xs a₁ b ∧ Laid m' a₂ c ys z e ∧ m' s.roof = m s.roof ∧ m' s.none = m s.none ∧ Kept m m' (helds s.lo xs ++ helds a₂ ys) := by
  have e1 := laid_end _ low
  have b2 := hs.bins_low
  have b3 := hs.none_low
  have b4 := hs.roof_low
  have b5 := hs.bins_none
  have b6 := hs.bins_roof
  have b7 := hs.none_roof
  have lo_of : ∀ p, freeOf s xs a₂ ys p → s.lo ≤ p.1 := by
    rintro p (hp | hp) <;> have := frees_in _ _ _ hp <;> omega
  refine ⟨laid_far xs low fun y h1 h2 h3 => ?_, laid_far ys high fun y h1 h2 h3 => ?_, ?_, ?_, fun q hq y h1 h2 => ?_⟩
  · refine hf y (not_place hs h1 fun p hp => ?_) (by omega)
    rcases hp with hp | hp
    · exact h3 p hp
    · have := frees_in _ _ _ hp; omega
  · refine hf y (not_place hs (by omega) fun p hp => ?_) (by omega)
    rcases hp with hp | hp
    · have := frees_in _ _ _ hp; have := free_wide _ low hp; omega
    · exact h3 p hp
  · refine hf _ ?_ (by omega)
    rintro (h | ⟨b, hb, h⟩ | ⟨p, hp, h⟩)
    · omega
    · omega
    · have := lo_of p hp; omega
  · refine hf _ ?_ (by omega)
    rintro (h | ⟨b, hb, h⟩ | ⟨p, hp, h⟩)
    · omega
    · omega
    · have := lo_of p hp; omega
  · rcases List.mem_append.mp hq with hq | hq
    · have q1 := helds_in _ _ _ hq
      refine hf y (not_place hs (by omega) fun p hp => ?_) (by omega)
      rcases hp with hp | hp
      · have := free_held_apart _ hp hq; have := free_wide _ low hp; omega
      · have := frees_in _ _ _ hp; omega
    · have q1 := helds_in _ _ _ hq
      refine hf y (not_place hs (by omega) fun p hp => ?_) (by omega)
      rcases hp with hp | hp
      · have := frees_in _ _ _ hp; have := free_wide _ low hp; omega
      · have := free_held_apart _ hp hq; have := free_wide _ high hp; omega

structure Work where
  mem : Mem
  cur : Nat
  at_ : Nat
  size : Nat
  below : Bool

def dead : Cell := .head 0 true false

def swallow (w : Work) (n : Nat) : Option Work := do
  let h ← headAt w.mem n
  if h.2.1 = true then some w else do
    let u ← if w.size ≠ 0 ∧ n = w.at_ + w.size then some { w with size := w.size + h.1 }
      else if w.size ≠ 0 ∧ n + h.1 ≠ w.at_ then none
      else some { w with at_ := n, size := w.size + h.1, below := h.2.2 }
    let m ← unlink (w.mem.set n dead) n
    some { u with mem := m }

def above (s : Spot) (w : Work) : Nat := if w.cur ≤ w.at_ + w.size then s.roof else w.at_ + w.size

def below (s : Spot) (w : Work) : Option Nat := if w.below = true then some s.none else do
  let k ← tailAt w.mem (w.at_ - 8)
  some (w.at_ - k)

def swallowLow (s : Spot) (w : Work) : Option Work := do swallow w (← below s w)

def swallowUp (s : Spot) (w : Work) : Option Work := do
  let h ← headAt w.mem (above s w)
  if h.2.1 = true then some w else swallow w (above s w)

def markAbove (s : Spot) (w : Work) (b : Bool) : Option Work := do
  let h ← headAt w.mem (above s w)
  some { w with mem := w.mem.set (above s w) (.head h.1 h.2.1 b) }

def layFree (s : Spot) (w : Work) (off size : Nat) (below : Bool) : Option Mem :=
  if off + 32 ≤ w.size ∧ 32 ≤ off + size ∧ off + size ≤ w.size then
    link s ((w.mem.set (w.at_ + off + size - 8) (.tail size)).set (w.at_ + off) (.head size false below)) (w.at_ + off) (bin size)
  else none

def fillFree (s : Spot) (w : Work) : Option Mem := do
  let w ← markAbove s w false
  layFree s w 0 w.size w.below

def fillGap (s : Spot) (w : Work) (gap : Nat) : Option Work :=
  if gap > 0 then do
    let m ← layFree s w 0 gap w.below
    some { w with mem := m, at_ := w.at_ + gap, size := w.size - gap, below := false }
  else some w

def fillRest (s : Spot) (w : Work) (need : Nat) : Option Work :=
  if w.size < need then none
  else if 32 ≤ w.size - need then do
    let w ← markAbove s w false
    let m ← layFree s w need (w.size - need) true
    some { w with mem := m, size := need }
  else markAbove s w true

def fillHeld (s : Spot) (w : Work) (gap need : Nat) : Option (Mem × Nat × Nat) := do
  let w ← fillGap s w gap
  let w ← fillRest s w need
  if w.size < 32 then none else some (w.mem.set w.at_ (.head w.size true w.below), w.at_, w.size)

structure Open (s : Spot) (w : Work) (c : Bool) (xs ys : List Tile) : Prop where
  low : Laid w.mem s.lo true xs w.at_ w.below
  high : ∃ e, Laid w.mem (w.at_ + w.size) c ys w.cur e ∧ w.mem s.roof = .head 0 true e
  last : w.mem s.none = .head 0 true true
  links : ∃ L, Linked s w.mem (freeOf s xs (w.at_ + w.size) ys) L

structure Whole (s : Spot) (m : Mem) (cur : Nat) (ts : List Tile) : Prop where
  laid : ∃ e, Laid m s.lo true ts cur e ∧ m s.roof = .head 0 true e
  last : m s.none = .head 0 true true
  links : ∃ L, Linked s m (fun p => p ∈ frees s.lo ts) L

theorem linked_same {s : Spot} {m : Mem} {F F' : Nat × Nat → Prop} {L : Nat → List Nat} (l : Linked s m F L) (h : ∀ p, F p ↔ F' p) : Linked s m F' L := by
  have : F = F' := funext fun p => propext (h p)
  exact this ▸ l

theorem unlink_mem {s : Spot} {m : Mem} {F F' : Nat × Nat → Prop} {L : Nat → List Nat} (hs : s.Fits) (d : Spread s F) (l : Linked s m F L) {x n : Nat}
    (hx : F (x, n)) (hF : ∀ p, F' p ↔ F p ∧ p.1 ≠ x) :
    ∃ m', unlink (m.set x dead) x = some m' ∧ (∃ L', Linked s m' F' L') ∧ ∀ y, ¬ Place s F' y → ¬ (x ≤ y ∧ y < x + n) → m' y = m y := by
  have x1 := d.low _ hx
  have x2 := d.wide _ hx
  have b2 := hs.bins_low
  have b3 := hs.none_low
  simp only at x1 x2
  have l' : Linked s (m.set x dead) F L := by
    refine linked_frame l (fun y h1 hy => set_ne _ ?_) hs d
    rintro rfl
    rcases hy with h | ⟨b, hb, h⟩ | ⟨p, hp, h⟩
    · exact h1 h
    · omega
    · have := d.wide _ hp
      rcases d.apart _ _ hx hp with e | e
      · cases e; simp only at h; omega
      · simp only at e; omega
  obtain ⟨m', L', u1, u2, u3⟩ := unlink_ok hs d l' hx hF
  refine ⟨m', u1, ⟨L', u2⟩, fun y hy h => ?_⟩
  rw [u3 y ?_, set_ne _ (by omega)]
  rintro (e | e | ⟨p, hp, e⟩)
  · exact hy (.inl e)
  · exact hy (.inr (.inl e))
  · by_cases hpx : p.1 = x
    · have := d.wide _ hp
      rcases d.apart _ _ hx hp with e' | e'
      · subst e'; simp only at e; omega
      · simp only at e'; omega
    · exact hy (.inr (.inr ⟨p, (hF p).mpr ⟨hp, hpx⟩, e⟩))

theorem link_mem {s : Spot} {m : Mem} {F F' : Nat × Nat → Prop} {L : Nat → List Nat} (hs : s.Fits) (d' : Spread s F') (l : Linked s m F L) {x n : Nat} (b : Bool)
    (hF : ∀ p, F' p ↔ F p ∨ p = (x, n)) (new : ∀ p, F p → p.1 ≠ x) :
    ∃ m', link s ((m.set (x + n - 8) (.tail n)).set x (.head n false b)) x (bin n) = some m' ∧ (∃ L', Linked s m' F' L') ∧
      m' x = .head n false b ∧ m' (x + n - 8) = .tail n ∧ ∀ y, ¬ Place s F y → ¬ (x ≤ y ∧ y < x + n) → m' y = m y := by
  have hx : F' (x, n) := (hF _).mpr (.inr rfl)
  have x1 := d'.low _ hx
  have x2 := d'.wide _ hx
  have b2 := hs.bins_low
  have b3 := hs.none_low
  simp only at x1 x2
  have d : Spread s F := ⟨fun p h => d'.low p ((hF p).mpr (.inl h)), fun p h => d'.wide p ((hF p).mpr (.inl h)),
    fun p q h g => d'.apart p q ((hF p).mpr (.inl h)) ((hF q).mpr (.inl g))⟩
  have out : ∀ y, x ≤ y → y < x + n → ¬ Place s F y := by
    rintro y h1 h2 (h | ⟨b, hb, h⟩ | ⟨p, hp, h⟩)
    · omega
    · omega
    · have := d.wide _ hp
      have g := new _ hp
      rcases d'.apart _ _ hx ((hF _).mpr (.inl hp)) with e | e
      · exact g (by rw [← e])
      · simp only at e; omega
  have l' : Linked s ((m.set (x + n - 8) (.tail n)).set x (.head n false b)) F L := by
    refine linked_frame l (fun y _ hy => ?_) hs d
    rw [set_ne, set_ne]
    · rintro rfl; exact out _ (by omega) (by omega) hy
    · rintro rfl; exact out _ (by omega) (by omega) hy
  obtain ⟨m', L', u1, u2, u3⟩ := link_ok hs d' l' hF new
  refine ⟨m', u1, ⟨L', u2⟩, ?_, ?_, fun y hy h => ?_⟩
  · rw [u3 x (out _ (by omega) (by omega)) (by omega) (by omega), set_eq]
  · rw [u3 _ (out _ (by omega) (by omega)) (by omega) (by omega), set_ne _ (by omega), set_eq]
  · rw [u3 y hy (by omega) (by omega), set_ne _ (by omega), set_ne _ (by omega)]

theorem swallow_low_ok {s : Spot} (hs : s.Fits) {w : Work} {c : Bool} {xs ys : List Tile} (o : Open s w c xs ys) :
    ∃ w' xs', swallowLow s w = some w' ∧ Open s w' c xs' ys ∧ w'.below = true ∧ w'.at_ ≤ w.at_ ∧ w'.at_ + w'.size = w.at_ + w.size ∧ w'.cur = w.cur ∧
      helds s.lo xs' = helds s.lo xs ∧ Kept w.mem w'.mem (helds s.lo xs ++ helds (w.at_ + w.size) ys) := by
  obtain ⟨m, cur, at_, size, bel⟩ := w
  obtain ⟨low, ⟨e, high, roof⟩, last, L, l⟩ := o
  simp only at low high roof last l ⊢
  cases bel with
  | true =>
    refine ⟨⟨m, cur, at_, size, true⟩, xs, ?_, ⟨low, ⟨e, high, roof⟩, last, L, l⟩, rfl, Nat.le_refl _, rfl, rfl, rfl, fun _ _ _ _ _ => rfl⟩
    simp [swallowLow, below, swallow, headAt, last]
  | false =>
    obtain ⟨xs', k, rfl, k1, k2, h1, h2, h3⟩ := laid_snoc low
    have e1 := laid_end _ h1
    have hd := free_spread low high (Nat.le_add_right _ _)
    have hk : frees s.lo (xs' ++ [(k, false)]) = frees s.lo xs' ++ [(at_ - k, k)] := by rw [frees_append, e1]; simp [frees]
    have hF : ∀ p, freeOf s xs' (at_ + size) ys p ↔ freeOf s (xs' ++ [(k, false)]) (at_ + size) ys p ∧ p.1 ≠ at_ - k := by
      intro p
      simp only [freeOf, hk, List.mem_append, List.mem_singleton]
      constructor
      · rintro (h | h)
        · have := frees_in _ _ _ h; have := free_wide _ h1 h; exact ⟨.inl (.inl h), by omega⟩
        · have := frees_in _ _ _ h; exact ⟨.inr h, by omega⟩
      · rintro ⟨(h | rfl) | h, g⟩
        · exact .inl h
        · exact absurd rfl g
        · exact .inr h
    obtain ⟨m', u1, u2, u3⟩ := unlink_mem hs hd l (x := at_ - k) (n := k) (.inl (by rw [hk]; simp)) hF
    obtain ⟨f1, f2, f3, f4, f5⟩ := frame hs h1 high (by omega) (m' := m') fun y y1 y2 => u3 y y1 (by omega)
    have hc : at_ - k + (size + k) = at_ + size := by omega
    have hh : helds s.lo (xs' ++ [(k, false)]) = helds s.lo xs' := by rw [helds_append]; simp [helds]
    refine ⟨⟨m', cur, at_ - k, size + k, true⟩, xs', ?_, ⟨f1, ⟨e, by simpa only [hc] using f2, f3.trans roof⟩, f4.trans last, by simpa only [hc] using u2⟩,
      rfl, Nat.sub_le _ _, hc, rfl, hh.symm, by rw [hh]; exact f5⟩
    have n1 : ¬ (size ≠ 0 ∧ at_ - k = at_ + size) := by omega
    have n2 : ¬ (size ≠ 0 ∧ at_ - k + k ≠ at_) := by omega
    simp [swallowLow, below, tailAt, h3, swallow, headAt, h2, n1, n2, u1]

def spare (s : Spot) (w : Work) : Option Nat := do
  let h ← headAt w.mem (above s w)
  some (if h.2.1 = true then 0 else h.1)

theorem quiet_after {ys : List Tile} {m : Mem} {a z : Nat} {e : Bool} (h : Laid m a false ys z e) : quiet ys := by
  cases ys with
  | nil => trivial
  | cons t ts =>
    cases ht : t.2 with
    | true => exact ht
    | false => cases (h.2.2.1 ht).1

theorem swallow_up_ok {s : Spot} (hs : s.Fits) {w : Work} {c : Bool} {xs ys : List Tile} (o : Open s w c xs ys) (h0 : 0 < w.size) :
    ∃ m' j c' ys', spare s w = some j ∧ swallowUp s w = some ⟨m', w.cur, w.at_, w.size + j, w.below⟩ ∧ Open s ⟨m', w.cur, w.at_, w.size + j, w.below⟩ c' xs ys' ∧
      quiet ys' ∧ helds (w.at_ + (w.size + j)) ys' = helds (w.at_ + w.size) ys ∧ Kept w.mem m' (helds s.lo xs ++ helds (w.at_ + w.size) ys) ∧
      ∀ y, w.at_ ≤ y → y < w.at_ + w.size → m' y = w.mem y := by
  obtain ⟨m, cur, at_, size, bel⟩ := w
  obtain ⟨low, ⟨e, high, roof⟩, last, L, l⟩ := o
  simp only at low high roof last l h0 ⊢
  have e2 := laid_end _ high
  cases ys with
  | nil =>
    simp only [span] at e2
    have ha : above s ⟨m, cur, at_, size, bel⟩ = s.roof := ite_eq_left (by simp only; omega)
    exact ⟨m, 0, c, [], by simp [spare, ha, headAt, roof], by simp [swallowUp, ha, headAt, roof], ⟨low, ⟨e, high, roof⟩, last, L, l⟩, trivial, rfl, fun _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩
  | cons t ys =>
    obtain ⟨j, held⟩ := t
    have j1 := high.1
    simp only [span] at e2 j1
    have ha : above s ⟨m, cur, at_, size, bel⟩ = at_ + size := ite_eq_right (by simp only; omega)
    have hm := high.2.1
    cases held with
    | true =>
      exact ⟨m, 0, c, _, by simp [spare, ha, headAt, hm], by simp [swallowUp, ha, headAt, hm], ⟨low, ⟨e, high, roof⟩, last, L, l⟩, rfl, rfl, fun _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩
    | false =>
      have high' := high.2.2.2
      have hd := free_spread low high (Nat.le_add_right _ _)
      have hk : frees (at_ + size) ((j, false) :: ys) = (at_ + size, j) :: frees (at_ + size + j) ys := by simp [frees]
      have hF : ∀ p, freeOf s xs (at_ + size + j) ys p ↔ freeOf s xs (at_ + size) ((j, false) :: ys) p ∧ p.1 ≠ at_ + size := by
        intro p
        simp only [freeOf, hk, List.mem_cons]
        have e1 := laid_end _ low
        constructor
        · rintro (h | h)
          · have := frees_in _ _ _ h; have := free_wide _ low h; exact ⟨.inl h, by omega⟩
          · have := frees_in _ _ _ h; exact ⟨.inr (.inr h), by omega⟩
        · rintro ⟨h | rfl | h, g⟩
          · exact .inl h
          · exact absurd rfl g
          · exact .inr h
      obtain ⟨m', u1, u2, u3⟩ := unlink_mem hs hd l (x := at_ + size) (n := j) (.inr (by rw [hk]; simp)) hF
      obtain ⟨f1, f2, f3, f4, f5⟩ := frame hs low high' (by omega) (m' := m') fun y y1 y2 => u3 y y1 (by omega)
      have hh : helds (at_ + size) ((j, false) :: ys) = helds (at_ + size + j) ys := by simp [helds]
      have hc : at_ + size + j = at_ + (size + j) := by omega
      refine ⟨m', j, false, ys, by simp [spare, ha, headAt, hm], ?_, ⟨f1, ⟨e, by rw [← hc]; exact f2, f3.trans roof⟩, f4.trans last, by rw [← hc]; exact u2⟩,
        quiet_after high', by rw [hh, hc], by rw [hh]; exact f5, fun y y1 y2 => ?_⟩
      · have n1 : size ≠ 0 := by omega
        simp [swallowUp, ha, headAt, hm, swallow, n1, u1]
      · have e1 := laid_end _ low
        refine u3 y (not_place hs (by omega) fun p hp => ?_) (by omega)
        rcases hp with hp | hp
        · have := frees_in _ _ _ hp; have := free_wide _ low hp; omega
        · have := frees_in _ _ _ hp; omega

theorem swallow_first_ok {s : Spot} (hs : s.Fits) {m : Mem} {cur n : Nat} {xs ys : List Tile} (o : Whole s m cur (xs ++ (n, false) :: ys)) (at_ : Nat) (b : Bool) :
    ∃ m', swallow ⟨m, cur, at_, 0, b⟩ (s.lo + span xs) = some ⟨m', cur, s.lo + span xs, n, true⟩ ∧ Open s ⟨m', cur, s.lo + span xs, n, true⟩ false xs ys ∧ 32 ≤ n ∧
      quiet ys ∧ Kept m m' (helds s.lo xs ++ helds (s.lo + span xs + n) ys) := by
  obtain ⟨⟨e, laid, roof⟩, last, L, l⟩ := o
  obtain ⟨b', low, n1, hm, hb, high⟩ := laid_middle s.lo laid
  cases hb rfl
  have hd : Spread s (fun p => p ∈ frees s.lo (xs ++ (n, false) :: ys)) := by
    have := free_spread (s := s) (m₂ := m) (ys := []) (a₂ := cur) (z := cur) (c := e) laid ⟨rfl, rfl⟩ (Nat.le_refl _)
    exact ⟨fun p h => this.low p (.inl h), fun p h => this.wide p (.inl h), fun p q h g => this.apart p q (.inl h) (.inl g)⟩
  have hk : frees s.lo (xs ++ (n, false) :: ys) = frees s.lo xs ++ (s.lo + span xs, n) :: frees (s.lo + span xs + n) ys := by rw [frees_append]; simp [frees]
  have hF : ∀ p, freeOf s xs (s.lo + span xs + n) ys p ↔ p ∈ frees s.lo (xs ++ (n, false) :: ys) ∧ p.1 ≠ s.lo + span xs := by
    intro p
    simp only [freeOf, hk, List.mem_append, List.mem_cons]
    constructor
    · rintro (h | h)
      · have := frees_in _ _ _ h; have := free_wide _ low h; exact ⟨.inl h, by omega⟩
      · have := frees_in _ _ _ h; exact ⟨.inr (.inr h), by omega⟩
    · rintro ⟨h | rfl | h, g⟩
      · exact .inl h
      · exact absurd rfl g
      · exact .inr h
  obtain ⟨m', u1, u2, u3⟩ := unlink_mem hs hd l (x := s.lo + span xs) (n := n) (by rw [hk]; simp) hF
  obtain ⟨f1, f2, f3, f4, f5⟩ := frame hs low high (by omega) (m' := m') fun y y1 y2 => u3 y y1 (by omega)
  refine ⟨m', ?_, ⟨f1, ⟨e, f2, f3.trans roof⟩, f4.trans last, u2⟩, n1, quiet_after high, f5⟩
  simp [swallow, headAt, hm, u1]

theorem mark_above_ok {s : Spot} (hs : s.Fits) {w : Work} {c : Bool} {xs ys : List Tile} (o : Open s w c xs ys) (b : Bool) (hq : b = false → quiet ys) :
    ∃ m', markAbove s w b = some { w with mem := m' } ∧ Open s { w with mem := m' } b xs ys ∧ Kept w.mem m' (helds s.lo xs ++ helds (w.at_ + w.size) ys) ∧
      ∀ y, s.lo ≤ y → y < w.at_ + w.size → m' y = w.mem y := by
  obtain ⟨m, cur, at_, size, bel⟩ := w
  obtain ⟨low, ⟨e, high, roof⟩, last, L, l⟩ := o
  simp only at low high roof last l ⊢
  have e1 := laid_end _ low
  have e2 := laid_end _ high
  have hd := free_spread low high (Nat.le_add_right _ _)
  have b2 := hs.bins_low
  have b3 := hs.none_low
  have b4 := hs.roof_low
  have b5 := hs.bins_none
  have b6 := hs.bins_roof
  have b7 := hs.none_roof
  cases ys with
  | nil =>
    simp only [span] at e2
    have ha : above s ⟨m, cur, at_, size, bel⟩ = s.roof := ite_eq_left (by simp only; omega)
    refine ⟨m.set s.roof (.head 0 true b), by simp [markAbove, ha, headAt, roof], ⟨?_, ⟨b, ⟨by omega, rfl⟩, set_eq _ _ _⟩, ?_, L, ?_⟩, ?_, ?_⟩
    · exact laid_frame _ low fun x h1 _ => set_ne _ (by omega)
    · exact (set_ne _ (by omega)).trans last
    · refine linked_frame l (fun y h1 hy => set_ne _ ?_) hs hd
      rintro rfl
      rcases hy with h | ⟨b, hb, h⟩ | ⟨p, hp, h⟩
      · omega
      · omega
      · have := hd.low p hp; omega
    · intro p hp x h1 h2
      simp only [helds, List.append_nil] at hp
      have := helds_in _ _ _ hp
      exact set_ne _ (by omega)
    · intro y h1 h2; exact set_ne _ (by omega)
  | cons t ys =>
    have j1 := high.1
    simp only [span] at e2
    have ha : above s ⟨m, cur, at_, size, bel⟩ = at_ + size := ite_eq_right (by simp only; omega)
    have hm := high.2.1
    refine ⟨m.set (at_ + size) (.head t.1 t.2 b), by simp [markAbove, ha, headAt, hm], ⟨?_, ⟨e, ?_, ?_⟩, ?_, L, ?_⟩, ?_, ?_⟩
    · exact laid_frame _ low fun x _ (h2 : x < at_) => set_ne _ (by omega)
    · refine laid_retop high (set_eq _ _ _) (fun h => ?_) fun x (h1 : at_ + size < x) _ => set_ne _ (by omega)
      cases b with
      | true => rfl
      | false => have := hq rfl; rw [show t.2 = true from this] at h; cases h
    · exact (set_ne _ (by omega)).trans roof
    · exact (set_ne _ (by omega)).trans last
    · refine linked_frame l (fun y h1 hy => set_ne _ ?_) hs hd
      rintro rfl
      rcases hy with h | ⟨b, hb, h⟩ | ⟨p, hp, h⟩
      · omega
      · omega
      · have g := hd.wide p hp
        rcases hp with hp | hp
        · have := frees_in _ _ _ hp; omega
        · have : at_ + size ≤ p.1 := (frees_in _ _ _ hp).1; omega
    · intro p hp x h1 h2
      refine set_ne _ ?_
      rcases List.mem_append.mp hp with hp | hp
      · have := helds_in _ _ _ hp; omega
      · have : at_ + size ≤ p.1 := (helds_in _ _ _ hp).1; omega
    · intro y h1 h2; exact set_ne _ (by omega)

theorem lay_front_ok {s : Spot} (hs : s.Fits) {w : Work} {c : Bool} {xs ys : List Tile} (o : Open s w c xs ys) {gap : Nat} (hb : w.below = true) (h1 : 32 ≤ gap)
    (h2 : gap ≤ w.size) : ∃ m', layFree s w 0 gap w.below = some m' ∧ Open s ⟨m', w.cur, w.at_ + gap, w.size - gap, false⟩ c (xs ++ [(gap, false)]) ys ∧
      Kept w.mem m' (helds s.lo xs ++ helds (w.at_ + w.size) ys) ∧ ∀ y, w.at_ + gap ≤ y → y < w.at_ + w.size → m' y = w.mem y := by
  obtain ⟨m, cur, at_, size, bel⟩ := w
  obtain ⟨low, ⟨e, high, roof⟩, last, L, l⟩ := o
  simp only at low high roof last l hb h2 ⊢
  subst hb
  have e1 := laid_end _ low
  have hk : frees s.lo (xs ++ [(gap, false)]) = frees s.lo xs ++ [(at_, gap)] := by rw [frees_append, e1]; simp [frees]
  have hd := free_spread low high (Nat.le_add_right _ _)
  have hF : ∀ p, freeOf s (xs ++ [(gap, false)]) (at_ + size) ys p ↔ freeOf s xs (at_ + size) ys p ∨ p = (at_, gap) := by
    intro p; simp only [freeOf, hk, List.mem_append, List.mem_singleton]
    constructor
    · rintro ((h | h) | h)
      · exact .inl (.inl h)
      · exact .inr h
      · exact .inl (.inr h)
    · rintro ((h | h) | h)
      · exact .inl (.inl h)
      · exact .inr h
      · exact .inl (.inr h)
  have out : ∀ p, freeOf s xs (at_ + size) ys p → p.1 + p.2 ≤ at_ ∨ at_ + gap ≤ p.1 := by
    rintro p (hp | hp) <;> have := frees_in _ _ _ hp <;> omega
  have hd' : Spread s (freeOf s (xs ++ [(gap, false)]) (at_ + size) ys) := by
    refine ⟨fun p hp => ?_, fun p hp => ?_, fun p q hp hq => ?_⟩
    · rcases (hF p).mp hp with h | rfl
      · exact hd.low p h
      · simp only; omega
    · rcases (hF p).mp hp with h | rfl
      · exact hd.wide p h
      · exact h1
    · rcases (hF p).mp hp with h | rfl <;> rcases (hF q).mp hq with g | rfl
      · exact hd.apart p q h g
      · exact .inr (out p h)
      · exact .inr (out q g).symm
      · exact .inl rfl
  obtain ⟨m', u1, u2, u3, u4, u5⟩ := link_mem hs hd' l true hF fun p hp => by have := out p hp; have := hd.wide p hp; omega
  obtain ⟨f1, f2, f3, f4, f5⟩ := frame hs low high (Nat.le_add_right _ _) (m' := m') fun y y1 y2 => u5 y y1 (by omega)
  have hc : at_ + gap + (size - gap) = at_ + size := by omega
  refine ⟨m', ?_, ⟨?_, ⟨e, by simpa only [hc] using f2, f3.trans roof⟩, f4.trans last, by simpa only [hc] using u2⟩, f5, fun y y1 y2 => ?_⟩
  · unfold layFree
    rw [ite_eq_left (by simp only; omega)]
    simp only [Nat.add_zero]; exact u1
  · rw [laid_append, e1]
    exact ⟨true, f1, h1, u3, fun _ => ⟨rfl, u4⟩, rfl, rfl⟩
  · refine u5 y (not_place hs (by omega) fun p hp => ?_) (by omega)
    have := hd.wide p hp
    rcases hp with hp | hp <;> have := frees_in _ _ _ hp <;> omega

theorem lay_back_ok {s : Spot} (hs : s.Fits) {w : Work} {xs ys : List Tile} (o : Open s w false xs ys) {need : Nat} (h1 : need + 32 ≤ w.size) :
    ∃ m', layFree s w need (w.size - need) true = some m' ∧ Open s { w with mem := m', size := need } true xs ((w.size - need, false) :: ys) ∧
      Kept w.mem m' (helds s.lo xs ++ helds (w.at_ + w.size) ys) ∧ ∀ y, w.at_ ≤ y → y < w.at_ + need → m' y = w.mem y := by
  obtain ⟨m, cur, at_, size, bel⟩ := w
  obtain ⟨low, ⟨e, high, roof⟩, last, L, l⟩ := o
  simp only at low high roof last l h1 ⊢
  have e1 := laid_end _ low
  have hc : at_ + need + (size - need) = at_ + size := by omega
  have hk : frees (at_ + need) ((size - need, false) :: ys) = (at_ + need, size - need) :: frees (at_ + size) ys := by simp [frees, hc]
  have hd := free_spread low high (Nat.le_add_right _ _)
  have hF : ∀ p, freeOf s xs (at_ + need) ((size - need, false) :: ys) p ↔ freeOf s xs (at_ + size) ys p ∨ p = (at_ + need, size - need) := by
    intro p; simp only [freeOf, hk, List.mem_cons]
    constructor
    · rintro (h | h | h)
      · exact .inl (.inl h)
      · exact .inr h
      · exact .inl (.inr h)
    · rintro ((h | h) | h)
      · exact .inl h
      · exact .inr (.inr h)
      · exact .inr (.inl h)
  have out : ∀ p, freeOf s xs (at_ + size) ys p → p.1 + p.2 ≤ at_ ∨ at_ + size ≤ p.1 := by
    rintro p (hp | hp) <;> have := frees_in _ _ _ hp <;> omega
  have hd' : Spread s (freeOf s xs (at_ + need) ((size - need, false) :: ys)) := by
    refine ⟨fun p hp => ?_, fun p hp => ?_, fun p q hp hq => ?_⟩
    · rcases (hF p).mp hp with h | rfl
      · exact hd.low p h
      · simp only; omega
    · rcases (hF p).mp hp with h | rfl
      · exact hd.wide p h
      · simp only; omega
    · rcases (hF p).mp hp with h | rfl <;> rcases (hF q).mp hq with g | rfl
      · exact hd.apart p q h g
      · have := out p h; simp only; omega
      · have := out q g; simp only; omega
      · exact .inl rfl
  obtain ⟨m', u1, u2, u3, u4, u5⟩ := link_mem hs hd' l true hF fun p hp => by have := out p hp; have := hd.wide p hp; omega
  obtain ⟨f1, f2, f3, f4, f5⟩ := frame hs low high (Nat.le_add_right _ _) (m' := m') fun y y1 y2 => u5 y y1 (by omega)
  refine ⟨m', ?_, ⟨f1, ⟨e, ⟨by omega, u3, fun _ => ⟨rfl, u4⟩, by rw [hc]; exact f2⟩, f3.trans roof⟩, f4.trans last, u2⟩, f5, fun y y1 y2 => ?_⟩
  · unfold layFree
    rw [ite_eq_left (by simp only; omega)]
    exact u1
  · refine u5 y (not_place hs (by omega) fun p hp => ?_) (by omega)
    have := out p hp; have := hd.wide p hp; omega

theorem shut {s : Spot} {w : Work} {xs ys : List Tile} (o : Open s w w.below xs ys) (h : w.size = 0) : Whole s w.mem w.cur (xs ++ ys) := by
  obtain ⟨low, ⟨e, high, roof⟩, last, L, l⟩ := o
  have e1 := laid_end _ low
  rw [h, Nat.add_zero] at high l
  refine ⟨⟨e, (laid_append xs).mpr ⟨w.below, by rw [e1]; exact low, by rw [e1]; exact high⟩, roof⟩, last, L, linked_same l fun p => ?_⟩
  rw [frees_append, e1, List.mem_append]; rfl

theorem held_ok {s : Spot} (hs : s.Fits) {w : Work} {xs ys : List Tile} (o : Open s w true xs ys) (h : 32 ≤ w.size) :
    Whole s (w.mem.set w.at_ (.head w.size true w.below)) w.cur (xs ++ (w.size, true) :: ys) ∧
      Kept w.mem (w.mem.set w.at_ (.head w.size true w.below)) (helds s.lo xs ++ helds (w.at_ + w.size) ys) := by
  obtain ⟨m, cur, at_, size, bel⟩ := w
  obtain ⟨low, ⟨e, high, roof⟩, last, L, l⟩ := o
  simp only at low high roof last l h ⊢
  have e1 := laid_end _ low
  have hd := free_spread low high (Nat.le_add_right _ _)
  obtain ⟨f1, f2, f3, f4, f5⟩ := frame hs low high (Nat.le_add_right _ _) (m' := m.set at_ (.head size true bel)) fun y y1 y2 => set_ne _ (by omega)
  refine ⟨⟨⟨e, ?_, f3.trans roof⟩, f4.trans last, L, linked_same (linked_frame l (fun y y1 hy => set_ne _ ?_) hs hd) fun p => ?_⟩, f5⟩
  · rw [laid_append, e1]
    exact ⟨bel, f1, h, set_eq _ _ _, fun h => (by cases h), f2⟩
  · rintro rfl
    refine not_place hs (by omega) (fun p hp => ?_) hy
    have := hd.wide p hp
    rcases hp with hp | hp <;> have := frees_in _ _ _ hp <;> omega
  · rw [frees_append, e1, List.mem_append]; simp [frees, freeOf]

theorem fill_free_ok {s : Spot} (hs : s.Fits) {w : Work} {c : Bool} {xs ys : List Tile} (o : Open s w c xs ys) (hb : w.below = true) (hq : quiet ys) (h : 32 ≤ w.size) :
    ∃ m', fillFree s w = some m' ∧ Whole s m' w.cur (xs ++ (w.size, false) :: ys) ∧ Kept w.mem m' (helds s.lo xs ++ helds (w.at_ + w.size) ys) := by
  obtain ⟨m₁, a1, a2, a3, _⟩ := mark_above_ok hs o false fun _ => hq
  obtain ⟨m₂, b1, b2, b3, _⟩ := lay_front_ok hs a2 (gap := w.size) hb h (Nat.le_refl _)
  refine ⟨m₂, by simp only [fillFree, a1, Option.bind_eq_bind, Option.bind_some]; exact b1, ?_, a3.trans b3⟩
  have := shut b2 (Nat.sub_self _)
  rwa [List.append_assoc] at this

theorem fill_held_ok {s : Spot} (hs : s.Fits) {w : Work} {c : Bool} {xs ys : List Tile} (o : Open s w c xs ys) {gap need : Nat} (hn : 32 ≤ need)
    (hg : gap = 0 ∨ (32 ≤ gap ∧ w.below = true)) (hf : gap + need ≤ w.size) (hq : quiet ys ∨ w.size < gap + need + 32) :
    ∃ m' k ts, fillHeld s w gap need = some (m', w.at_ + gap, k) ∧ need ≤ k ∧ (k = need ∨ gap + k = w.size) ∧ gap + k ≤ w.size ∧ Whole s m' w.cur ts ∧
      helds s.lo ts = helds s.lo xs ++ (w.at_ + gap, k) :: helds (w.at_ + w.size) ys ∧ Kept w.mem m' (helds s.lo xs ++ helds (w.at_ + w.size) ys) ∧
      ∀ y, w.at_ + gap < y → y < w.at_ + gap + k → m' y = w.mem y := by
  obtain ⟨w₁, xs₁, g1, g2, g3, g4, g5, g6, g7, g8⟩ : ∃ w₁ xs₁, fillGap s w gap = some w₁ ∧ Open s w₁ c xs₁ ys ∧
      w₁.at_ = w.at_ + gap ∧ w₁.size = w.size - gap ∧ w₁.cur = w.cur ∧ helds s.lo xs₁ = helds s.lo xs ∧
      Kept w.mem w₁.mem (helds s.lo xs ++ helds (w.at_ + w.size) ys) ∧ ∀ y, w.at_ + gap ≤ y → y < w.at_ + w.size → w₁.mem y = w.mem y := by
    rcases hg with rfl | ⟨h1, h2⟩
    · exact ⟨w, xs, by simp [fillGap], o, rfl, rfl, rfl, rfl, fun _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩
    · obtain ⟨m₁, a1, a2, a3, a4⟩ := lay_front_ok hs o h2 h1 (by omega)
      exact ⟨_, _, by unfold fillGap; rw [ite_eq_left (by omega), a1]; rfl, a2, rfl, rfl, rfl, by rw [helds_append]; simp [helds], a3, a4⟩
  have hc : w₁.at_ + w₁.size = w.at_ + w.size := by omega
  have e1 := laid_end _ g2.low
  obtain ⟨w₂, ys₂, k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ : ∃ w₂ ys₂, fillRest s w₁ need = some w₂ ∧ Open s w₂ true xs₁ ys₂ ∧
      w₂.at_ = w₁.at_ ∧ need ≤ w₂.size ∧ (w₂.size = need ∨ w₂.size = w₁.size) ∧ w₂.size ≤ w₁.size ∧ w₂.cur = w₁.cur ∧
      helds (w₂.at_ + w₂.size) ys₂ = helds (w₁.at_ + w₁.size) ys ∧ (Kept w₁.mem w₂.mem (helds s.lo xs₁ ++ helds (w₁.at_ + w₁.size) ys) ∧
      ∀ y, w₁.at_ ≤ y → y < w₁.at_ + w₂.size → w₂.mem y = w₁.mem y) := by
    unfold fillRest
    rw [ite_eq_right (by omega)]
    by_cases hr : 32 ≤ w₁.size - need
    · obtain ⟨m₁, a1, a2, a3, a4⟩ := mark_above_ok hs g2 false fun _ => hq.resolve_right (by omega)
      obtain ⟨m₂, b1, b2, b3, b4⟩ := lay_back_ok hs a2 (need := need) (by simp only; omega)
      refine ⟨⟨m₂, w₁.cur, w₁.at_, need, w₁.below⟩, (w₁.size - need, false) :: ys, ?_, b2, rfl, Nat.le_refl _, .inl rfl, by simp only; omega, rfl, ?_, a3.trans b3, fun y y1 y2 => ?_⟩
      · rw [ite_eq_left hr, a1]
        simp only [Option.bind_eq_bind, Option.bind_some]
        rw [show layFree s { w₁ with mem := m₁ } need (w₁.size - need) true = some m₂ from b1]
        rfl
      · simp only [helds, Bool.false_eq_true, ite_false]; congr 1; omega
      · exact (b4 y y1 y2).trans (a4 y (by omega) (by simp only at y2; omega))
    · obtain ⟨m₁, a1, a2, a3, a4⟩ := mark_above_ok hs g2 true fun h => by cases h
      exact ⟨_, ys, by rw [ite_eq_right hr]; exact a1, a2, rfl, by simp only; omega, .inr rfl, Nat.le_refl _, rfl, rfl, a3, fun y y1 y2 => a4 y (by omega) y2⟩
  obtain ⟨h1, h2⟩ := held_ok hs k2 (by omega)
  rw [k8, g6, hc] at h2
  rw [g6, hc] at k9
  refine ⟨_, w₂.size, xs₁ ++ (w₂.size, true) :: ys₂, ?_, k4, by omega, by omega, by rw [← g5, ← k7]; exact h1, ?_, (g7.trans k9.1).trans h2, fun y y1 y2 => ?_⟩
  · simp only [fillHeld, g1, k1, Option.bind_eq_bind, Option.bind_some]
    rw [ite_eq_right (by omega), k3, g3]
  · rw [k3, hc, g3] at k8
    rw [helds_append, e1, g6, g3]
    simp only [helds, ite_true, k8]
  · rw [set_ne _ (by omega), k9.2 y (by omega) (by omega), g8 y (by omega) (by omega)]

def give (s : Spot) (m : Mem) (cur at_ : Nat) : Option Mem := do
  let h ← headAt m at_
  let w ← swallowLow s ⟨m, cur, at_, h.1, h.2.2⟩
  let w ← swallowUp s w
  fillFree s w

theorem own_ok {s : Spot} {m : Mem} {cur n : Nat} {xs ys : List Tile} (o : Whole s m cur (xs ++ (n, true) :: ys)) :
    ∃ b, headAt m (s.lo + span xs) = some (n, true, b) ∧ 32 ≤ n ∧ Open s ⟨m, cur, s.lo + span xs, n, b⟩ true xs ys := by
  obtain ⟨⟨e, laid, roof⟩, last, L, l⟩ := o
  obtain ⟨b, low, n1, hm, _, high⟩ := laid_middle s.lo laid
  refine ⟨b, by simp [headAt, hm], n1, low, ⟨e, high, roof⟩, last, L, linked_same l fun p => ?_⟩
  rw [frees_append, List.mem_append]; simp [frees, freeOf]

theorem give_ok {s : Spot} (hs : s.Fits) {m : Mem} {cur n : Nat} {xs ys : List Tile} (o : Whole s m cur (xs ++ (n, true) :: ys)) :
    ∃ m' ts, give s m cur (s.lo + span xs) = some m' ∧ Whole s m' cur ts ∧ helds s.lo ts = helds s.lo xs ++ helds (s.lo + span xs + n) ys ∧
      Kept m m' (helds s.lo xs ++ helds (s.lo + span xs + n) ys) := by
  obtain ⟨b, h1, h2, o⟩ := own_ok o
  obtain ⟨w₁, xs', a1, a2, a3, a4, a5, a6, a7, a8⟩ := swallow_low_ok hs o
  simp only at a4 a5 a6 a8
  obtain ⟨m₂, j, c, ys', _, b2, b3, b4, b5, b6, _⟩ := swallow_up_ok hs a2 (by omega)
  rw [a7, a5] at b6
  obtain ⟨m₃, c1, c2, c3⟩ := fill_free_ok hs b3 a3 b4 (by simp only; omega)
  simp only at c1 c2 c3
  rw [b5, a7, a5] at c3
  refine ⟨m₃, _, ?_, by rw [← a6]; exact c2, ?_, (a8.trans b6).trans c3⟩
  · simp only [give, h1, Option.bind_eq_bind, Option.bind_some, a1, b2]; exact c1
  · rw [helds_append, a7, laid_end _ b3.low]
    simp only [helds, Bool.false_eq_true, ite_false]
    rw [b5, a5]

def takeFound (s : Spot) (m : Mem) (cur x gap need : Nat) : Option (Mem × Nat × Nat) := do
  let w ← swallow ⟨m, cur, cur, 0, true⟩ x
  fillHeld s w gap need

theorem take_found_ok {s : Spot} (hs : s.Fits) {m : Mem} {cur n gap need : Nat} {xs ys : List Tile} (o : Whole s m cur (xs ++ (n, false) :: ys))
    (hn : 32 ≤ need) (hg : gap = 0 ∨ 32 ≤ gap) (hf : gap + need ≤ n) :
    ∃ m' k ts, takeFound s m cur (s.lo + span xs) gap need = some (m', s.lo + span xs + gap, k) ∧ need ≤ k ∧ gap + k ≤ n ∧ Whole s m' cur ts ∧
      helds s.lo ts = helds s.lo xs ++ (s.lo + span xs + gap, k) :: helds (s.lo + span xs + n) ys ∧ Kept m m' (helds s.lo xs ++ helds (s.lo + span xs + n) ys) := by
  obtain ⟨m₁, a1, a2, _, a4, a5⟩ := swallow_first_ok hs o cur true
  obtain ⟨m₂, k, ts, b1, b2, _, b4, b5, b6, b7, _⟩ := fill_held_ok hs a2 (gap := gap) hn (hg.imp id fun h => ⟨h, rfl⟩) hf (.inl a4)
  exact ⟨m₂, k, ts, by simp only [takeFound, a1, Option.bind_eq_bind, Option.bind_some]; exact b1, b2, b4, b5, b6, a5.trans b7⟩

inductive Top where
  | got (m : Mem) (cur x k : Nat)
  | broken

def takeTop (s : Spot) (m : Mem) (cur gap need : Nat) : Option Top := do
  let r ← headAt m s.roof
  let x ← below s ⟨m, cur, cur, 0, r.2.2⟩
  let h ← headAt m x
  let at_ := if h.2.1 = true then cur else x
  if at_ + gap + need < cur then some .broken else do
    let w ← swallow ⟨m, at_ + gap + need, cur, at_ + gap + need - cur, r.2.2⟩ x
    let (m, x, k) ← fillHeld s w gap need
    some (.got m w.cur x k)

theorem rise_ok {s : Spot} {m : Mem} {cur to : Nat} {ts : List Tile} (o : Whole s m cur ts) (h : cur ≤ to) :
    ∃ e, headAt m s.roof = some (0, true, e) ∧ Open s ⟨m, to, cur, to - cur, e⟩ e ts [] := by
  obtain ⟨⟨e, laid, roof⟩, last, L, l⟩ := o
  refine ⟨e, by simp [headAt, roof], laid, ⟨e, ⟨?_, rfl⟩, roof⟩, last, L, linked_same l fun p => ?_⟩
  · show cur + (to - cur) = to; omega
  · simp [freeOf, frees]

theorem take_top_ok {s : Spot} (hs : s.Fits) {m : Mem} {cur gap need : Nat} {ts : List Tile} (o : Whole s m cur ts) (hn : 32 ≤ need) (hg : gap = 0 ∨ 32 ≤ gap) :
    (∃ x k, takeTop s m cur gap need = some .broken ∧ (x, k) ∈ frees s.lo ts ∧ x + k = cur ∧ gap + need < k) ∨
    ∃ m' cur' x ts', takeTop s m cur gap need = some (.got m' cur' x need) ∧ cur ≤ cur' ∧ x + need = cur' ∧ Whole s m' cur' ts' ∧
      helds s.lo ts' = helds s.lo ts ++ [(x, need)] ∧ Kept m m' (helds s.lo ts) := by
  obtain ⟨⟨e, laid, roof⟩, last, _⟩ := id o
  have hr : headAt m s.roof = some (0, true, e) := by simp [headAt, roof]
  have go : ∀ at_ x h, below s ⟨m, cur, cur, 0, e⟩ = some x → headAt m x = some h → (if h.2.1 = true then cur else x) = at_ → cur ≤ at_ + gap + need →
      (h.2.1 = true ∨ x + h.1 = cur) → ∃ m' cur' x ts', takeTop s m cur gap need = some (.got m' cur' x need) ∧ cur ≤ cur' ∧ x + need = cur' ∧ Whole s m' cur' ts' ∧
        helds s.lo ts' = helds s.lo ts ++ [(x, need)] ∧ Kept m m' (helds s.lo ts) := by
    intro at_ x h h1 h2 h3 h4 h5
    obtain ⟨e', r1, r2⟩ := rise_ok o h4
    rw [hr] at r1; cases r1
    obtain ⟨w₁, xs', a1, a2, a3, a4, a5, a6, a7, a8⟩ := swallow_low_ok hs r2
    simp only [helds, List.append_nil] at a4 a5 a6 a8
    have hx : swallow ⟨m, at_ + gap + need, cur, at_ + gap + need - cur, e⟩ x = some w₁ := by
      have h1' : below s ⟨m, at_ + gap + need, cur, at_ + gap + need - cur, e⟩ = some x := h1
      simpa only [swallowLow, h1', Option.bind_eq_bind, Option.bind_some] using a1
    have hw : w₁.at_ = at_ := by
      have hx' := hx
      simp only [swallow, h2, Option.bind_eq_bind, Option.bind_some] at hx'
      by_cases hh : h.2.1 = true
      · rw [ite_eq_left hh] at hx' h3; cases hx'; exact h3
      · rw [ite_eq_right hh] at hx' h3
        have h5 := h5.resolve_left hh
        rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hx'
        cases hu : unlink (m.set x dead) x with
        | none => rw [hu] at hx'; cases hx'
        | some m₁ => rw [hu] at hx'; cases hx'; exact h3
    obtain ⟨m₂, k, us, b1, b2, b3, b4, b5, b6, b7, _⟩ := fill_held_ok hs a2 (gap := gap) hn (hg.imp id fun h => ⟨h, a3⟩) (by omega) (.inl trivial)
    have hk : k = need := by omega
    subst hk
    refine ⟨m₂, at_ + gap + k, at_ + gap, us, ?_, h4, rfl, by rw [← a6]; exact b5, ?_, ?_⟩
    · simp only [takeTop, hr, Option.bind_eq_bind, Option.bind_some, h1, h2, h3]
      rw [ite_eq_right (by omega), hx]
      simp only [Option.bind_some, b1, hw, a6]
    · rw [b6, a7, hw]; simp [helds]
    · rw [a7] at b7
      simp only [helds, List.append_nil] at b7
      exact a8.trans b7
  cases e with
  | true => exact .inr (go cur s.none (0, true, true) rfl (by simp [headAt, last]) rfl (by omega) (.inl rfl))
  | false =>
    obtain ⟨xs', k, rfl, k1, k2, h1, h2, h3⟩ := laid_snoc laid
    have hb : below s ⟨m, cur, cur, 0, false⟩ = some (cur - k) := by simp [below, tailAt, h3]
    have hh : headAt m (cur - k) = some (k, false, true) := by simp [headAt, h2]
    by_cases hl : cur - k + gap + need < cur
    · refine .inl ⟨cur - k, k, ?_, ?_, by omega, by omega⟩
      · simp only [takeTop, hr, Option.bind_eq_bind, Option.bind_some, hb, hh, Bool.false_eq_true, ite_false]
        rw [ite_eq_left hl]
      · rw [frees_append, laid_end _ h1]; simp [frees]
    · exact .inr (go (cur - k) (cur - k) (k, false, true) hb hh rfl (by omega) (.inr (by simp only; omega)))

def walk (m : Mem) (z l : Nat) : Nat → Option Nat
  | 0 => wordAt m l
  | i + 1 => do
    let x ← walk m z l i
    if x = z then some z else wordAt m (x + 16)

theorem walk_is {m : Mem} {z : Nat} : ∀ {xs : List Nat} {l : Nat}, Chain m z l xs → z ∉ xs → ∀ i, walk m z l i = some (xs[i]?.getD z)
  | xs, l, h, hz, 0 => by
    have := chain_first h
    cases xs with
    | nil => simp only [first] at this; simp [walk, wordAt, this]
    | cons x xs => simp only [first] at this; simp [walk, wordAt, this]
  | xs, l, h, hz, i + 1 => by
    have ih := walk_is h hz i
    simp only [walk, ih, Option.bind_eq_bind, Option.bind_some]
    by_cases hi : i < xs.length
    · rw [List.getElem?_eq_getElem hi, Option.getD_some]
      have hx : xs[i] ∈ xs := List.getElem_mem hi
      rw [ite_eq_right (show ¬ xs[i] = z from fun e => hz (by rw [← e]; exact hx))]
      have hs : xs = xs.take i ++ xs[i] :: xs.drop (i + 1) := by rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
      rw [hs] at h
      have := (chain_at h).2
      simp only [wordAt, this]
      congr 1
      cases hd : xs.drop (i + 1) with
      | nil =>
        have : xs.length ≤ i + 1 := by have := congrArg List.length hd; simp only [List.length_drop, List.length_nil] at this; omega
        rw [List.getElem?_eq_none this]; rfl
      | cons y ys =>
        have := congrArg (·[0]?) hd
        simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] at this
        rw [this]; rfl
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]; simp

theorem a_link_names_a_free_block_or_the_end {s : Spot} (hs : s.Fits) {m : Mem} {cur : Nat} {ts : List Tile} (o : Whole s m cur ts) {b : Nat} (hb : b < 64) (i : Nat) :
    ∃ x, walk m s.none (s.bins + 8 * b) i = some x ∧ (x = s.none ∨ ∃ n, (x, n) ∈ frees s.lo ts ∧ bin n = b) := by
  obtain ⟨⟨e, laid, _⟩, _, L, l⟩ := o
  have hz : s.none ∉ L b := by
    intro h
    obtain ⟨n, h1, _⟩ := (l.same b hb _).mp h
    have := (frees_in _ _ _ h1).1
    have := hs.none_low
    simp only at *; omega
  refine ⟨_, walk_is (l.chain b hb) hz i, ?_⟩
  by_cases hi : i < (L b).length
  · rw [List.getElem?_eq_getElem hi, Option.getD_some]
    exact .inr ((l.same b hb _).mp (List.getElem_mem hi))
  · rw [List.getElem?_eq_none (by omega)]; exact .inl rfl

theorem every_walk_ends {s : Spot} (hs : s.Fits) {m : Mem} {cur : Nat} {ts : List Tile} (o : Whole s m cur ts) {b : Nat} (hb : b < 64) :
    ∃ i, walk m s.none (s.bins + 8 * b) i = some s.none := by
  obtain ⟨⟨e, laid, _⟩, _, L, l⟩ := o
  have hz : s.none ∉ L b := by
    intro h
    obtain ⟨n, h1, _⟩ := (l.same b hb _).mp h
    have := (frees_in _ _ _ h1).1
    have := hs.none_low
    simp only at *; omega
  exact ⟨(L b).length, by rw [walk_is (l.chain b hb) hz, List.getElem?_eq_none (Nat.le_refl _)]; rfl⟩

theorem the_back_word_names_the_link {s : Spot} {m : Mem} {cur : Nat} {ts : List Tile} (o : Whole s m cur ts) {x n : Nat} (hx : (x, n) ∈ frees s.lo ts) :
    ∃ l, m (x + 8) = .raw l ∧ m l = .raw x ∧ (l = s.bins + 8 * bin n ∨ ∃ y k, (y, k) ∈ frees s.lo ts ∧ bin k = bin n ∧ l = y + 16) := by
  obtain ⟨_, _, L, l⟩ := o
  have hb := bin_lt n
  have hin : x ∈ L (bin n) := (l.same _ hb x).mpr ⟨n, hx, rfl⟩
  obtain ⟨as, bs, hL⟩ := List.append_of_mem hin
  have ch := l.chain _ hb
  rw [hL] at ch
  have sub : ∀ a ∈ as, ∃ k, (a, k) ∈ frees s.lo ts ∧ bin k = bin n := fun a ha => (l.same _ hb a).mp (by rw [hL]; simp [ha])
  have key : ∀ (as : List Nat) (l : Nat), Chain m s.none l (as ++ x :: bs) → m (tip l as) = .raw x := by
    intro as
    induction as with
    | nil => intro l h; exact h.1
    | cons a as ih => intro l h; exact ih _ h.2.2
  refine ⟨_, (chain_at ch).1, key _ _ ch, ?_⟩
  rcases tip_mem as (s.bins + 8 * bin n) with h | ⟨a, ha, h⟩
  · exact .inl h
  · obtain ⟨k, k1, k2⟩ := sub a ha; exact .inr ⟨a, k, k1, k2, h⟩

theorem each_free_block_is_in_one_list {s : Spot} {m : Mem} {cur : Nat} {ts : List Tile} (o : Whole s m cur ts) :
    ∃ L : Nat → List Nat, (∀ b, b < 64 → Chain m s.none (s.bins + 8 * b) (L b) ∧ (L b).Nodup) ∧ (∀ b, b < 64 → ∀ x ∈ L b, ∃ n, (x, n) ∈ frees s.lo ts) ∧
      ∀ x n, (x, n) ∈ frees s.lo ts → ∃ b, b < 64 ∧ x ∈ L b ∧ ∀ c, c < 64 → x ∈ L c → c = b := by
  obtain ⟨⟨e, laid, _⟩, _, L, l⟩ := o
  refine ⟨L, fun b hb => ⟨l.chain b hb, l.once b hb⟩, fun b hb x hx => ((l.same b hb x).mp hx).imp fun _ h => h.1,
    fun x n hx => ⟨bin n, bin_lt n, (l.same _ (bin_lt n) x).mpr ⟨n, hx, rfl⟩, fun c hc h => ?_⟩⟩
  obtain ⟨k, k1, k2⟩ := (l.same c hc x).mp h
  have w1 := free_wide _ laid hx
  have w2 := free_wide _ laid k1
  rcases mem_apart hx k1 with e | e
  · cases e; exact k2.symm
  · simp only at *; omega

theorem swallowing_the_end_does_nothing {s : Spot} {w : Work} (h : w.mem s.none = .head 0 true true) : swallow w s.none = some w := by
  simp [swallow, headAt, h]

theorem log_bounds {n : Nat} (h : 64 ≤ n) : 6 ≤ n.log2 ∧ 2 ≤ n / 2 ^ (n.log2 - 1) ∧ n / 2 ^ (n.log2 - 1) < 4 := by
  have h1 := Nat.log2_self_le (n := n) (by omega)
  have h2 := Nat.lt_log2_self (n := n)
  have h3 : 6 ≤ n.log2 := by
    have : 6 < n.log2 + 1 := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).mp (Nat.lt_of_le_of_lt h h2)
    omega
  obtain ⟨p, hp⟩ : ∃ p, n.log2 = p + 1 := ⟨n.log2 - 1, by omega⟩
  rw [hp] at h1 h2 ⊢
  have h4 := Nat.two_pow_pos p
  refine ⟨by omega, (Nat.le_div_iff_mul_le (by simpa using h4)).mpr ?_, (Nat.div_lt_iff_lt_mul (by simpa using h4)).mpr ?_⟩
  · simp only [Nat.add_sub_cancel]; rw [Nat.pow_succ] at h1; omega
  · simp only [Nat.add_sub_cancel]; rw [Nat.pow_succ, Nat.pow_succ] at h2; omega

theorem bin_mono {n k : Nat} (h : n ≤ k) : bin n ≤ bin k := by
  unfold bin
  by_cases h1 : k < 64
  · rw [ite_eq_left h1, ite_eq_left (show n < 64 by omega)]
    split <;> split <;> omega
  · rw [ite_eq_right h1]
    obtain ⟨k1, k2, k3⟩ := log_bounds (show 64 ≤ k by omega)
    by_cases h2 : n < 64
    · rw [ite_eq_left h2]; split <;> omega
    · rw [ite_eq_right h2]
      obtain ⟨n1, n2, n3⟩ := log_bounds (show 64 ≤ n by omega)
      have h3 : n.log2 < k.log2 + 1 :=
        (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).mp (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.log2_self_le (by omega)) h) Nat.lt_log2_self)
      by_cases h4 : n.log2 = k.log2
      · have h5 := Nat.div_le_div_right (c := 2 ^ (k.log2 - 1)) h
        rw [h4] at n1 n2 n3 ⊢
        omega
      · omega

theorem after_a_full_search_the_top_is_free_to_rise {s : Spot} (hs : s.Fits) {m : Mem} {cur gap need : Nat} {ts : List Tile} (o : Whole s m cur ts) (hn : 32 ≤ need)
    (hg : gap = 0 ∨ 32 ≤ gap) (looked : ∀ x k, (x, k) ∈ frees s.lo ts → bin need ≤ bin k → k < gap + need) :
    ∃ m' cur' x ts', takeTop s m cur gap need = some (.got m' cur' x need) ∧ cur ≤ cur' ∧ x + need = cur' ∧ Whole s m' cur' ts' ∧
      helds s.lo ts' = helds s.lo ts ++ [(x, need)] ∧ Kept m m' (helds s.lo ts) := by
  rcases take_top_ok hs o hn hg with ⟨x, k, _, h1, _, h2⟩ | h
  · have := looked x k h1 (bin_mono (by omega)); omega
  · exact h

def started (s : Spot) (m : Mem) : Mem := fun x => if s.bins ≤ x ∧ x < s.bins + 512 then .raw s.none else if x = s.none + 16 then .raw s.none else m x

theorem start_ok {s : Spot} (hs : s.Fits) {m : Mem} (h1 : m s.none = .head 0 true true) (h2 : m s.roof = .head 0 true true) : Whole s (started s m) s.lo [] := by
  have b5 := hs.bins_none
  have b6 := hs.bins_roof
  have b7 := hs.none_roof
  have far : ∀ x, (x < s.bins ∨ s.bins + 512 ≤ x) → x ≠ s.none + 16 → started s m x = m x := fun x a b => by
    unfold started; rw [ite_eq_right (by omega), ite_eq_right b]
  refine ⟨⟨true, ⟨rfl, rfl⟩, (far _ (by omega) (by omega)).trans h2⟩, (far _ (by omega) (by omega)).trans h1, fun _ => [], fun b hb => ?_, fun _ _ => .nil, fun b _ x => ?_⟩
  · show started s m _ = _
    unfold started; rw [ite_eq_left (by omega)]
  · simp [frees]

def linkOneWay (s : Spot) (m : Mem) (x b : Nat) : Option Mem := do
  let m := m.set (x + 8) (.raw (s.bins + 8 * b))
  let next ← wordAt m (s.bins + 8 * b)
  some ((m.set (x + 16) (.raw next)).set (s.bins + 8 * b) (.raw x))

def small : Spot := ⟨1024, 0, 512, 544⟩

theorem small_fits : small.Fits := by constructor <;> decide

def void : Mem := fun _ => .raw 0

def bare : Mem := started small ((void.set 512 (.head 0 true true)).set 544 (.head 0 true true))

theorem bare_whole : Whole small bare 1024 [] := start_ok small_fits rfl rfl

theorem a_back_word_left_alone_loses_a_block : ∃ m₁ m₂ m₃ n₂ n₃, link small bare 1024 0 = some m₁ ∧
    linkOneWay small m₁ 2048 0 = some m₂ ∧ unlink m₂ 1024 = some m₃ ∧ walk m₂ 512 0 0 = some 2048 ∧ walk m₃ 512 0 0 = some 512 ∧
    link small m₁ 2048 0 = some n₂ ∧ unlink n₂ 1024 = some n₃ ∧ walk n₃ 512 0 0 = some 2048 :=
  ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem a_block_unlinked_twice_takes_another_with_it : ∃ m₁ m₂ m₃ m₄, link small bare 1024 0 = some m₁ ∧ unlink m₁ 1024 = some m₂ ∧
    link small m₂ 2048 0 = some m₃ ∧ walk m₃ 512 0 0 = some 2048 ∧ unlink m₃ 1024 = some m₄ ∧ walk m₄ 512 0 0 = some 512 :=
  ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Core.Links
