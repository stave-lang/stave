namespace Core.Heap

inductive Cell where
  | head (size : Nat) (held below : Bool)
  | tail (size : Nat)
  | raw (v : Nat)
deriving DecidableEq, Repr

abbrev Mem := Nat → Cell

def Mem.set (m : Mem) (x : Nat) (c : Cell) : Mem := fun y => if y = x then c else m y

abbrev Tile := Nat × Bool

def span : List Tile → Nat
  | [] => 0
  | t :: ts => t.1 + span ts

def Laid (m : Mem) : Nat → Bool → List Tile → Nat → Bool → Prop
  | a, b, [], z, e => a = z ∧ b = e
  | a, b, (n, h) :: ts, z, e => 32 ≤ n ∧ m a = .head n h b ∧ (h = false → b = true ∧ m (a + n - 8) = .tail n) ∧ Laid m (a + n) h ts z e

def helds : Nat → List Tile → List (Nat × Nat)
  | _, [] => []
  | a, (n, h) :: ts => if h then (a, n) :: helds (a + n) ts else helds (a + n) ts

theorem span_append : ∀ (xs ys : List Tile), span (xs ++ ys) = span xs + span ys
  | [], ys => by simp [span]
  | t :: xs, ys => by simp only [List.cons_append, span, span_append xs ys]; omega

theorem helds_append : ∀ (xs ys : List Tile) (a : Nat), helds a (xs ++ ys) = helds a xs ++ helds (a + span xs) ys
  | [], _, _ => by simp [helds, span]
  | (n, h) :: xs, ys, a => by
    simp only [List.cons_append, helds, span, helds_append xs ys, Nat.add_assoc]
    split <;> rfl

theorem helds_in : ∀ (ts : List Tile) (a : Nat), ∀ p ∈ helds a ts, a ≤ p.1 ∧ p.1 + p.2 ≤ a + span ts
  | [], _, p, hp => by simp [helds] at hp
  | (n, h) :: ts, a, p, hp => by
    simp only [helds] at hp
    simp only [span]
    split at hp
    · rcases List.mem_cons.mp hp with rfl | hp
      · simp only; omega
      · have := helds_in ts _ p hp; omega
    · have := helds_in ts _ p hp; omega

theorem helds_apart : ∀ (ts : List Tile) (a : Nat), (helds a ts).Pairwise fun p q => p.1 + p.2 ≤ q.1
  | [], _ => .nil
  | (n, h) :: ts, a => by
    simp only [helds]
    split
    · exact List.pairwise_cons.mpr ⟨fun q hq => (helds_in ts _ q hq).1, helds_apart ts _⟩
    · exact helds_apart ts _

theorem laid_end : ∀ (ts : List Tile) {m : Mem} {a : Nat} {b : Bool} {z : Nat} {e : Bool}, Laid m a b ts z e → a + span ts = z
  | [], _, _, _, _, _, h => by simp [span, h.1]
  | (n, _) :: ts, _, _, _, _, _, h => by have := laid_end ts h.2.2.2; simp only [span]; omega

theorem laid_frame : ∀ (ts : List Tile) {m m' : Mem} {a : Nat} {b : Bool} {z : Nat} {e : Bool}, Laid m a b ts z e →
    (∀ x, a ≤ x → x < z → m' x = m x) → Laid m' a b ts z e
  | [], _, _, _, _, _, _, h, _ => h
  | (n, h) :: ts, _, _, a, _, z, _, hl, hf => by
    have hz := laid_end _ hl
    simp only [span] at hz
    obtain ⟨h1, h2, h3, h4⟩ := hl
    exact ⟨h1, by rw [hf a (by omega) (by omega), h2], fun e => ⟨(h3 e).1, by rw [hf _ (by omega) (by omega), (h3 e).2]⟩,
      laid_frame ts h4 (fun x h5 h6 => hf x (by omega) h6)⟩

theorem laid_append : ∀ (xs : List Tile) {ys : List Tile} {m : Mem} {a : Nat} {b : Bool} {z : Nat} {e : Bool},
    Laid m a b (xs ++ ys) z e ↔ ∃ c, Laid m a b xs (a + span xs) c ∧ Laid m (a + span xs) c ys z e
  | [], _, _, a, b, _, _ => ⟨fun h => ⟨b, ⟨rfl, rfl⟩, h⟩, fun ⟨_, h1, h2⟩ => by rw [h1.2]; exact h2⟩
  | (n, h) :: xs, ys, m, a, b, z, e => by
    simp only [List.cons_append, Laid, span, ← Nat.add_assoc, laid_append xs]
    constructor
    · rintro ⟨h1, h2, h3, c, h4, h5⟩; exact ⟨c, ⟨h1, h2, h3, h4⟩, h5⟩
    · rintro ⟨c, ⟨h1, h2, h3, h4⟩, h5⟩; exact ⟨h1, h2, h3, c, h4, h5⟩

def lastOf (b : Bool) : List Tile → Bool
  | [] => b
  | t :: ts => lastOf t.2 ts

theorem laid_last : ∀ (ts : List Tile) {m : Mem} {a : Nat} {b : Bool} {z : Nat} {e : Bool}, Laid m a b ts z e → e = lastOf b ts
  | [], _, _, _, _, _, h => h.2.symm
  | _ :: ts, _, _, _, _, _, h => laid_last ts h.2.2.2

theorem laid_retop {t : Tile} {ts : List Tile} {m m' : Mem} {a : Nat} {b b' : Bool} {z : Nat} {e : Bool} (h : Laid m a b (t :: ts) z e)
    (h0 : m' a = .head t.1 t.2 b') (h1 : t.2 = false → b' = true) (hf : ∀ x, a < x → x < z → m' x = m x) : Laid m' a b' (t :: ts) z e := by
  have hz := laid_end _ h
  simp only [span] at hz
  obtain ⟨h2, _, h4, h5⟩ := h
  exact ⟨h2, h0, fun e => ⟨h1 e, by rw [hf _ (by omega) (by omega), (h4 e).2]⟩, laid_frame ts h5 (fun x h6 h7 => hf x (by omega) h7)⟩

def Kept (m m' : Mem) (ps : List (Nat × Nat)) : Prop := ∀ p ∈ ps, ∀ x, p.1 < x → x < p.1 + p.2 → m' x = m x

theorem patch {xs ys mid : List Tile} {m m' : Mem} {lo c d z : Nat} {b bc bd bd' e : Bool} (h1 : Laid m lo b xs c bc) (h2 : Laid m d bd ys z e)
    (h3 : Laid m' c bc mid d bd') (low : ∀ x, x < c → m' x = m x) (high : ∀ x, d < x → x < z → m' x = m x)
    (top : ∀ t ts, ys = t :: ts → m' d = .head t.1 t.2 bd' ∧ (t.2 = false → bd' = true)) :
    Laid m' lo b (xs ++ mid ++ ys) z (lastOf bd' ys) ∧ Kept m m' (helds lo xs ++ helds d ys) := by
  have e1 := laid_end _ h1
  have e2 := laid_end _ h2
  have e3 := laid_end _ h3
  have hy : Laid m' d bd' ys z (lastOf bd' ys) := by
    cases ys with
    | nil => exact ⟨h2.1, rfl⟩
    | cons t ts =>
      have := laid_retop h2 (top t ts rfl).1 (top t ts rfl).2 high
      rwa [laid_last _ this] at this
  refine ⟨?_, fun p hp x hx hx' => ?_⟩
  · rw [List.append_assoc, laid_append]
    refine ⟨bc, by rw [e1]; exact laid_frame xs h1 (fun x _ h => low x h), ?_⟩
    rw [e1, laid_append]
    exact ⟨bd', by rw [e3]; exact h3, by rw [e3]; exact hy⟩
  · rcases List.mem_append.mp hp with hp | hp
    · have := helds_in _ _ p hp; exact low x (by omega)
    · have := helds_in _ _ p hp; exact high x (by omega) (by omega)

def headAt (m : Mem) (x : Nat) : Option (Nat × Bool × Bool) := match m x with
  | .head n h b => some (n, h, b)
  | _ => none

def tailAt (m : Mem) (x : Nat) : Option Nat := match m x with
  | .tail n => some n
  | _ => none

def flagBelow (m : Mem) (cur x : Nat) (b : Bool) : Option Mem :=
  if x < cur then (headAt m x).map fun h => m.set x (.head h.1 h.2.1 b) else some m

def layIdle (m : Mem) (a n : Nat) (b : Bool) : Mem := (m.set a (.head n false b)).set (a + n - 8) (.tail n)

def under (m : Mem) (at_ n : Nat) (b : Bool) : Option (Nat × Nat × Bool) :=
  if b then some (at_, n, b) else do
    let k ← tailAt m (at_ - 8)
    let h ← headAt m (at_ - k)
    some (at_ - k, n + k, h.2.2)

def over (m : Mem) (cur x : Nat) (s : Nat) : Option Nat :=
  if x < cur then (headAt m x).map fun h => if h.2.1 then s else s + h.1 else some s

def give (m : Mem) (cur at_ : Nat) : Option (Mem × Nat) := do
  let h ← headAt m at_
  let u ← under m at_ h.1 h.2.2
  let s ← over m cur (at_ + h.1) u.2.1
  let m ← flagBelow m cur (u.1 + s) false
  some (layIdle m u.1 s u.2.2, h.1)

def carve (m : Mem) (cur at_ start need : Nat) : Option (Mem × Nat) := do
  let h ← headAt m at_
  let (m, b) := if start > at_ then (layIdle m at_ (start - at_) h.2.2, false) else (m, h.2.2)
  let rem := h.1 - (start - at_) - need
  if 32 ≤ rem then
    let m ← flagBelow (m.set start (.head need true b)) cur (start + need + rem) false
    some (layIdle m (start + need) rem true, need)
  else
    let m ← flagBelow (m.set start (.head (need + rem) true b)) cur (start + need + rem) true
    some (m, need + rem)

def raise (m : Mem) (low start need : Nat) : Mem × Nat :=
  let (m, b) := if start > low then (layIdle m low (start - low) true, false) else (m, true)
  (m.set start (.head need true b), start + need)

theorem laid_idle {m' : Mem} {a n : Nat} (hn : 32 ≤ n) (h1 : m' a = .head n false true) (h2 : m' (a + n - 8) = .tail n) :
    Laid m' a true [(n, false)] (a + n) false := ⟨hn, h1, fun _ => ⟨rfl, h2⟩, rfl, rfl⟩

theorem flag_ok {ys : List Tile} {m m₀ : Mem} {d z : Nat} {bd e : Bool} (h : Laid m d bd ys z e) (h₀ : ∀ t ts, ys = t :: ts → m₀ d = m d) (b : Bool) :
    ∃ m', flagBelow m₀ z d b = some m' ∧ (∀ x, x ≠ d → m' x = m₀ x) ∧ (∀ t ts, ys = t :: ts → m' d = .head t.1 t.2 b) ∧ (ys = [] → m' = m₀) := by
  have he := laid_end _ h
  unfold flagBelow
  cases ys with
  | nil =>
    simp only [span] at he
    rw [ite_eq_right (by omega)]
    exact ⟨m₀, rfl, fun _ _ => rfl, fun _ _ e => (by cases e), fun _ => rfl⟩
  | cons t ts =>
    simp only [span] at he
    have hm := h.2.1
    rw [ite_eq_left (by have := h.1; omega), headAt, h₀ t ts rfl, hm]
    exact ⟨_, rfl, fun x hx => by simp [Mem.set, hx], fun _ _ e => (by cases e; simp [Mem.set]), fun e => (by cases e)⟩

theorem laid_snoc {xs : List Tile} {m : Mem} {lo c : Nat} (h : Laid m lo true xs c false) :
    ∃ ys k, xs = ys ++ [(k, false)] ∧ 32 ≤ k ∧ k ≤ c ∧ Laid m lo true ys (c - k) true ∧ m (c - k) = .head k false true ∧ m (c - 8) = .tail k := by
  rcases List.eq_nil_or_concat xs with rfl | ⟨ys, t, rfl⟩
  · cases h.2
  · rw [List.concat_eq_append] at h ⊢
    have he := laid_end _ h
    rw [span_append] at he
    simp only [span] at he
    obtain ⟨b, h1, h2, h3, h4, h5⟩ := (laid_append ys).mp h
    obtain ⟨k, held⟩ := t
    have hh : held = false := h5.2
    subst hh
    obtain ⟨hb, h6⟩ := h4 rfl
    subst hb
    simp only at he h2
    have hc : lo + span ys = c - k := by omega
    rw [hc] at h1 h3 h6
    exact ⟨ys, k, rfl, h2, by omega, h1, h3, by rw [← h6]; congr 1; omega⟩

def quiet : List Tile → Prop
  | [] => True
  | t :: _ => t.2 = true

theorem under_ok {xs : List Tile} {m : Mem} {lo c : Nat} {b : Bool} (h : Laid m lo true xs c b) (n : Nat) :
    ∃ ys k, under m c n b = some (c - k, n + k, true) ∧ k ≤ c ∧ Laid m lo true ys (c - k) true ∧ helds lo xs = helds lo ys := by
  cases b with
  | true => exact ⟨xs, 0, by simp [under], by omega, h, rfl⟩
  | false =>
    obtain ⟨ys, k, rfl, h1, h2, h3, h4, h5⟩ := laid_snoc h
    refine ⟨ys, k, by simp [under, tailAt, headAt, h4, h5], h2, h3, ?_⟩
    rw [helds_append]; simp [helds]

theorem over_ok {ys : List Tile} {m : Mem} {d z : Nat} {e : Bool} (h : Laid m d true ys z e) (s : Nat) :
    ∃ zs j b, over m z d s = some (s + j) ∧ Laid m (d + j) b zs z e ∧ quiet zs ∧ helds d ys = helds (d + j) zs := by
  have he := laid_end _ h
  unfold over
  cases ys with
  | nil => simp only [span] at he; exact ⟨[], 0, true, by rw [ite_eq_right (by omega)]; rfl, h, trivial, rfl⟩
  | cons t ts =>
    obtain ⟨n, held⟩ := t
    simp only [span] at he
    have h1 := h.1
    rw [ite_eq_left (by omega), headAt, h.2.1]
    cases held with
    | true => exact ⟨_, 0, true, by simp, h, rfl, rfl⟩
    | false =>
      refine ⟨ts, n, false, by simp, h.2.2.2, ?_, by simp [helds]⟩
      cases ts with
      | nil => trivial
      | cons t ts =>
        have := h.2.2.2.2.2.1
        cases ht : t.2 with
        | true => exact ht
        | false => cases (this ht).1

theorem give_ok {xs ys : List Tile} {m : Mem} {lo at_ n z : Nat} {b e : Bool} (h1 : Laid m lo true xs at_ b) (h2 : 32 ≤ n)
    (h3 : m at_ = .head n true b) (h4 : Laid m (at_ + n) true ys z e) :
    ∃ m' ts e', give m z at_ = some (m', n) ∧ Laid m' lo true ts z e' ∧ helds lo ts = helds lo xs ++ helds (at_ + n) ys ∧
      Kept m m' (helds lo ts) := by
  obtain ⟨xs', k, u1, u2, u3, u4⟩ := under_ok h1 n
  obtain ⟨ys', j, bd, o1, o2, o3, o4⟩ := over_ok h4 (n + k)
  have hd : at_ - k + (n + k + j) = at_ + n + j := by omega
  obtain ⟨m₁, f1, f2, f3, _⟩ := flag_ok (m₀ := m) o2 (fun _ _ _ => rfl) false
  have hm : ∀ x, x ≠ at_ - k → x ≠ at_ + n + j - 8 → layIdle m₁ (at_ - k) (n + k + j) true x = m₁ x := by
    intro x h5 h6; simp only [layIdle, Mem.set, hd]; rw [ite_eq_right h6, ite_eq_right h5]
  have hi : Laid (layIdle m₁ (at_ - k) (n + k + j) true) (at_ - k) true [(n + k + j, false)] (at_ + n + j) false := by
    have := laid_idle (m' := layIdle m₁ (at_ - k) (n + k + j) true) (a := at_ - k) (n := n + k + j) (by omega)
      (by simp only [layIdle, Mem.set]; rw [ite_eq_right (by omega)]; exact ite_eq_left trivial) (by simp [layIdle, Mem.set])
    rwa [hd] at this
  obtain ⟨p1, p2⟩ := patch u3 o2 hi (fun x hx => by rw [hm x (by omega) (by omega), f2 x (by omega)])
    (fun x hx _ => by rw [hm x (by omega) (by omega), f2 x (by omega)])
    (fun t ts ht => by
      rw [hm _ (by omega) (by omega)]
      refine ⟨f3 t ts ht, fun hf => ?_⟩
      subst ht; rw [show t.2 = true from o3] at hf; cases hf)
  have hs : helds lo (xs' ++ [(n + k + j, false)] ++ ys') = helds lo xs' ++ helds (at_ + n + j) ys' := by
    have := laid_end _ u3
    rw [List.append_assoc, helds_append, this]
    simp only [List.singleton_append, helds, Bool.false_eq_true, ite_false, hd]
  refine ⟨_, _, _, ?_, p1, by rw [hs, u4, o4], by rw [hs]; exact p2⟩
  unfold give
  simp only [headAt, h3, Option.bind_eq_bind, Option.bind_some, u1, o1, hd, f1]

theorem raise_ok {xs : List Tile} {m : Mem} {lo low start need : Nat} (h : Laid m lo true xs low true) (hn : 32 ≤ need)
    (hg : start = low ∨ low + 32 ≤ start) :
    ∃ ts, Laid (raise m low start need).1 lo true ts (raise m low start need).2 true ∧ helds lo ts = helds lo xs ++ [(start, need)] ∧
      Kept m (raise m low start need).1 (helds lo xs) := by
  have he := laid_end _ h
  rcases hg with rfl | hg
  · refine ⟨xs ++ [(need, true)], ?_, by rw [helds_append, he]; simp [helds], fun p hp x hx hx' => ?_⟩
    · simp only [raise, Nat.lt_irrefl, ite_false]
      rw [laid_append, he]
      exact ⟨true, laid_frame xs h (fun x _ hx => by simp only [Mem.set]; rw [ite_eq_right (by omega)]), hn, by simp [Mem.set], (fun e => by cases e), rfl, rfl⟩
    · have := helds_in _ _ p hp
      simp only [raise, Nat.lt_irrefl, ite_false, Mem.set]
      rw [ite_eq_right (by omega)]
  · have hr : raise m low start need = ((layIdle m low (start - low) true).set start (.head need true false), start + need) := by
      simp only [raise]; rw [ite_eq_left (by omega)]
    rw [hr]
    have hd : low + (start - low) = start := by omega
    have hm : ∀ x, x < low → (layIdle m low (start - low) true).set start (.head need true false) x = m x := by
      intro x hx; simp only [layIdle, Mem.set, hd]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    refine ⟨xs ++ [(start - low, false), (need, true)], ?_, by rw [helds_append, he]; simp [helds, hd], fun p hp x hx hx' => ?_⟩
    · rw [laid_append, he]
      refine ⟨true, laid_frame xs h (fun x _ hx => hm x hx), by omega, ?_, fun _ => ⟨rfl, ?_⟩, ?_⟩
      · simp only [layIdle, Mem.set]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact ite_eq_left trivial
      · simp only [layIdle, Mem.set]; rw [ite_eq_right (by omega)]; exact ite_eq_left trivial
      · rw [hd]; exact ⟨hn, by simp [Mem.set], (fun e => by cases e), rfl, rfl⟩
    · have := helds_in _ _ p hp; exact hm x (by omega)

theorem carve_ok {xs ys : List Tile} {m : Mem} {lo at_ n z start need : Nat} {e : Bool} (h1 : Laid m lo true xs at_ true) (h2 : 32 ≤ n)
    (h3 : m at_ = .head n false true) (h4 : Laid m (at_ + n) false ys z e) (hn : 32 ≤ need) (hg : start = at_ ∨ at_ + 32 ≤ start)
    (hf : start + need ≤ at_ + n) :
    ∃ m' ts k e', carve m z at_ start need = some (m', k) ∧ need ≤ k ∧ Laid m' lo true ts z e' ∧
      helds lo ts = helds lo xs ++ (start, k) :: helds (at_ + n) ys ∧ Kept m m' (helds lo xs ++ helds (at_ + n) ys) := by
  have hq : quiet ys := by
    cases ys with
    | nil => trivial
    | cons t ts =>
      cases ht : t.2 with
      | true => exact ht
      | false => cases (h4.2.2.1 ht).1
  have he := laid_end _ h1
  obtain ⟨m₁, bs, gap, g1, g2, g3, g4⟩ : ∃ (m₁ : Mem) (bs : Bool) (gap : List Tile),
      (if start > at_ then (layIdle m at_ (start - at_) true, false) else (m, true)) = (m₁, bs) ∧
      (∀ m', (∀ x, x < start → m' x = m₁ x) → Laid m' at_ true gap start bs) ∧ helds at_ gap = [] ∧
      (∀ x, x < at_ ∨ start ≤ x → m₁ x = m x) := by
    rcases hg with rfl | hg
    · exact ⟨m, true, [], by simp, fun _ _ => ⟨rfl, rfl⟩, rfl, fun _ _ => rfl⟩
    · refine ⟨_, _, [(start - at_, false)], ite_eq_left (by omega), fun m' hm => ?_, by simp [helds], fun x hx => ?_⟩
      · refine ⟨by omega, ?_, fun _ => ⟨rfl, ?_⟩, by omega, rfl⟩
        · rw [hm _ (by omega)]; simp only [layIdle, Mem.set]; rw [ite_eq_right (by omega)]; exact ite_eq_left trivial
        · rw [hm _ (by omega)]; simp [layIdle, Mem.set]
      · simp only [layIdle, Mem.set]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hrem : start + need + (n - (start - at_) - need) = at_ + n := by omega
  have hgap : ∀ mid, helds lo (xs ++ (gap ++ mid) ++ ys) = helds lo xs ++ helds start mid ++ helds (at_ + n) ys ∨ span mid ≠ at_ + n - start := by
    intro mid
    by_cases hs : span mid = at_ + n - start
    · left
      have := laid_end _ (g2 m₁ (fun _ _ => rfl))
      rw [helds_append, helds_append, span_append, span_append, he, helds_append, g3, this, List.nil_append,
        show lo + (span xs + (span gap + span mid)) = at_ + n by omega]
    · exact .inr hs
  unfold carve
  simp only [headAt, h3, Option.bind_eq_bind, Option.bind_some, g1]
  by_cases hr : 32 ≤ n - (start - at_) - need
  · rw [ite_eq_left hr, hrem]
    obtain ⟨m₂, f1, f2, f3, _⟩ := flag_ok (m₀ := m₁.set start (.head need true bs)) h4 (fun _ _ _ => by
      simp only [Mem.set]; rw [ite_eq_right (by omega), g4 _ (.inr (by omega))]) false
    rw [f1]
    have hm : ∀ x, x ≠ start + need → x ≠ at_ + n - 8 → layIdle m₂ (start + need) (n - (start - at_) - need) true x = m₂ x := by
      intro x h5 h6; simp only [layIdle, Mem.set, hrem]; rw [ite_eq_right h6, ite_eq_right h5]
    have hlow : ∀ x, x < start → layIdle m₂ (start + need) (n - (start - at_) - need) true x = m₁ x := by
      intro x hx; rw [hm x (by omega) (by omega), f2 x (by omega)]; simp only [Mem.set]; rw [ite_eq_right (by omega)]
    have hmid : Laid (layIdle m₂ (start + need) (n - (start - at_) - need) true) at_ true
        (gap ++ [(need, true), (n - (start - at_) - need, false)]) (at_ + n) false := by
      rw [laid_append, laid_end _ (g2 m₁ (fun _ _ => rfl))]
      refine ⟨bs, g2 _ hlow, hn, ?_, (fun e => by cases e), hr, ?_, fun _ => ⟨rfl, ?_⟩, hrem, rfl⟩
      · rw [hm _ (by omega) (by omega), f2 _ (by omega)]; simp [Mem.set]
      · simp only [layIdle, Mem.set]; rw [ite_eq_right (by omega)]; exact ite_eq_left trivial
      · simp only [layIdle, Mem.set]; exact ite_eq_left trivial
    obtain ⟨p1, p2⟩ := patch h1 h4 hmid (fun x hx => by rw [hlow x (by omega), g4 x (.inl hx)])
      (fun x hx _ => by
        rw [hm x (by omega) (by omega), f2 x (by omega)]; simp only [Mem.set]; rw [ite_eq_right (by omega), g4 x (.inr (by omega))])
      (fun t ts ht => by
        rw [hm _ (by omega) (by omega)]
        refine ⟨f3 t ts ht, fun hf => ?_⟩
        subst ht; rw [show t.2 = true from hq] at hf; cases hf)
    refine ⟨_, _, _, _, rfl, Nat.le_refl _, p1, ?_, p2⟩
    rcases hgap [(need, true), (n - (start - at_) - need, false)] with h | h
    · rw [h]; simp [helds]
    · simp only [span] at h; omega
  · rw [ite_eq_right hr, hrem]
    obtain ⟨m₂, f1, f2, f3, _⟩ := flag_ok (m₀ := m₁.set start (.head (need + (n - (start - at_) - need)) true bs)) h4 (fun _ _ _ => by
      simp only [Mem.set]; rw [ite_eq_right (by omega), g4 _ (.inr (by omega))]) true
    rw [f1]
    have hlow : ∀ x, x < start → m₂ x = m₁ x := by
      intro x hx; rw [f2 x (by omega)]; simp only [Mem.set]; rw [ite_eq_right (by omega)]
    have hmid : Laid m₂ at_ true (gap ++ [(need + (n - (start - at_) - need), true)]) (at_ + n) true := by
      rw [laid_append, laid_end _ (g2 m₁ (fun _ _ => rfl))]
      refine ⟨bs, g2 _ hlow, by omega, ?_, (fun e => by cases e), by omega, rfl⟩
      rw [f2 _ (by omega)]; simp [Mem.set]
    obtain ⟨p1, p2⟩ := patch h1 h4 hmid (fun x hx => by rw [hlow x (by omega), g4 x (.inl hx)])
      (fun x hx _ => by
        rw [f2 x (by omega)]; simp only [Mem.set]; rw [ite_eq_right (by omega), g4 x (.inr (by omega))])
      (fun t ts ht => ⟨f3 t ts ht, fun _ => rfl⟩)
    refine ⟨_, _, _, _, rfl, by omega, p1, ?_, p2⟩
    rcases hgap [(need + (n - (start - at_) - need), true)] with h | h
    · rw [h]; simp [helds]
    · simp only [span] at h; omega

end Core.Heap
