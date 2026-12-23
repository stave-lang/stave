import Threads.Races

open Model

namespace Threads

section Endless

inductive Code (S : Type) where
  | done
  | read (p : Ptr) (k : Nat → S)
  | write (p : Ptr) (v : Nat) (k : S)

def cnext {S : Type} : Code S → Option (Ptr × Kind)
  | .done => none
  | .read p _ => some (p, .read)
  | .write p _ _ => some (p, .write)

inductive CMove {S : Type} (code : S → Code S) : S → Mem → S → Mem → Prop
  | read {s p k v m m'} : code s = .read p k → m.read p = some (v, m') → CMove code s m (k v) m'
  | write {s p v k m m'} : code s = .write p v k → m.write p v = some m' → CMove code s m k m'

inductive CTurns {S : Type} (code : S → Code S) (m : Mem) (ss : List S) : Mem → List S → Prop
  | refl : CTurns code m ss m ss
  | step {m₁ ss₁ i s s' m₂} : CTurns code m ss m₁ ss₁ → ss₁[i]? = some s → CMove code s m₁ s' m₂ → CTurns code m ss m₂ (ss₁.set i s')

def cutOff {S : Type} (code : S → Code S) : Nat → S → Thread
  | 0, _ => .done
  | n + 1, s => match code s with
    | .done => .done
    | .read p k => .read p (fun v => cutOff code n (k v))
    | .write p v k => .write p v (cutOff code n k)

theorem cutOff_next {S : Type} {code : S → Code S} {n : Nat} {s : S} : next (cutOff code (n + 1) s) = cnext (code s) := by
  simp only [cutOff]
  cases code s <;> rfl

theorem cutOff_move {S : Type} {code : S → Code S} {n i : Nat} {s s' : S} {m m' : Mem} (h : CMove code s m s' m') :
    Move i (cutOff code (n + 1) s) m (cutOff code n s') m' := by
  cases h with
  | read hc hm => simp only [cutOff, hc]; exact .read hm
  | write hc hm => simp only [cutOff, hc]; exact .write hm

theorem endless_is_cut {S : Type} {code : S → Code S} {m m' : Mem} {ss ss' : List S} (hr : CTurns code m ss m' ss') : ∀ r : Nat,
    ∃ (n : Nat) (ts' : Pool), Turns m (ss.map (cutOff code n)) m' ts' ∧ ts'.length = ss'.length ∧
      ∀ (i : Nat) (s : S), ss'[i]? = some s → ∃ d, r < d ∧ ts'[i]? = some (cutOff code d s) := by
  induction hr with
  | refl =>
    exact fun r => ⟨r + 1, _, .refl, by simp, fun i s hs => ⟨r + 1, Nat.lt_succ_self _, by rw [List.getElem?_map, hs]; rfl⟩⟩
  | @step m₁ ss₁ i s s' m₂ _ hs hm ih =>
    intro r
    obtain ⟨n, ts', h1, h2, h3⟩ := ih (r + 1)
    obtain ⟨d, h4, h5⟩ := h3 i s hs
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    refine ⟨n, _, h1.step (.go h5 (cutOff_move hm)), by simp [h2], fun j u hj => ?_⟩
    rcases set_at hs hj with ⟨rfl, rfl⟩ | ⟨hne, hj⟩
    · exact ⟨e, by omega, set_at_self h5⟩
    · obtain ⟨d', h6, h7⟩ := h3 j u hj
      exact ⟨d', by omega, (set_at_other hne).trans h7⟩

theorem endless_never_races {S : Type} {code : S → Code S} {m m' : Mem} {ss ss' : List S} {ls : List Lease}
    (h : ∀ n, Split m (ss.map (cutOff code n)) ls) (hr : CTurns code m ss m' ss') :
    ¬ ∃ (i j : Nat) (s u : S) (p q : Ptr) (k l : Kind), i ≠ j ∧ ss'[i]? = some s ∧ ss'[j]? = some u ∧
      cnext (code s) = some (p, k) ∧ cnext (code u) = some (q, l) ∧ p.block = q.block ∧ p.off = q.off ∧ (k = .write ∨ l = .write) := by
  rintro ⟨i, j, s, u, p, q, k, l, hne, hi, hj, hp, hq, hrest⟩
  obtain ⟨n, ts', h1, _, h3⟩ := endless_is_cut hr 0
  obtain ⟨d, h4, h5⟩ := h3 i s hi
  obtain ⟨d', h6, h7⟩ := h3 j u hj
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  obtain ⟨e', rfl⟩ : ∃ e, d' = e + 1 := ⟨d' - 1, by omega⟩
  exact split_never_races (h n) h1 ⟨i, j, _, _, p, q, k, l, hne, h5, h7, cutOff_next.trans hp, cutOff_next.trans hq, hrest⟩

theorem endless_never_fails {S : Type} {code : S → Code S} {m m' : Mem} {ss ss' : List S} {ls : List Lease}
    (h : ∀ n, Split m (ss.map (cutOff code n)) ls) (hr : CTurns code m ss m' ss') {i : Nat} {s : S} (hs : ss'[i]? = some s)
    (hn : code s ≠ .done) : ∃ s' m'', CMove code s m' s' m'' := by
  obtain ⟨n, ts', h1, _, h3⟩ := endless_is_cut hr 0
  obtain ⟨d, h4, h5⟩ := h3 i s hs
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have hne : cutOff code (e + 1) s ≠ .done := by
    simp only [cutOff]
    cases hc : code s with
    | done => exact absurd hc hn
    | read _ _ => simp
    | write _ _ _ => simp
  obtain ⟨t', m'', hm⟩ := ((h n).turns h1).goes h5 hne
  cases hc : code s with
  | done => exact absurd hc hn
  | read p k =>
    simp only [cutOff, hc] at hm
    cases hm with
    | read hm => exact ⟨_, _, .read hc hm⟩
  | write p v k =>
    simp only [cutOff, hc] at hm
    cases hm with
    | write hm => exact ⟨_, _, .write hc hm⟩

def twoSlots : Mem := ⟨[⟨true, [⟨some 0, [([1, 0], .reserved), ([0], .active)]⟩, ⟨some 0, [([2, 0], .reserved), ([0], .active)]⟩]⟩], 3⟩

def spinner (s : Nat × Nat) : Code (Nat × Nat) := .write ⟨0, s.1, [s.1 + 1, 0]⟩ s.2 (s.1, s.2 + 1)

theorem spinner_stays {o : Nat} : ∀ {n c : Nat} {f : Vals}, Stays ⟨[⟨0, o, 1, [o + 1, 0]⟩], []⟩ (cutOff spinner n (o, c)) f
  | 0, _, _ => trivial
  | n + 1, _, _ => ⟨⟨_, List.mem_cons_self, rfl, rfl, Nat.le_refl _, Nat.lt_succ_self _⟩, spinner_stays (n := n)⟩

theorem spinners_never_race {m' : Mem} {ss' : List (Nat × Nat)} (hr : CTurns spinner twoSlots [(0, 0), (1, 0)] m' ss') :
    ¬ ∃ (i j : Nat) (s u : Nat × Nat) (p q : Ptr) (k l : Kind), i ≠ j ∧ ss'[i]? = some s ∧ ss'[j]? = some u ∧
      cnext (spinner s) = some (p, k) ∧ cnext (spinner u) = some (q, l) ∧ p.block = q.block ∧ p.off = q.off ∧ (k = .write ∨ l = .write) := by
  refine endless_never_races (ls := [⟨[⟨0, 0, 1, [1, 0]⟩], []⟩, ⟨[⟨0, 1, 1, [2, 0]⟩], []⟩])
    (fun n => ⟨rfl, fun i t l ht hl => ?_, stock_of_check (by decide)⟩) hr
  match i with
  | 0 => cases ht; cases hl; exact spinner_stays
  | 1 => cases ht; cases hl; exact spinner_stays
  | i + 2 => cases ht

theorem spinner_never_ends {s : Nat × Nat} : spinner s ≠ .done := by simp [spinner]

end Endless

end Threads
