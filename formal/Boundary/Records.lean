import Boundary.Counts

open Model

namespace Boundary

section Records

def HEAD : Nat := 19

def nameFrom (b : Buf) (stop : Nat) : Nat → Nat → Act (List Nat)
  | 0, _ => return []
  | fuel + 1, j =>
    if j ≥ stop then return [] else do
      let c ← Act.read (b.ptr.add j)
      if c = 0 then return [] else do
        let rest ← nameFrom b stop fuel (j + 1)
        return c :: rest

def walk (b : Buf) (n : Nat) : Nat → Nat → Act (List (Nat × Nat))
  | 0, _ => return []
  | fuel + 1, i =>
    if i + HEAD ≥ n then return [] else do
      let l ← Act.read (b.ptr.add (i + 16))
      if l = 0 ∨ i + l > n then return [] else do
        let _ ← Act.read (b.ptr.add (i + 18))
        let _ ← nameFrom b (i + l) n (i + HEAD)
        let rest ← walk b n fuel (i + l)
        return (i, l) :: rest

def byteLen (xs : List Nat) (i : Nat) : Nat := (xs[i + 16]?).getD 0

def spans (size : Nat → Nat) (n : Nat) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | fuel + 1, i =>
    if i + HEAD ≥ n then [] else
      if size i = 0 ∨ i + size i > n then [] else (i, size i) :: spans size n fuel (i + size i)

theorem ensures_holds_read {w : World} {b : Buf} {xs : List Nat} (h : b.Holds w.mem xs) {i : Nat} (hi : i < b.len) :
    Act.Ensures (Act.read (b.ptr.add i)) w (fun v w' => v = (xs[i]?).getD 0 ∧ b.Holds w'.mem xs) (fun _ => False) :=
  ensures_read h hi (fun v m' hv hh _ => ⟨by rw [hv]; rfl, hh⟩)

theorem name_ok {b : Buf} {xs : List Nat} {stop : Nat} (hs : stop ≤ b.len) : ∀ (fuel j : Nat) {w : World},
    b.Holds w.mem xs → Act.Ensures (nameFrom b stop fuel j) w (fun _ w' => b.Holds w'.mem xs) (fun _ => False)
  | 0, _, _, h => Act.ensures_pure h
  | fuel + 1, j, w, h => by
    unfold nameFrom
    by_cases hj : j ≥ stop
    · rw [ite_eq_left hj]; exact Act.ensures_pure h
    · rw [ite_eq_right hj]
      refine Act.ensures_bind (ensures_holds_read h (by omega)) ?_
      rintro c w₁ ⟨_, h₁⟩
      by_cases hc : c = 0
      · rw [ite_eq_left hc]; exact Act.ensures_pure h₁
      · rw [ite_eq_right hc]
        exact Act.ensures_bind (name_ok hs fuel (j + 1) h₁) (fun _ _ h₂ => Act.ensures_pure h₂)

theorem walk_spans {b : Buf} {xs : List Nat} {n : Nat} (hn : n ≤ b.len) : ∀ (fuel i : Nat) {w : World},
    b.Holds w.mem xs →
    Act.Ensures (walk b n fuel i) w (fun rs w' => rs = spans (byteLen xs) n fuel i ∧ b.Holds w'.mem xs) (fun _ => False)
  | 0, _, _, h => Act.ensures_pure ⟨rfl, h⟩
  | fuel + 1, i, w, h => by
    unfold walk spans
    by_cases hi : i + HEAD ≥ n
    · rw [ite_eq_left hi, ite_eq_left hi]; exact Act.ensures_pure ⟨rfl, h⟩
    · rw [ite_eq_right hi, ite_eq_right hi]
      have hH : HEAD = 19 := rfl
      refine Act.ensures_bind (ensures_holds_read h (by omega)) ?_
      rintro l w₁ ⟨hl₀, h₁⟩
      have hl₁ : l = byteLen xs i := hl₀
      subst hl₁
      by_cases hl : byteLen xs i = 0 ∨ i + byteLen xs i > n
      · simp only [ite_eq_left hl]; exact Act.ensures_pure ⟨rfl, h₁⟩
      · simp only [ite_eq_right hl]
        refine Act.ensures_bind (ensures_holds_read h₁ (by omega)) ?_
        rintro _ w₂ ⟨_, h₂⟩
        refine Act.ensures_bind (name_ok (by omega) n (i + HEAD) h₂) ?_
        intro _ w₃ h₃
        refine Act.ensures_bind (walk_spans hn fuel _ h₃) ?_
        rintro rs w₄ ⟨rfl, h₄⟩
        exact Act.ensures_pure ⟨rfl, h₄⟩

theorem spans_in {size : Nat → Nat} {n : Nat} : ∀ (fuel i : Nat), ∀ r ∈ spans size n fuel i,
    i ≤ r.1 ∧ 0 < r.2 ∧ r.1 + r.2 ≤ n
  | 0, _, _, h => by cases h
  | fuel + 1, i, r, h => by
    unfold spans at h
    split at h
    · cases h
    · split at h
      · cases h
      · rcases List.mem_cons.mp h with rfl | h
        · simp only; omega
        · have := spans_in fuel _ r h
          omega

theorem spans_apart {size : Nat → Nat} {n : Nat} : ∀ (fuel i : Nat),
    (spans size n fuel i).Pairwise (fun p q => p.1 + p.2 ≤ q.1)
  | 0, _ => .nil
  | fuel + 1, i => by
    unfold spans
    split
    · exact .nil
    · split
      · exact .nil
      · exact .cons (fun q hq => (spans_in fuel _ q hq).1) (spans_apart fuel _)

theorem spans_enough {size : Nat → Nat} {n : Nat} : ∀ (fuel k i : Nat), n ≤ i + fuel →
    spans size n fuel i = spans size n (fuel + k) i
  | 0, k, i, h => by
    cases k with
    | zero => rfl
    | succ k => simp only [spans, ite_eq_left (show i + HEAD ≥ n by omega)]
  | fuel + 1, k, i, h => by
    rw [show fuel + 1 + k = (fuel + k) + 1 by omega]
    unfold spans
    split
    · rfl
    · split
      · rfl
      · rw [spans_enough fuel k _ (by omega)]

theorem walk_ok {w : World} {b : Buf} {xs : List Nat} (h : b.Holds w.mem xs) {n : Nat} (hn : n ≤ b.len) :
    Act.Ensures (walk b n n 0) w (fun rs w' => b.Holds w'.mem xs ∧
      (∀ r ∈ rs, 0 < r.2 ∧ r.1 + r.2 ≤ n) ∧ rs.Pairwise (fun p q => p.1 + p.2 ≤ q.1)) := by
  refine Act.ensures_mono (walk_spans hn n 0 h) ?_ (fun _ h => h.elim)
  rintro rs w' ⟨rfl, hh⟩
  exact ⟨hh, fun r hr => (spans_in n 0 r hr).2, spans_apart n 0⟩

theorem walk_runs {w : World} {b : Buf} {xs : List Nat} (h : b.Holds w.mem xs) {n : Nat} (hn : n ≤ b.len)
    (fuel : Nat) : ∃ w', walk b n fuel 0 w = .ok (spans (byteLen xs) n fuel 0) w' := by
  have key := walk_spans hn fuel 0 h
  unfold Act.Ensures at key
  split at key
  · rename_i rs w' he
    exact ⟨w', by rw [he, key.1]⟩
  · exact key.elim
  · exact key.elim

theorem walk_fuel_enough {w : World} {b : Buf} {xs : List Nat} (h : b.Holds w.mem xs) {n : Nat} (hn : n ≤ b.len)
    (k : Nat) : (match walk b n n 0 w, walk b n (n + k) 0 w with
      | .ok rs _, .ok rs' _ => rs = rs'
      | _, _ => False) := by
  obtain ⟨w₁, h₁⟩ := walk_runs h hn n
  obtain ⟨w₂, h₂⟩ := walk_runs h hn (n + k)
  rw [h₁, h₂]
  exact spans_enough n k 0 (by omega)

def oldRecord : List Nat := List.replicate 16 0 ++ [20, 0, 4, 97]

theorem untested_walk_fails : ∃ (w : World) (b : Buf) (xs : List Nat) (n : Nat),
    b.Holds w.mem xs ∧ b.len < n ∧ walk b n n 0 w = .ub :=
  ⟨{ mem := packed oldRecord 0 }, packedBuf oldRecord 0, oldRecord, 40, packed_holds oldRecord 0, by decide, rfl⟩

end Records

end Boundary
