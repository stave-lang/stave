import Boundary.Records

open Model

namespace Boundary

section WideRecords

def wideLen (xs : List Nat) (i : Nat) : Nat := (xs[i + 16]?).getD 0 + 256 * (xs[i + 17]?).getD 0

def walkWide (b : Buf) (n : Nat) : Nat → Nat → Act (List (Nat × Nat))
  | 0, _ => return []
  | fuel + 1, i =>
    if i + HEAD ≥ n then return [] else do
      let lo ← Act.read (b.ptr.add (i + 16))
      let hi ← Act.read (b.ptr.add (i + 17))
      if lo + 256 * hi = 0 ∨ i + (lo + 256 * hi) > n then return [] else do
        let _ ← Act.read (b.ptr.add (i + 18))
        let _ ← nameFrom b (i + (lo + 256 * hi)) n (i + HEAD)
        let rest ← walkWide b n fuel (i + (lo + 256 * hi))
        return (i, lo + 256 * hi) :: rest

theorem wide_spans {b : Buf} {xs : List Nat} {n : Nat} (hn : n ≤ b.len) : ∀ (fuel i : Nat) {w : World},
    b.Holds w.mem xs →
    Act.Ensures (walkWide b n fuel i) w (fun rs w' => rs = spans (wideLen xs) n fuel i ∧ b.Holds w'.mem xs) (fun _ => False)
  | 0, _, _, h => Act.ensures_pure ⟨rfl, h⟩
  | fuel + 1, i, w, h => by
    unfold walkWide spans
    by_cases hi : i + HEAD ≥ n
    · rw [ite_eq_left hi, ite_eq_left hi]; exact Act.ensures_pure ⟨rfl, h⟩
    · rw [ite_eq_right hi, ite_eq_right hi]
      have hH : HEAD = 19 := rfl
      refine Act.ensures_bind (ensures_holds_read h (by omega)) ?_
      rintro lo w₁ ⟨hlo, h₁⟩
      refine Act.ensures_bind (ensures_holds_read h₁ (by omega)) ?_
      rintro hi' w₂ ⟨hhi, h₂⟩
      have hl : lo + 256 * hi' = wideLen xs i := by rw [hlo, hhi]; rfl
      rw [hl]
      by_cases hs : wideLen xs i = 0 ∨ i + wideLen xs i > n
      · simp only [ite_eq_left hs]; exact Act.ensures_pure ⟨rfl, h₂⟩
      · simp only [ite_eq_right hs]
        refine Act.ensures_bind (ensures_holds_read h₂ (by omega)) ?_
        rintro _ w₃ ⟨_, h₃⟩
        refine Act.ensures_bind (name_ok (by omega) n (i + HEAD) h₃) ?_
        intro _ w₄ h₄
        refine Act.ensures_bind (wide_spans hn fuel _ h₄) ?_
        rintro rs w₅ ⟨rfl, h₅⟩
        exact Act.ensures_pure ⟨rfl, h₅⟩

theorem wide_walk_ok {w : World} {b : Buf} {xs : List Nat} (h : b.Holds w.mem xs) {n : Nat} (hn : n ≤ b.len) :
    Act.Ensures (walkWide b n n 0) w (fun rs w' => b.Holds w'.mem xs ∧
      (∀ r ∈ rs, 0 < r.2 ∧ r.1 + r.2 ≤ n) ∧ rs.Pairwise (fun p q => p.1 + p.2 ≤ q.1)) (fun _ => False) := by
  refine Act.ensures_mono (wide_spans hn n 0 h) ?_ (fun _ h => h)
  rintro rs w' ⟨rfl, hh⟩
  exact ⟨hh, fun r hr => (spans_in n 0 r hr).2, spans_apart n 0⟩

theorem wide_walk_runs {w : World} {b : Buf} {xs : List Nat} (h : b.Holds w.mem xs) {n : Nat} (hn : n ≤ b.len)
    (k : Nat) : ∃ w', walkWide b n (n + k) 0 w = .ok (spans (wideLen xs) n n 0) w' := by
  have key := wide_spans hn (n + k) 0 h
  unfold Act.Ensures at key
  split at key
  · rename_i rs w' he
    exact ⟨w', by rw [he, key.1, ← spans_enough n k 0 (by omega)]⟩
  · exact key.elim
  · exact key.elim

def oldWideRecord : List Nat := List.replicate 16 0 ++ [20, 0, 4, 97]

theorem untested_wide_walk_fails : ∃ (w : World) (b : Buf) (xs : List Nat) (n : Nat),
    b.Holds w.mem xs ∧ b.len < n ∧ walkWide b n n 0 w = .ub :=
  ⟨{ mem := packed oldWideRecord 0 }, packedBuf oldWideRecord 0, oldWideRecord, 40, packed_holds oldWideRecord 0,
    by decide, rfl⟩

end WideRecords

end Boundary
