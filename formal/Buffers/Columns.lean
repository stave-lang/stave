import Buffers.Many

open Model

namespace Buffers

def columns (cap len : Nat) : Nat → List Nat → List (Nat × Nat)
  | _, [] => []
  | acc, s :: ss => (cap * acc, len * s) :: columns cap len (acc + s) ss

def rowSize (sizes : List Nat) : Nat := sizes.sum

theorem columns_inside {cap len : Nat} (hl : len ≤ cap) : ∀ (sizes : List Nat) (acc : Nat),
    ∀ r ∈ columns cap len acc sizes, cap * acc ≤ r.1 ∧ r.1 + r.2 ≤ cap * (acc + rowSize sizes)
  | [], _, _, h => absurd h List.not_mem_nil
  | s :: ss, acc, r, h => by
    have h2 : len * s ≤ cap * s := Nat.mul_le_mul_right s hl
    simp only [columns] at h
    have hs : rowSize (s :: ss) = s + rowSize ss := by simp [rowSize]
    simp only [hs, Nat.mul_add]
    rcases List.mem_cons.mp h with e | h
    · rw [e]; simp only; omega
    · have h3 := columns_inside hl ss (acc + s) r h
      simp only [Nat.mul_add] at h3
      omega

theorem columns_apart {cap len : Nat} (hl : len ≤ cap) : ∀ (sizes : List Nat) (acc : Nat),
    (columns cap len acc sizes).Pairwise (fun r s => r.1 + r.2 ≤ s.1)
  | [], _ => .nil
  | s :: ss, acc => by
    refine .cons (fun r hr => ?_) (columns_apart hl ss (acc + s))
    have h1 := (columns_inside hl ss (acc + s) r hr).1
    have h2 : len * s ≤ cap * s := Nat.mul_le_mul_right s hl
    rw [Nat.mul_add] at h1
    simp only; omega

theorem columns_aligned {cap len base al : Nat} (hb : base % al = 0) (hc : cap % al = 0) :
    ∀ (sizes : List Nat) (acc : Nat), ∀ r ∈ columns cap len acc sizes, ∀ a, al % a = 0 → (base + r.1) % a = 0
  | [], _, _, h, _, _ => absurd h List.not_mem_nil
  | s :: ss, acc, r, h, a, ha => by
    simp only [columns] at h
    rcases List.mem_cons.mp h with e | h
    · rw [e]
      have h1 := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero ha) (Nat.dvd_of_mod_eq_zero hb)
      have h2 := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero ha) (Nat.dvd_of_mod_eq_zero hc)
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add h1 (Nat.dvd_trans h2 (Nat.dvd_mul_right _ _)))
    · exact columns_aligned hb hc ss (acc + s) r h a ha

theorem columns_get {cap len : Nat} : ∀ (sizes : List Nat) (acc k : Nat) (h : k < sizes.length),
    (columns cap len acc sizes)[k]? = some (cap * (acc + (sizes.take k).sum), len * sizes[k])
  | s :: ss, acc, 0, _ => by simp [columns]
  | s :: ss, acc, k + 1, h => by
    have := columns_get (cap := cap) (len := len) ss (acc + s) k (by simpa using h)
    simp only [columns, List.getElem?_cons_succ, List.take_succ_cons, List.sum_cons, List.getElem_cons_succ, this,
      Nat.add_assoc]

theorem columns_ok {w : World} {p : Ptr} {cap len : Nat} (hl : len ≤ cap) {sizes : List Nat} (hf : w.mem.Fresh)
    (hr : ∀ r ∈ columns cap len 0 sizes, Full w.mem ⟨p.add r.1, r.2⟩) :
    ∃ ps m', lendAll ⟨p, cap * rowSize sizes⟩ (columns cap len 0 sizes) w = .ok ps { w with mem := m' } ∧
      ps.length = sizes.length ∧ ps.Pairwise Apart ∧
      ∀ as, (∀ a ∈ as, ∃ q ∈ ps, Through q a) → ∃ m, m'.accesses as = some m ∧ (∀ q ∈ ps, Full m q) ∧
        ∀ r ∈ columns cap len 0 sizes, Full m ⟨p.add r.1, r.2⟩ := by
  obtain ⟨ps, m', e, _, s', hd, hacc⟩ := lend_apart (q := ⟨p, cap * rowSize sizes⟩) hf hr (columns_apart hl sizes 0)
  have hlen : ∀ (sizes : List Nat) (acc : Nat), (columns cap len acc sizes).length = sizes.length := fun sizes => by
    induction sizes with
    | nil => intro _; rfl
    | cons s ss ih => intro acc; simp [columns, ih]
  refine ⟨ps, m', e, by rw [s'.get.1, hlen], hd, fun as has => ?_⟩
  obtain ⟨m, h1, h2, h3⟩ := hacc as has
  exact ⟨m, h1, h2, fun r hm => h3 _ (hr r hm) rfl⟩

end Buffers
