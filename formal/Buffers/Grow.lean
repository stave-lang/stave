import Buffers.Release

open Model

namespace Buffers

theorem moveSlots_ok {b c : Buf} {xs : List Nat} (hne : b.ptr.block ≠ c.ptr.block) :
    ∀ (k : Nat) {w : World}, b.Room w.mem → c.Room w.mem → k ≤ b.cap → k ≤ c.cap → k ≤ xs.length →
      (∀ i, i < k → w.mem.valAt b.ptr.block i = xs[i]?) →
      ∃ m', moveSlots b.ptr c.ptr k w = .ok () { w with mem := m' } ∧ b.Room m' ∧ c.Room m' ∧
        m'.blocks.length = w.mem.blocks.length ∧ (∀ i, i < k → m'.valAt c.ptr.block i = xs[i]?) ∧
        (∀ i, i < k → m'.valAt b.ptr.block i = none) ∧
        (∀ i, k ≤ i → m'.valAt b.ptr.block i = w.mem.valAt b.ptr.block i) ∧
        (∀ B i, B ≠ b.ptr.block → B ≠ c.ptr.block → m'.slotAt B i = w.mem.slotAt B i) ∧
        (∀ B, alive m' B = alive w.mem B) ∧ (w.mem.Fresh → m'.Fresh)
  | 0, w, hb, hc, _, _, _, _ =>
    ⟨w.mem, rfl, hb, hc, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ => rfl, id⟩
  | k + 1, w, hb, hc, h1, h2, h3, hv => by
    obtain ⟨m₁, e₁, hb₁, hc₁, hl₁, hn₁, hg₁, hr₁, ho₁, hd₁, hf₁⟩ :=
      moveSlots_ok hne k hb hc (by omega) (by omega) (by omega) (fun i hi => hv i (by omega))
    have hk : m₁.valAt b.ptr.block k = some xs[k] := by
      rw [hr₁ k (Nat.le_refl _), hv k (by omega), List.getElem?_eq_getElem (by omega)]
    obtain ⟨m₂, e₂, hb₂, ht₂, hv₂⟩ := act_take (w := { w with mem := m₁ }) hb₁ (by omega : k < b.cap) hk
    have hc₂ : c.Room m₂ := room_same hc₁ (fun i => ht₂.other _ _ (.inl hne.symm))
    obtain ⟨m₃, e₃, hc₃, ht₃, hv₃⟩ := act_write (w := { w with mem := m₂ }) hc₂ (by omega : k < c.cap) xs[k]
    refine ⟨m₃, ?_, room_same hb₂ (fun i => ht₃.other _ _ (.inl hne)), hc₃, ?_, ?_, ?_, ?_, ?_, fun B =>
      (ht₃.live B).trans ((ht₂.live B).trans (hd₁ B)), fun hf => ht₃.fresh (ht₂.fresh (hf₁ hf))⟩
    · unfold moveSlots
      rw [act_bind_ok e₁, act_bind_ok e₂, e₃]
    · rw [ht₃.size, ht₂.size]; exact hl₁
    · intro i hi
      by_cases hik : i = k
      · rw [hik, hv₃, List.getElem?_eq_getElem (by omega)]
      · rw [ht₃.val (.inr hik), ht₂.val (.inl hne.symm)]; exact hn₁ i (by omega)
    · intro i hi
      rw [ht₃.val (.inl hne)]
      by_cases hik : i = k
      · rw [hik]; exact hv₂
      · rw [ht₂.val (.inr hik)]; exact hg₁ i (by omega)
    · intro i hi
      rw [ht₃.val (.inl hne), ht₂.val (.inr (by omega))]; exact hr₁ i (by omega)
    · intro B i h4 h5
      rw [ht₃.other _ _ (.inl h5), ht₂.other _ _ (.inl h4)]; exact ho₁ B i h4 h5

theorem alloc_elsewhere {m : Mem} {n B i : Nat} (hB : B ≠ m.blocks.length) :
    (m.alloc n).2.slotAt B i = m.slotAt B i := by
  rcases Nat.lt_or_ge B m.blocks.length with h | h
  · exact Mem.alloc_other h
  · rw [slotAt_past h, slotAt_past (by simp [Mem.alloc]; omega)]

theorem alloc_room (m : Mem) (n l : Nat) (hl : l ≤ n) : Buf.Room (m.alloc n).2 ⟨(m.alloc n).1, l, n⟩ :=
  ⟨hl, rfl, rfl, fun _ hi => (Mem.alloc_owns hi).1, fun _ =>
    ⟨⟨true, List.replicate n ⟨none, [([m.next], .active)]⟩⟩, by simp [Mem.alloc], rfl, by simp⟩⟩

theorem alive_alloc (m : Mem) (n B : Nat) :
    alive (m.alloc n).2 B = if B = m.blocks.length then true else alive m B := by
  unfold alive Mem.alloc
  rcases Nat.lt_trichotomy B m.blocks.length with h | h | h
  · simp only [List.getElem?_append_left h, Nat.ne_of_lt h, ite_false]
  · subst h; simp
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
    simp only [Nat.ne_of_gt h, ite_false]

theorem growTo_ok {w : World} {b : Buf} {xs : List Nat} (h : b.Holds w.mem xs) {cap : Nat} (hl : b.len ≤ cap)
    (hc : 0 < cap) :
    Act.Ensures (growTo b cap) w
      (fun b' w' => b'.Holds w'.mem xs ∧ b'.cap = cap ∧ b'.len = b.len ∧ Frame w b w' b' ∧ w'.gone = w.gone ∧
        ∀ B i, B < w.mem.blocks.length → ¬ Mine b B → w'.mem.slotAt B i = w.mem.slotAt B i)
      (fun w' => w'.mem = w.mem ∧ w'.gone = w.gone) := by
  unfold growTo
  refine Act.ensures_bind (R := fun r w' => w'.gone = w.gone ∧ w'.ask = w.ask ∧ match r with
    | none => w'.mem = w.mem
    | some p => p = (w.mem.alloc cap).1 ∧ w'.mem = (w.mem.alloc cap).2) (ensures_alloc ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩) ?_
  rintro r w₁ ⟨hg, hk, hr⟩
  cases r with
  | none => exact ⟨hr, hg⟩
  | some p =>
    obtain ⟨rfl, hm⟩ := hr
    have hnew := alloc_room w.mem cap b.len hl
    have hsize : (w.mem.alloc cap).2.blocks.length = w.mem.blocks.length + 1 := by simp [Mem.alloc]
    have hblk : (w.mem.alloc cap).1.block = w.mem.blocks.length := rfl
    have hdead : ∀ B, B ≠ w.mem.blocks.length → alive w.mem B = false → alive (w.mem.alloc cap).2 B = false :=
      fun B hne hB => by rw [alive_alloc]; simp [hne, hB]
    by_cases hz : b.cap = 0
    · simp only [hz, ite_true]
      have hx := holds_nil_of_cap h hz
      refine ⟨⟨by rw [hm]; exact hnew, h.len, fun i hi => ?_⟩, rfl, rfl, ⟨by rw [hm]; omega, hk, fun hf => by
        rw [hm]; exact hf.alloc cap, fun _ => .inr (Nat.le_of_eq hblk.symm), fun B i hB _ _ => by
        rw [hm]; exact Mem.alloc_other hB, fun B hB hn => ?_⟩, hg, fun B i hB _ => by rw [hm]; exact Mem.alloc_other hB⟩
      · have := h.len; subst hx; simp only [List.length_nil] at this; simp only at hi; omega
      · rw [hm]
        exact hdead B (fun e => hn ⟨hc, by rw [e]; exact hblk.symm⟩) (hB.elim (fun g => by have := g.1; omega) id)
    · simp only [hz, ite_false]
      have hlt := room_lt h.room (by omega)
      have hb₁ : b.Room w₁.mem := room_same h.room (fun i => by rw [hm]; exact Mem.alloc_other hlt)
      rw [← hm] at hnew hsize
      have hne : b.ptr.block ≠ (w.mem.alloc cap).1.block := by rw [hblk]; omega
      obtain ⟨m₂, e₂, hb₂, hc₂, hl₂, hv₂, _, _, ho₂, hd₂, hf₂⟩ := moveSlots_ok (c := ⟨(w.mem.alloc cap).1, b.len, cap⟩)
        (xs := xs) hne b.len hb₁ hnew h.room.len hl (Nat.le_of_eq h.len) (fun i hi => by
          rw [← h.elems i hi, hm]; unfold Mem.valAt; rw [Mem.alloc_other hlt])
      refine ensures_step e₂ ?_
      obtain ⟨m₃, e₃, hl₃, hg₃, ho₃, hd₃, hf₃⟩ := act_free (w := { w₁ with mem := m₂ }) hb₂ (by omega)
      have hold : ∀ B i, B < w.mem.blocks.length → ¬ Mine b B → m₃.slotAt B i = w.mem.slotAt B i := fun B i hB hn => by
        have h1 : B ≠ b.ptr.block := fun e => hn ⟨by omega, e⟩
        rw [ho₃ B i h1, ho₂ B i h1 (by rw [hblk]; omega), hm]; exact Mem.alloc_other hB
      refine ensures_step e₃ ?_
      refine ⟨⟨room_same hc₂ (fun i => ho₃ _ _ hne.symm), h.len, fun i hi => ?_⟩, rfl, rfl, ⟨?_, hk, fun hf => ?_, fun _ =>
        .inr (Nat.le_of_eq hblk.symm), fun B i hB hn _ => hold B i hB hn, fun B hB hn => ?_⟩, hg, hold⟩
      · rw [← hv₂ i hi]; unfold Mem.valAt; rw [ho₃ _ _ hne.symm]
      · show w.mem.blocks.length ≤ m₃.blocks.length
        simp only at hl₃; omega
      · exact hf₃ (hf₂ (by rw [hm]; exact hf.alloc cap))
      · show alive m₃ B = false
        rw [hd₃]
        by_cases hbb : B = b.ptr.block
        · simp only [hbb, ite_true]
        · simp only [hbb, ite_false]
          show alive m₂ B = false
          rw [hd₂, hm]
          exact hdead B (fun e => hn ⟨hc, by rw [e]; exact hblk.symm⟩) (hB.elim (fun g => absurd g.2 hbb) id)

theorem reserve_ok {w : World} {b : Buf} {xs : List Nat} (h : b.Holds w.mem xs) (extra : Nat) :
    Act.Ensures (reserve b extra) w
      (fun b' w' => b'.Holds w'.mem xs ∧ b'.len = b.len ∧ b.len + extra ≤ b'.cap ∧ Frame w b w' b' ∧
        w'.gone = w.gone ∧ ∀ B i, B < w.mem.blocks.length → ¬ Mine b B → w'.mem.slotAt B i = w.mem.slotAt B i)
      (fun w' => w'.mem = w.mem ∧ w'.gone = w.gone) := by
  have hlen := h.room.len
  unfold reserve
  split
  · exact ⟨h, rfl, by omega, Frame.refl _ _, rfl, fun _ _ _ _ => rfl⟩
  · have hg : b.len + extra ≤ grown b extra ∧ 0 < grown b extra := by
      unfold grown; split <;> omega
    exact Act.ensures_mono (growTo_ok h (by omega) hg.2) (fun b' w' ⟨h1, h2, h3, h4, h5⟩ =>
      ⟨h1, h3, by omega, h4, h5⟩) (fun _ h => h)

end Buffers
