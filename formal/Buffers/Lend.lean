import Buffers.Many
import Buffers.Script

open Model

namespace Buffers

structure Lent (m : Mem) (q : Part) (ps : List Part) : Prop where
  fresh : m.Fresh
  whole : Full m q
  apart : ps.Pairwise Apart
  full : ∀ p ∈ ps, Full m p
  above : ∀ p ∈ ps, Above q.ptr.tag p.ptr.tag

theorem lent_nothing {m : Mem} {q : Part} (hf : m.Fresh) (h : Full m q) : Lent m q [] :=
  ⟨hf, h, .nil, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩

theorem lent_access {m : Mem} {q : Part} {ps : List Part} (h : Lent m q ps) {as : List Access}
    (has : ∀ a ∈ as, ∃ p ∈ ps, Through p a) : ∃ m', m.accesses as = some m' ∧ Lent m' q ps := by
  obtain ⟨m', e, h1, h2, h3⟩ := accesses_parts h.apart as h.full has
  exact ⟨m', e, h2.fresh h.fresh, parent_full h.whole h2 h1 h.above h3, h.apart, h1, h.above⟩

theorem lent_more {w : World} {q : Part} {ps : List Part} (h : Lent w.mem q ps) {o n : Nat} (hr : o + n ≤ q.len)
    (ha : ∀ p ∈ ps, Apart ⟨q.ptr.add o, n⟩ p) :
    ∃ p m', Act.borrow (q.ptr.add o) n .reserved w = .ok p { w with mem := m' } ∧ p.block = q.ptr.block ∧
      p.off = q.ptr.off + o ∧ Lent m' q (⟨p, n⟩ :: ps) := by
  obtain ⟨m', e, h1, h2, h3, _⟩ := borrow_part h.fresh h.whole hr
  refine ⟨_, m', e, rfl, rfl, h1, h3 q h.whole, .cons (fun p hp => ha p hp) h.apart, fun p hp => ?_, fun p hp => ?_⟩
  · rcases List.mem_cons.mp hp with hp | hp
    · rw [hp]; exact h2
    · exact h3 p (h.full p hp)
  · rcases List.mem_cons.mp hp with hp | hp
    · rw [hp]; exact List.suffix_cons _ _
    · exact h.above p hp

theorem lent_back {m : Mem} {q : Part} {ps : List Part} (h : Lent m q ps) {p : Part} : Lent m q (ps.erase p) :=
  ⟨h.fresh, h.whole, h.apart.sublist List.erase_sublist, fun p hp => h.full p (List.mem_of_mem_erase hp),
    fun p hp => h.above p (List.mem_of_mem_erase hp)⟩

theorem holds_full {m : Mem} {b : Buf} {xs : List Nat} (h : b.Holds m xs) : Full m ⟨b.ptr, b.len⟩ := by
  intro i hi
  have hl := h.room.len
  have hx := h.len
  simp only at hi ⊢
  rw [h.room.off, Nat.zero_add]
  exact ⟨h.room.owns i (by omega), by rw [h.elems i hi, List.getElem?_eq_getElem (by omega)]; rfl⟩

theorem setLen_ok {m : Mem} {b : Buf} (h : b.Room m) {n : Nat} (hn : n ≤ b.cap)
    (hv : ∀ i, i < n → (m.valAt b.ptr.block i).isSome) :
    ∃ ys, ys.length = n ∧ Buf.Holds m { b with len := n } ys := by
  refine ⟨(List.range n).map (fun i => (m.valAt b.ptr.block i).getD 0), by simp, room_len h n hn, by simp, fun i hi => ?_⟩
  simp only at hi ⊢
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hv i hi)
  rw [List.getElem?_map, List.getElem?_range hi, hv]; simp [hv]

theorem view_ok {w : World} {b : Buf} {xs : List Nat} (hf : w.mem.Fresh) (h : b.Holds w.mem xs) :
    Act.Ensures (Act.borrow b.ptr b.len .reserved) w (fun p w' => ∀ as, (∀ a ∈ as, Through ⟨p, b.len⟩ a) →
      ∃ m ys, w'.mem.accesses as = some m ∧ ys.length = xs.length ∧ b.Holds m ys) (fun _ => False) := by
  obtain ⟨m₁, e₁, _, h₂, h₃, _, _, g₁, _, _, u₁⟩ := borrow_part (q := ⟨b.ptr, b.len⟩) (o := 0) (n := b.len) hf
    (holds_full h) (Nat.le_of_eq (Nat.zero_add _))
  have hl := h.room.len
  refine ensures_of_ok e₁ (fun as has => ?_)
  have hin : ∀ i, ¬ i < b.len → ¬ (subPart ⟨b.ptr, b.len⟩ 0 b.len w.mem.next).covers b.ptr.block i := fun i hi hc => by
    have h1 := hc.2.2
    simp only [subPart, h.room.off] at h1
    omega
  have hr₁ : b.Room m₁ := room_owned h.room (fun i hi => g₁ _ _ _ (h.room.owns i hi)) (u₁ _ _ (hin _ (by omega)))
  obtain ⟨m, e, k1, k2, k3⟩ := accesses_parts (ps := [subPart ⟨b.ptr, b.len⟩ 0 b.len w.mem.next])
    (List.pairwise_singleton _ _) as (m := m₁) (by simpa using h₂) (fun a ha => ⟨_, List.mem_singleton.mpr rfl, has a ha⟩)
  have hup : ∀ p ∈ [subPart ⟨b.ptr, b.len⟩ 0 b.len w.mem.next], Above b.ptr.tag p.ptr.tag := fun p hp => by
    rw [List.mem_singleton.mp hp]; exact List.suffix_cons _ _
  have hr₂ : b.Room m := room_owned hr₁ (fun i hi => parent_owns (hr₁.owns i hi) k2 k1 hup k3)
    (k3 _ _ (fun p hp => by rw [List.mem_singleton.mp hp]; exact hin _ (by omega)))
  have hfull : Full m ⟨b.ptr, b.len⟩ := parent_full (h₃ _ (holds_full h)) k2 k1 hup k3
  obtain ⟨ys, hy, hh⟩ := setLen_ok hr₂ hl (fun i hi => by
    have := (hfull i hi).2
    simpa [h.room.off] using this)
  exact ⟨m, ys, e, by rw [hy, h.len], hh⟩

end Buffers
