import Buffers.Slots

open Model

namespace Buffers

def Mine (b : Buf) (B : Nat) : Prop := 0 < b.cap ∧ B = b.ptr.block

def Spared (w : World) (B : Nat) : Prop := ∀ t, ∀ e ∈ (w.ask t Act.nowhere 0).writes, e.1.block ≠ B

def Others (w : World) (b : Buf) (w' : World) : Prop :=
  ∀ B i, B < w.mem.blocks.length → ¬ Mine b B → Spared w B → w'.mem.slotAt B i = w.mem.slotAt B i

structure Frame (w : World) (b : Buf) (w' : World) (b' : Buf) : Prop where
  size : w.mem.blocks.length ≤ w'.mem.blocks.length
  ask : w'.ask = w.ask
  fresh : w.mem.Fresh → w'.mem.Fresh
  home : 0 < b'.cap → Mine b b'.ptr.block ∨ w.mem.blocks.length ≤ b'.ptr.block
  other : Others w b w'
  gone : ∀ B, (Mine b B ∨ alive w.mem B = false) → ¬ Mine b' B → alive w'.mem B = false

theorem slotAt_past {m : Mem} {B i : Nat} (h : m.blocks.length ≤ B) : m.slotAt B i = none := slotAt_dead (alive_past h)

theorem Frame.refl (w : World) (b : Buf) : Frame w b w b :=
  ⟨Nat.le_refl _, rfl, id, fun h => .inl ⟨h, rfl⟩, fun _ _ _ _ _ => rfl, fun _ h hn => h.elim (fun g => absurd g hn) id⟩

theorem mine_congr {b b' : Buf} (hc : b'.cap = b.cap) (hp : b'.ptr = b.ptr) (B : Nat) : Mine b' B ↔ Mine b B := by
  unfold Mine; rw [hc, hp]

theorem Frame.only {w : World} {m' : Mem} {b b' : Buf} {i : Nat} (hc : b'.cap = b.cap) (hp : b'.ptr = b.ptr)
    (hi : i < b.cap) (h : Only w.mem m' b.ptr.block i) : Frame w b { w with mem := m' } b' :=
  ⟨Nat.le_of_eq h.size.symm, rfl, h.fresh, fun g => .inl ⟨by rw [← hc]; exact g, by rw [hp]⟩,
    fun B i _ hn _ => h.other _ _ (.inl (fun e => hn ⟨by omega, e⟩)), fun B hB hn => by
      rw [mine_congr hc hp] at hn
      exact (h.live B).trans (hB.elim (fun g => absurd g hn) id)⟩

theorem Frame.len {w w' : World} {b b' : Buf} (h : Frame w b w' b') (n : Nat) : Frame w b w' { b' with len := n } :=
  ⟨h.size, h.ask, h.fresh, h.home, h.other, h.gone⟩

theorem Others.trans {w w' w'' : World} {b b' : Buf} (h : Frame w b w' b') (h' : Others w' b' w'') :
    Others w b w'' := by
  intro B i hB hn hq
  rw [h' B i (Nat.lt_of_lt_of_le hB h.size) (fun hm => ?_) (by unfold Spared; rw [h.ask]; exact hq)]
  · exact h.other B i hB hn hq
  · rcases h.home hm.1 with g | g
    · rw [← hm.2] at g; exact hn g
    · have := hm.2; omega

theorem Frame.trans {w w' w'' : World} {b b' b'' : Buf} (h : Frame w b w' b') (h' : Frame w' b' w'' b'') :
    Frame w b w'' b'' := by
  refine ⟨Nat.le_trans h.size h'.size, h'.ask.trans h.ask, fun hf => h'.fresh (h.fresh hf), fun hc => ?_,
    Others.trans h h'.other, fun B hB hn => ?_⟩
  · rcases h'.home hc with g | g
    · rw [g.2]; exact h.home g.1
    · exact .inr (Nat.le_trans h.size g)
  · by_cases hm : Mine b' B
    · exact h'.gone B (.inl hm) hn
    · exact h'.gone B (.inr (h.gone B hB hm)) hn

theorem holds_nil_of_cap {m : Mem} {b : Buf} {xs : List Nat} (h : b.Holds m xs) (hc : b.cap = 0) : xs = [] := by
  have h1 := h.room.len
  have h2 := h.len
  exact List.eq_nil_of_length_eq_zero (by omega)

theorem holds_val {m : Mem} {b : Buf} {xs : List Nat} (h : b.Holds m xs) {i : Nat} (hi : i < xs.length) :
    i < b.cap ∧ m.valAt b.ptr.block i = some xs[i] := by
  have h1 := h.room.len
  have h2 := h.len
  exact ⟨by omega, by rw [h.elems i (by omega), List.getElem?_eq_getElem hi]⟩

theorem holds_same {m m' : Mem} {b : Buf} {xs : List Nat} (h : b.Holds m xs)
    (hs : ∀ i, m'.slotAt b.ptr.block i = m.slotAt b.ptr.block i) : b.Holds m' xs :=
  ⟨room_same h.room hs, h.len, fun i hi => by rw [← h.elems i hi]; unfold Mem.valAt; rw [hs]⟩

end Buffers
