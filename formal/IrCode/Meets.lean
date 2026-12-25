import IrCode.Stated
set_option autoImplicit false

namespace Ir.Code

open Checked (W128 Node Triple)

def Example.thread : Word := 4096#64
def Example.stated : Word := 8192#64

def Example.bare : Mem := ⟨∅, [⟨Example.thread, Block.size, .heap⟩, ⟨Example.stated, Stated.size, .slot⟩], Example.thread⟩

def Example.start : Mem :=
  (Example.bare.write (Example.thread + BitVec.ofNat 64 0) (cells (bytes 8 4096))).write
    (Example.stated + BitVec.ofNat 64 0) (cells (bytes 8 0))

theorem bare_ok : Example.bare.Ok where
  apart := by decide
  fits := by decide
  tidy a b h := by
    have : Example.bare.byte a = none := by
      unfold Example.bare Mem.byte
      simp
    rw [this] at h; cases h

theorem Spells.whole {m : Mem} {p : Word} {k : Nat} {bs : List UInt8} (hk : k + bs.length ≤ 2 ^ 64) :
    Spells (m.write (p + BitVec.ofNat 64 k) (cells bs)) p k bs :=
  Spells.part (d := 0) [] [] (by simp) rfl (by simpa [cells] using hk)

theorem start_meets : Example.start.Ok ∧ InThread Example.start ∧ StatedAt Example.start Example.stated [] := by
  have t : Example.start.thread = Example.thread := by unfold Example.start; rw [write_thread, write_thread]; rfl
  have l : Example.start.live = Example.bare.live := by unfold Example.start; rw [Mem.write_live, Mem.write_live]
  have r1 : Room Example.start Example.thread Block.size := ⟨by decide, _, by rw [l]; exact .head _, by decide, by decide⟩
  have r2 : Room Example.start Example.stated Stated.size := ⟨by decide, _, by rw [l]; exact .tail _ (.head _), by decide, by decide⟩
  refine ⟨?_, ⟨by rw [t]; exact r1, ?_⟩, ⟨r2, by decide, Spells.whole (by decide), ?_, ?_, ?_⟩⟩
  · refine Mem.reach_write (Mem.reach_write bare_ok (k := 8) (by decide) (by decide)) (k := 8) ?_ (by decide)
    unfold Mem.reach
    rw [Mem.write_live]
    decide
  · rw [t]
    intro k b h
    have hk : k < 8 := by simpa [bytes_length] using (List.getElem?_eq_some_iff.mp h).1
    have : Spells (Example.bare.write (Example.thread + BitVec.ofNat 64 0) (cells (bytes 8 4096))) Example.thread 0 (bytes 8 4096) :=
      Spells.whole (by decide)
    have g := this k b h
    rw [Nat.zero_add] at g
    unfold Example.start
    rw [write_away _ (by decide), g]
    have := past Example.thread k
    rw [dist, this]
    simp only [cells, List.length_map, bytes_length, Example.stated, Example.thread, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  all_goals intro i x h; cases h

theorem meets (st : List Triple) (h : st.length ≤ 4) : ∃ m p, m.Ok ∧ InThread m ∧ StatedAt m p st := by
  suffices ∀ n (st : List Triple), st.length = n → n ≤ 4 → ∃ m : Mem, m.thread = Example.thread ∧ m.Ok ∧ InThread m ∧ StatedAt m Example.stated st by
    obtain ⟨m, _, h⟩ := this _ st rfl h
    exact ⟨m, _, h⟩
  intro n
  induction n with
  | zero =>
    intro st h _
    rw [List.eq_nil_of_length_eq_zero h]
    exact ⟨_, by unfold Example.start; rw [write_thread, write_thread]; rfl, start_meets⟩
  | succ n ih =>
    intro st h hn
    rcases List.eq_nil_or_concat st with rfl | ⟨l, ⟨f, t, w⟩, rfl⟩
    · simp at h
    · rw [List.concat_eq_append] at h ⊢
      have hl : l.length = n := by simpa using h
      obtain ⟨m, mt, ok, th, s⟩ := ih l hl (by omega)
      have ⟨a, o⟩ := pushed_at (f := f) (t := t) (w := w) s (by omega)
      have e : Checked.push l f t w = l ++ [(f, t, w)] := by unfold Checked.push; exact ite_eq_right (by omega)
      rw [e] at a
      refine ⟨_, o.thread.trans mt, ?_, ⟨?_, ?_⟩, a⟩
      · have n1 := node_length f
        have n2 := node_length t
        have n3 := words_length w
        have n4 := count_length (l.length + 1)
        unfold pushed
        have room := s.room
        have w1 : ∀ {m : Mem} {k : Nat} {cs : Cells}, m.Ok → Room m Example.stated Stated.size → k + cs.length ≤ Stated.size →
            (m.write (Example.stated + BitVec.ofNat 64 k) cs).Ok ∧ Room (m.write (Example.stated + BitVec.ofNat 64 k) cs) Example.stated Stated.size :=
          fun ok r hk => ⟨Mem.reach_write ok (r.reach _ _ hk true) (Nat.le_refl _), r.same (Mem.write_live _ _ _)⟩
        have ⟨o1, r1⟩ := w1 (k := 8 + 12 * l.length) (cs := wcheck.tab.types.store 10 (node f)) ok room (by unfold Stated.size; omega)
        have ⟨o2, r2⟩ := w1 (k := 56 + 12 * l.length) (cs := wcheck.tab.types.store 10 (node t)) o1 r1 (by unfold Stated.size; omega)
        have ⟨o3, r3⟩ := w1 (k := 104 + 16 * l.length) (cs := wcheck.tab.types.store 1 (w128 w)) o2 r2 (by unfold Stated.size; omega)
        exact (w1 (k := 0) o3 r3 (by unfold Stated.size; omega)).1
      · rw [o.thread]; exact th.room.same o.live
      · rw [o.thread]
        intro k b hb
        have hk : k < 8 := by simpa [bytes_length] using (List.getElem?_eq_some_iff.mp hb).1
        rw [o.rest _ ?_]
        · exact th.this k b hb
        · have := past Example.thread k
          rw [mt, dist, this]
          simp only [Example.stated, Example.thread, Stated.size, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
          omega

theorem widths_meet (c : Nat) : (1 ≤ W128.intWidth c ∧ W128.intWidth c ≤ 64) ∧ W128.intWidth c < 2 ^ 32 := by
  unfold W128.intWidth
  repeat' split
  all_goals decide

end Ir.Code
