import Boundary.Counts

open Model

namespace Boundary

section Clamp

def readClamped (b : Buf) : Act Buf := do
  let r ← Act.foreign (spare b) (b.cap - b.len)
  if r < 0 then return b
  return { b with len := b.len + min r.toNat (b.cap - b.len) }

theorem clamped_read_ok {w : World} {b : Buf} {xs : List Nat} (h : b.Holds w.mem xs) (hw : Honest w) :
    Act.Ensures (readClamped b) w (fun b' w' => Kept b b' w w') (Ended b w) := by
  unfold readClamped
  refine Act.ensures_bind (R := fun r w' => w'.ask = w.ask ∧ b.Holds w'.mem xs ∧ Untouched b.ptr.block w.mem w'.mem ∧
      (0 ≤ r → ∃ ys, Buf.Holds w'.mem { b with len := b.len + min r.toNat (b.cap - b.len) } ys)) ?_ ?_
  · refine ensures_foreign_spare h (hw.inside _ _ _)
      (fun m' hh hu hg => ⟨⟨rfl, hh, hu, fun h0 => ?_⟩, Holds.ended hh hu⟩)
    obtain ⟨ys, hy, _⟩ := hg (min (w.ask w.time (spare b) (b.cap - b.len)).ret.toNat (b.cap - b.len)) (Nat.min_le_right _ _)
      (fun i hi => hw.filled _ _ _ i (by omega) (by omega))
    exact ⟨ys, hy⟩
  · intro r w' ⟨ha, hh, hu, hg⟩
    by_cases hr : r < 0
    · simp only [hr, ite_true]
      exact Act.ensures_pure ⟨ha, rfl, rfl, hu, xs, hh⟩
    · simp only [hr, ite_false]
      obtain ⟨ys, hy⟩ := hg (by omega)
      exact Act.ensures_pure ⟨ha, rfl, rfl, hu, ys, hy⟩

def overstating : World := { mem := packed [] 1, ask := fun _ _ n => { ret := n + 1 } }

theorem overstating_fair : Fair overstating :=
  ⟨(fun _ _ _ _ he => by cases he), fun _ _ n h => by
    have : (n : Int) + 1 ≤ n := h
    omega⟩

theorem clamp_needs_more : ∃ (w : World) (b : Buf) (xs : List Nat), b.Holds w.mem xs ∧ Fair w ∧
    (∃ w', script true b [.read, .get 0] w = .stop w') ∧
    (do let b' ← readClamped b; Act.read (b'.ptr.add 0) : Act Nat) w = .ub ∧ (∃ b' w', readClamped b w = .ok b' w' ∧ 0 < b'.len) :=
  ⟨overstating, packedBuf [] 1, [], packed_holds [] 1, overstating_fair, ⟨_, rfl⟩, rfl, ⟨_, _, rfl, Nat.zero_lt_one⟩⟩

end Clamp

end Boundary
