import Core.HeapResize

namespace Core.Links

open Core.Heap

def two : Option (Mem × Nat × Nat × Nat) := do
  let (m, cur, x) ← atTop bare 1024 48
  let (m, cur, y) ← atTop m cur 48
  some (m, cur, x, y)

def grown (r : Option (Bool × Mem × Nat × Nat)) : Option (Bool × Nat × Nat) := r.map fun (ok, _, cur, k) => (ok, cur, k)

theorem two_live_blocks_stand_one_above_the_other : two.map (fun (_, cur, x, y) => (cur, x, y)) = some (1120, 1024, 1072) := by decide +kernel

def goneThenResized : Option (Nat × Nat × Nat × Nat) := do
  let (m, cur, x, _) ← two
  let m ← give small m cur x
  let (_, m, cur, k) ← resize small m cur x 48 true
  let first ← walk m 512 (8 * bin 48) 0
  let (_, z, _) ← takeFound small m cur first 0 48
  some (x, k, first, z)

theorem a_resize_of_a_block_that_was_given_back_keeps_it_in_its_list : goneThenResized = some (1024, 48, 1024, 1024) := by decide +kernel

def resizeOver (s : Spot) (m : Mem) (cur at_ need : Nat) : Option (Bool × Mem × Nat × Nat) := do
  let h ← headAt m at_
  let up ← headAt m (at_ + h.1)
  let (m, _, k) ← fillHeld s ⟨m, cur, at_, h.1 + up.1, h.2.2⟩ 0 need
  some (true, m, cur, k)

theorem without_the_test_of_the_block_above_two_live_blocks_overlap : grown (two.bind fun (m, cur, x, _) => resizeOver small m cur x 96) = some (true, 1120, 96) ∧
    grown (two.bind fun (m, cur, x, _) => resize small m cur x 96 true) = some (false, 1120, 48) := by decide +kernel

def resizeUp (s : Spot) (m : Mem) (cur at_ need : Nat) : Option (Bool × Mem × Nat × Nat) := do
  let h ← headAt m at_
  let w ← swallowUp s ⟨m, cur, at_, h.1, h.2.2⟩
  let w : Work := { w with cur := at_ + need, size := need }
  let (m, _, k) ← fillHeld s w 0 need
  some (true, m, w.cur, k)

theorem without_the_test_of_the_top_a_block_rises_over_a_live_one : grown (two.bind fun (m, cur, x, _) => resizeUp small m cur x 144) = some (true, 1168, 144) ∧
    grown (two.bind fun (m, cur, x, _) => resize small m cur x 144 true) = some (false, 1120, 48) ∧
    grown (two.bind fun (m, cur, _, y) => resizeUp small m cur y 144) = grown (two.bind fun (m, cur, _, y) => resize small m cur y 144 true) := by decide +kernel

end Core.Links
