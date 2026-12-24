import Core.HeapRuns

namespace Core.Heap

def blank : Mem := fun _ => .raw 0

def oneFree : Mem := ((blank.set 0 (.head 128 false true)).set 120 (.tail 128)).set 128 (.head 32 true false)

theorem oneFree_laid : Laid oneFree 0 true [(128, false), (32, true)] 160 true := by
  refine ⟨by decide, rfl, fun _ => ⟨rfl, rfl⟩, by decide, rfl, (fun e => by cases e), rfl, rfl⟩

def carveCut (m : Mem) (cur start need n : Nat) : Option Mem := flagBelow (m.set start (.head need true true)) cur (start + n) false

theorem a_cut_carve_gives_a_live_block_away : ∃ m m', carveCut oneFree 160 0 32 128 = some m ∧ m 0 = .head 32 true true ∧
    give m 160 128 = some (m', 32) ∧ m' 0 = .head 160 false true := ⟨_, _, rfl, rfl, rfl, rfl⟩

theorem a_cut_carve_breaks : ¬ ∀ (m m' : Mem) (ts : List Tile) (z start need n : Nat) (e : Bool), Laid m 0 true ts z e → carveCut m z start need n = some m' →
    ∃ us e', Laid m' 0 true us z e' := by
  intro h
  obtain ⟨us, e, g⟩ := h oneFree _ _ 160 0 32 128 _ oneFree_laid rfl
  match us, g with
  | (n, held) :: us, g =>
    have h0 := g.2.1
    have h0 : Cell.head 32 true true = .head n held true := h0
    simp only [Cell.head.injEq, and_true] at h0
    obtain ⟨rfl, rfl⟩ := h0
    match us, g.2.2.2 with
    | (_, _) :: _, g => have h1 : Cell.raw 0 = .head _ _ _ := g.2.1; cases h1

def three : Mem := ((blank.set 0 (.head 32 true true)).set 32 (.head 32 true true)).set 64 (.head 32 true true)

theorem three_laid : Laid three 0 true [(32, true), (32, true), (32, true)] 96 true :=
  ⟨by decide, rfl, (fun e => by cases e), by decide, rfl, (fun e => by cases e), by decide, rfl, (fun e => by cases e), rfl, rfl⟩

def giveAll (cur : Nat) : List Nat → Mem → Option Mem
  | [], m => some m
  | a :: as, m => (give m cur a).bind fun r => giveAll cur as r.1

theorem given_once_each_is_fine : ∃ m, giveAll 96 [32, 0] three = some m ∧ m 0 = .head 64 false true ∧ m 56 = .tail 64 ∧ m 64 = .head 32 true false :=
  ⟨_, rfl, rfl, rfl, rfl⟩

theorem given_twice_makes_a_free_block_inside_a_free_block :
    ∃ m, giveAll 96 [32, 0, 32] three = some m ∧ m 0 = .head 64 false true ∧ m 32 = .head 32 false true ∧ ∀ ts e, ¬ Laid m 0 true ts 96 e := by
  refine ⟨_, rfl, rfl, rfl, fun ts e g => ?_⟩
  match ts, g with
  | (n, held) :: ts, g =>
    have h0 : Cell.head 64 false true = .head n held true := g.2.1
    simp only [Cell.head.injEq, and_true] at h0
    obtain ⟨rfl, rfl⟩ := h0
    have h1 : Cell.tail 32 = .tail 64 := (g.2.2.1 rfl).2
    cases h1

def twoTiles : Mem := ((blank.set 0 (.head 32 false true)).set 24 (.tail 32)).set 32 (.head 32 true false)

theorem without_the_flag_the_bytes_of_the_user_are_a_size : ∃ m m', carve twoTiles 64 0 0 32 = some (m, 32) ∧
    give ((m.set 32 (.head 32 true false)).set 24 (.tail 32)) 64 32 = some (m', 32) ∧ m' 0 = .head 64 false true ∧
    give (m.set 24 (.tail 32)) 64 32 ≠ some (m', 32) := by
  refine ⟨_, _, rfl, rfl, rfl, fun h => ?_⟩
  have := congrArg (fun r => r.map fun r => r.1 0) h
  revert this
  decide

end Core.Heap
