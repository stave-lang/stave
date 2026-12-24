import Core.Order

namespace Core.Insert

open Core.Node (MAX)

mutual
def code : Tree Nat → List Nat
  | .mk a es cs => a :: es.length :: es ++ codes cs
def codes : List (Tree Nat) → List Nat
  | [] => [0]
  | t :: ts => 1 :: code t ++ codes ts
end

def leafFrom (at_ n : Nat) : Tree Nat := .mk at_ ((List.range 11).map (· + n)) []

def twelve : List (Tree Nat) := (List.range 12).map fun k => leafFrom (100 + k) (100 * k)

def fullRoot : Tree Nat := .mk 50 ((List.range 11).map (· * 100 + 50)) twelve

def noRoll (t : Tree Nat) (path : List Nat) (full : Nat) (e : Nat) (new : List Nat) : Tree Nat :=
  let w := descend ((new.drop 1).reverse ++ new.take 1) ⟨t, path, fun _ => false, path.length - full - 1⟩
  finish e { w with turn := fun _ => false }

def halfRoot : Tree Nat := .mk 50 [100, 200] [leafFrom 1 0, leafFrom 2 101, leafFrom 3 201]

example : code (topDown halfRoot [1, 5] 1 777 [7]) = code (bottomUp halfRoot [1, 5] 777 [7]) := by decide +kernel

example : code (topDown fullRoot [5, 5] 2 777 [7, 8, 9]) = code (bottomUp fullRoot [5, 5] 777 [7, 8, 9]) := by decide +kernel

example : code (topDown fullRoot [9, 3] 2 777 [7, 8, 9]) = code (bottomUp fullRoot [9, 3] 777 [7, 8, 9]) := by decide +kernel

theorem without_the_roll_other_nodes :
    ¬ ∀ (t : Tree Nat) (path : List Nat) (full e : Nat) (new : List Nat), Path t path full → new.length = full → full ≠ path.length →
      noRoll t path full e new = bottomUp t path e new := by
  intro h
  have h1 := h halfRoot [1, 5] 1 777 [7] (.inr ⟨[], 1, [5], rfl, rfl, by decide, by decide, _, rfl, by decide, rfl, by decide⟩) rfl (by decide)
  exact absurd (congrArg code h1) (by decide +kernel)

theorem without_the_roll_same_order :
    flat (noRoll halfRoot [1, 5] 1 777 [7]) = flat (bottomUp halfRoot [1, 5] 777 [7]) := by decide +kernel

def splitAlways (cutAt : Nat) (t : Tree Nat) (i c : Nat) (e id : Nat) : Tree Nat :=
  let t := modAt (splitKid i cutAt id) t []
  if c ≤ cutAt then modAt (putLeaf c e) t [i] else modAt (putLeaf (c - cutAt - 1) e) t [i + 1]

theorem one_cut_for_all_gives_other_nodes (cutAt : Nat) (h : cutAt < 11) :
    ∃ c, c ≤ 11 ∧ splitAlways cutAt halfRoot 1 c 777 7 ≠ bottomUp halfRoot [1, c] 777 [7] := by
  have : ∀ k : Fin 11, ∃ c : Fin 12, code (splitAlways k.val halfRoot 1 c.val 777 7) ≠ code (bottomUp halfRoot [1, c.val] 777 [7]) := by
    decide +kernel
  obtain ⟨c, hc⟩ := this ⟨cutAt, h⟩
  exact ⟨c.val, by omega, fun e => hc (congrArg code e)⟩

theorem blocks_in_the_order_they_came_give_other_nodes :
    ¬ ∀ (t : Tree Nat) (path : List Nat) (full e : Nat) (new : List Nat), Path t path full → new.length = full → full ≠ path.length →
      finish e (descend new ⟨t, path, fun _ => false, path.length - full - 1⟩) = bottomUp t path e new := by
  intro h
  have h1 := h (.mk 60 [5000] [fullRoot, fullRoot]) [0, 9, 3] 2 777 [7, 8]
    (.inr ⟨[], 0, [9, 3], rfl, rfl, by decide, by decide, _, rfl, by decide, by decide, _, rfl, by decide, rfl, by decide⟩) rfl (by decide)
  exact absurd (congrArg code h1) (by decide +kernel)

end Core.Insert
