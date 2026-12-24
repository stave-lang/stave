namespace Core

def set {α : Type} (f : Nat → α) (i : Nat) (x : α) : Nat → α := fun j => if j = i then x else f j

theorem set_same {α : Type} (f : Nat → α) (i : Nat) (x : α) : set f i x i = x := by simp [set]

theorem set_other {α : Type} {f : Nat → α} {i j : Nat} (x : α) (h : j ≠ i) : set f i x j = f j := by simp [set, h]

theorem set_id {α : Type} (f : Nat → α) (i : Nat) : set f i (f i) = f := by
  funext j; by_cases h : j = i
  · rw [h, set_same]
  · exact set_other _ h

theorem set_twice {α : Type} (f : Nat → α) (i : Nat) (x y : α) : set (set f i x) i y = set f i y := by
  funext j; by_cases h : j = i
  · rw [h, set_same, set_same]
  · rw [set_other _ h, set_other _ h, set_other _ h]

end Core
