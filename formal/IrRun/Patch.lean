import Ir
set_option autoImplicit false

namespace Ir

def patch (a : Array UInt8) (o : Nat) : List UInt8 → Array UInt8
  | [] => a
  | x :: xs => patch (a.setIfInBounds o x) (o + 1) xs

theorem patch_size (l : List UInt8) : ∀ (a : Array UInt8) (o : Nat), (patch a o l).size = a.size := by
  induction l with
  | nil => intro a o; rfl
  | cons x l ih => intro a o; rw [patch, ih, Array.size_setIfInBounds]

theorem patch_get (l : List UInt8) : ∀ (a : Array UInt8) (o i : Nat), i < a.size →
    (patch a o l)[i]? = if o ≤ i ∧ i < o + l.length then l[i - o]? else a[i]? := by
  induction l with
  | nil => intro a o i _; rw [ite_eq_right (by simp only [List.length_nil]; omega)]; rfl
  | cons x l ih =>
    intro a o i h
    rw [patch, ih _ _ _ (by rw [Array.size_setIfInBounds]; exact h), Array.getElem?_setIfInBounds]
    simp only [List.length_cons]
    by_cases h1 : o = i
    · subst h1
      rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left h, ite_eq_left (by omega), Nat.sub_self]; rfl
    · rw [ite_eq_right h1]
      by_cases h2 : o + 1 ≤ i ∧ i < o + 1 + l.length
      · rw [ite_eq_left h2, ite_eq_left (by omega), show i - o = (i - (o + 1)) + 1 by omega, List.getElem?_cons_succ]
      · rw [ite_eq_right h2, ite_eq_right (by omega)]

def patches (a : Array UInt8) (l : List (Nat × List UInt8)) : Array UInt8 := l.foldr (fun d a => patch a d.1 d.2) a

theorem patches_size (l : List (Nat × List UInt8)) (a : Array UInt8) : (patches a l).size = a.size := by
  induction l with
  | nil => rfl
  | cons d l ih => exact (patch_size _ _ _).trans ih

theorem patches_get (l : List (Nat × List UInt8)) (a : Array UInt8) (i : Nat) (h : i < a.size) :
    (patches a l)[i]? = match l.find? (fun d => decide (d.1 ≤ i) && decide (i < d.1 + d.2.length)) with
      | some d => d.2[i - d.1]?
      | none => a[i]? := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    show (patch (patches a l) d.1 d.2)[i]? = _
    rw [patch_get _ _ _ _ (by rw [patches_size]; exact h), List.find?_cons, ih]
    by_cases hd : d.1 ≤ i ∧ i < d.1 + d.2.length
    · rw [ite_eq_left hd, decide_eq_true hd.1, decide_eq_true hd.2]; rfl
    · rw [ite_eq_right hd]
      have : (decide (d.1 ≤ i) && decide (i < d.1 + d.2.length)) = false := by
        rw [← Bool.not_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact hd
      rw [this]

def Static.word (F : Fixed) (r : Ref) : List UInt8 :=
  bytes 8 ((match r.target with | .inl s => F.strAddr s | .inr s => F.staticAddr s).toNat + r.add)

def Static.image (F : Fixed) (s : Static) (n : Nat) : List UInt8 :=
  (patches (patches (Array.replicate n 0) s.data) (s.refs.map fun r => (r.off, Static.word F r))).toList

theorem Static.word_length (F : Fixed) (r : Ref) : (Static.word F r).length = 8 := rfl

theorem Static.image_eq (F : Fixed) (s : Static) (n : Nat) : s.image F n = (List.range n).map (s.start F) := by
  apply List.ext_getElem?
  intro i
  unfold Static.image
  rw [Array.getElem?_toList]
  by_cases h : i < n
  · rw [List.getElem?_map, List.getElem?_range h, patches_get _ _ _ (by rw [patches_size, Array.size_replicate]; exact h),
      List.find?_map, show ((fun d : Nat × List UInt8 => decide (d.1 ≤ i) && decide (i < d.1 + d.2.length)) ∘
        fun r => (r.off, Static.word F r)) = fun r => decide (r.off ≤ i) && decide (i < r.off + 8) from rfl, Option.map_some]
    unfold Static.start
    cases hr : s.refs.find? (fun r => decide (r.off ≤ i) && decide (i < r.off + 8)) with
    | some r =>
      have hb := List.find?_some hr
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      have hl := Static.word_length F r
      show (Static.word F r)[i - r.off]? = some ((Static.word F r).getD (i - r.off) 0)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      rfl
    | none =>
      show (patches (Array.replicate n 0) s.data)[i]? = _
      rw [patches_get _ _ _ (by rw [Array.size_replicate]; exact h)]
      cases hd : s.data.find? (fun d => decide (d.1 ≤ i) && decide (i < d.1 + d.2.length)) with
      | some d =>
        have hb := List.find?_some hd
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        show d.2[i - d.1]? = some (d.2.getD (i - d.1) 0)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        rfl
      | none => show (Array.replicate n (0 : UInt8))[i]? = some 0; rw [Array.getElem?_replicate, ite_eq_left h]
  · rw [Array.getElem?_eq_none (by rw [patches_size, patches_size, Array.size_replicate]; omega),
      List.getElem?_eq_none (by rw [List.length_map, List.length_range]; omega)]

end Ir
