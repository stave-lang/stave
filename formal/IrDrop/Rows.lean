import IrDrop.Sound
set_option autoImplicit false

namespace Ir.Drop

def trim (I : Module) (kept : FnId → Bool) : Module :=
  { I with fns := (Array.range I.fns.size).map fun f => if kept f || (I.body? f).isNone then I.fn? f else none }

theorem trim_fn (I : Module) (kept : FnId → Bool) (f : FnId) :
    (trim I kept).fn? f = if kept f || (I.body? f).isNone then I.fn? f else none := by
  by_cases h : f < I.fns.size
  · unfold trim Module.fn?
    simp only [Array.getElem?_map, Array.getElem?_range, h, ite_true, Option.map_some]
    split <;> rfl
  · have a := fn_past (M := I) (Nat.le_of_not_lt h)
    have b := fn_past (M := trim I kept) (f := f) (by simpa [trim] using Nat.le_of_not_lt h)
    rw [a, b]
    split <;> rfl

theorem trim_gone (I : Module) (kept : FnId → Bool) (f : FnId) :
    gone I (trim I kept) f = ((I.body? f).isSome && !kept f) := by
  unfold gone
  have : (trim I kept).body? f = if kept f || (I.body? f).isNone then I.body? f else none := by
    unfold Module.body?
    rw [trim_fn]
    unfold Module.body?
    split <;> rfl
  rw [this]
  cases kept f <;> cases I.body? f <;> simp

structure Row where
  fn : FnId
  sym : String
  lo : Nat
  hi : Nat
deriving Repr, DecidableEq

def fullName (h : Head) : String :=
  h.path ++ "@" ++ ".".intercalate (h.name.id.map toString) ++ (if h.name.unchecked then ".u" else "")

abbrev Paths := Std.TreeMap String Nat

def pathsOf (M : Module) (rows : List Row) : Paths :=
  rows.foldl (fun m r => match M.head? r.fn with
    | some h => m.insert h.path (m.getD h.path 0 + 1)
    | none => m) ∅

def rowFits (P : Paths) (M : Module) (r : Row) : Bool :=
  match M.fn? r.fn with
  | some x => x.body.isSome && decide (r.lo < r.hi) &&
      (r.sym == fullName x.head || x.head.symbol == some r.sym || r.sym == x.head.path && P.getD x.head.path 0 == 1)
  | none => false

def inOrder : List Row → Bool
  | r :: s :: l => decide (r.hi ≤ s.lo) && inOrder (s :: l)
  | _ => true

inductive RowFlaw
  | wrong (r : Row)
  | order
  | cut (x : Flaw)
deriving Repr, DecidableEq

def RowFlaw.kind : RowFlaw → String | .wrong _ => "shifted" | .order => "order" | .cut x => x.kind

def RowFlaw.text (M O : Module) : RowFlaw → String
  | .wrong r => s!"the map calls @{r.fn} {r.sym}, the text has {if (M.fn? r.fn).isSome then (Face.fnFace M r.fn) else "no such function"}"
  | .order => "the functions of the map overlap or are out of order"
  | .cut x => x.text M O

def rowSet (n : Nat) (rows : List Row) : Array Bool := rows.foldl (fun a r => a.setIfInBounds r.fn true) (.replicate n false)

def left (I : Module) (rows : List Row) : Module :=
  let s := rowSet I.fns.size rows
  trim I fun f => s.getD f false

def rowFlaw (I : Module) (rows : List Row) : Option RowFlaw :=
  let P := pathsOf I rows
  match rows.find? fun r => !rowFits P I r with
  | some r => some (.wrong r)
  | none => if inOrder rows then (flaw I (left I rows)).map .cut else some .order

theorem rowSet_at (n : Nat) (rows : List Row) (f : FnId) : ∀ (a : Array Bool), a.size = n →
    (rows.foldl (fun a r => a.setIfInBounds r.fn true) a).getD f false = (a.getD f false || decide (f < n) && rows.any (·.fn == f)) := by
  induction rows with
  | nil => intro a _; simp
  | cons r rows ih =>
    intro a h
    rw [List.foldl_cons, ih _ (by simpa using h), List.any_cons]
    by_cases e : r.fn = f
    · subst e
      by_cases l : r.fn < n
      · simp [Array.getD_eq_getD_getElem?, h, l]
      · simp [Array.getD_eq_getD_getElem?, h, l]
    · have e' : (r.fn == f) = false := by simpa using e
      simp [Array.getD_eq_getD_getElem?, e, e']

theorem left_gone (I : Module) (rows : List Row) (f : FnId) :
    gone I (left I rows) f = ((I.body? f).isSome && !rows.any (·.fn == f)) := by
  unfold left
  dsimp only
  rw [trim_gone]
  unfold rowSet
  rw [rowSet_at I.fns.size _ _ _ (by simp)]
  by_cases l : f < I.fns.size
  · simp [l, Array.getD_eq_getD_getElem?]
  · have : I.body? f = none := by unfold Module.body?; rw [fn_past (Nat.le_of_not_lt l)]; rfl
    simp [this]

theorem rowFlaw_cut {I : Module} {rows : List Row} (h : rowFlaw I rows = none) :
    Cut I (left I rows) ∧ ∀ f, (I.body? f).isSome → (Kept I (left I rows) f ↔ ∃ r ∈ rows, r.fn = f) := by
  unfold rowFlaw at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · refine ⟨flaw_cut (Option.map_eq_none_iff.mp h), fun f hf => ?_⟩
      unfold Kept
      rw [left_gone, hf]
      simp
    · cases h

theorem rows_named {I : Module} {rows : List Row} (h : rowFlaw I rows = none) : ∀ r ∈ rows, ∃ x, I.fn? r.fn = some x ∧ x.body.isSome = true ∧
    (r.sym = fullName x.head ∨ x.head.symbol = some r.sym ∨ r.sym = x.head.path) := by
  intro r hr
  unfold rowFlaw at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hn
    have := List.find?_eq_none.mp hn r hr
    simp only [Bool.not_eq_true', Bool.not_eq_false] at this
    unfold rowFits at this
    split at this
    · rename_i x hx
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at this
      obtain ⟨⟨h1, _⟩, h2⟩ := this
      refine ⟨x, hx, h1, ?_⟩
      rcases h2 with (h2 | h2) | h2
      · exact .inl h2
      · exact .inr (.inl h2)
      · exact .inr (.inr h2.1)
    · cases this

theorem rows_ordered {I : Module} {rows : List Row} (h : rowFlaw I rows = none) : inOrder rows = true := by
  unfold rowFlaw at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · assumption
    · cases h

theorem rows_sized {I : Module} {rows : List Row} (h : rowFlaw I rows = none) : ∀ r ∈ rows, r.lo < r.hi := by
  intro r hr
  unfold rowFlaw at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hn
    have := List.find?_eq_none.mp hn r hr
    simp only [Bool.not_eq_true', Bool.not_eq_false] at this
    unfold rowFits at this
    split at this
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.1.2
    · cases this

def Placing (W : World) (I : Module) (rows : List Row) : Prop :=
  ∀ w g, W.fnAt w = some g → Root I g ∨ Taken (left I rows) g

theorem rows_sound {I : Module} {rows : List Row} (h : rowFlaw I rows = none) {W : World} (hw : Placing W I rows) :
    RefinesOn (Kept I (left I rows)) W I (left I rows) ∧ RefinesOn (Kept I (left I rows)) W (left I rows) I :=
  have C := (rowFlaw_cut h).1
  ⟨C.refines (C.placed hw), C.refined (C.placed hw)⟩

end Ir.Drop
