import IrDrop.Trace
import A64Leaf.Map
set_option autoImplicit false

namespace Ir.Drop

def rowsIn (mf : A64Leaf.MapFile) : List Row := mf.fns.map fun h => ⟨h.fnId, h.sym, h.textLo, h.textHi⟩

def byName (M : Module) : Std.HashMap FnName FnId :=
  (List.range M.fns.size).foldl (fun m f => match M.head? f with | some h => m.insert h.name f | none => m) ∅

def rowsFor (M : Module) (t : Read.Top) (rows : List Row) : Except String (List Row) :=
  let ids := byName M
  rows.mapM fun r => match (t.fns[r.fn]?).bind fun q => ids[q.head.name]? with
    | some f => .ok { r with fn := f }
    | none => .error s!"the map has @{r.fn} {r.sym}, the text has no such function"

inductive CallFlaw
  | unnamed (f g : FnId)
  | lost (f : FnId) (sym : String)
deriving Repr, DecidableEq

def CallFlaw.text (I : Module) : CallFlaw → String
  | .unnamed f g => s!"the machine code of {Face.fnFace I f} uses {Face.fnFace I g}, which the text of it does not name"
  | .lost f s => s!"the machine code of {Face.fnFace I f} uses {s}, which is gone"

def named (rows : List Row) : Std.HashMap String FnId := rows.foldl (fun m r => m.insert r.sym r.fn) ∅

def lostNames (I O : Module) : Std.HashSet String :=
  (List.range I.fns.size).foldl (fun m f => match I.fn? f with
    | some x => if gone I O f then (m.insert (fullName x.head)).insert x.head.path else m
    | none => m) ∅

def callFlaw (I : Module) (names : Std.HashMap String FnId) (lost : Std.HashSet String) (H : Hooks) (roots : List FnId)
    (h : A64Leaf.FnHint) : Option CallFlaw :=
  let l := refs H I h.fnId
  h.relocs.findSome? fun r => match names[r.sym]? with
    | some g => if g == h.fnId || l.contains g || roots.contains g then none else some (.unnamed h.fnId g)
    | none => if lost.contains r.sym then some (.lost h.fnId r.sym) else none

def callsFlaw (I : Module) (mf : A64Leaf.MapFile) : Option CallFlaw :=
  let rows := rowsIn mf
  let O := left I rows
  let H := Hooks.of I
  let names := named rows
  let lost := lostNames I O
  let roots := (rootList H I).map (·.1)
  mf.fns.findSome? (callFlaw I names lost H roots)

theorem calls_named {I : Module} {mf : A64Leaf.MapFile} (h : callsFlaw I mf = none) :
    ∀ x ∈ mf.fns, ∀ r ∈ x.relocs, ∀ g, (named (rowsIn mf))[r.sym]? = some g →
      g = x.fnId ∨ g ∈ refs (Hooks.of I) I x.fnId ∨ Root I g := by
  intro x hx r hr g hg
  unfold callsFlaw at h
  have h1 := List.findSome?_eq_none_iff.mp h x hx
  unfold callFlaw at h1
  have h2 := List.findSome?_eq_none_iff.mp h1 r hr
  rw [hg] at h2
  dsimp only at h2
  split at h2
  · rename_i k
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at k
    rcases k with (k | k) | k
    · exact .inl k
    · exact .inr (.inl k)
    · exact .inr (.inr k)
  · cases h2

def mapFits (mf : A64Leaf.MapFile) (T : Tables) : Bool :=
  mf.target == T.target && (mf.mode == .release) == T.release && !mf.fns.isEmpty

def judge (M : Module) (text map : ByteArray) : Except String (List Row) :=
  match A64Leaf.parseMap map with
  | .error e => .error e
  | .ok mf =>
    if !mapFits mf M.tab then .error "a map of another target or mode, or without a function"
    else match Read.tops 0 [text] with
      | .ok [(_, t)] => match rowsFor M t (rowsIn mf) with
        | .error e => .error e
        | .ok rows => match rowFlaw M rows with
          | none => .ok rows
          | some w => .error s!"{w.kind}: {w.text M (left M rows)}"
      | _ => .error "the text can not be read"

theorem judge_right {M : Module} {text map : ByteArray} {rows : List Row} (h : judge M text map = .ok rows) :
    rowFlaw M rows = none := by
  unfold judge at h
  repeat' (first | (cases h; done) | split at h)
  rename_i k
  cases h
  exact k

end Ir.Drop
