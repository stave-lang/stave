import IrText
set_option autoImplicit false

namespace Ir.Drop

def gone (I O : Module) (f : FnId) : Bool := (I.body? f).isSome && (O.body? f).isNone

def known (I : Module) (path : String) : Option FnId :=
  (List.range I.fns.size).find? fun f => (I.fn? f).any fun x => x.head.known && x.head.path == path && x.body.isSome

structure Hooks where
  copy : Option FnId
  fill : Option FnId
  signal : Option FnId
  thread : Option FnId

def Hooks.of (I : Module) : Hooks :=
  ⟨known I "std.slice.copy_raw", known I "std.slice.fill_raw", known I "runtime.panic.on_signal", known I "runtime.thread.entry"⟩

def hidden (H : Hooks) (T : Tables) : Op → Option FnId
  | .copyBytes => H.copy
  | .fillBytes => H.fill
  | .cpuInit => T.init
  | .callOnStack | .table .mainAddr => T.main
  | .table .signalHandler => H.signal
  | .table .threadStart => H.thread
  | _ => none

def instRefs (H : Hooks) (T : Tables) (i : Inst) : List FnId := Face.instGoals i ++ (hidden H T i.op).toList

def blockRefs (H : Hooks) (T : Tables) (b : Block) : List FnId := b.insts.toList.flatMap (instRefs H T) ++ Face.termGoals b.term

def refs (H : Hooks) (M : Module) (f : FnId) : List FnId := ((M.body? f).getD #[]).toList.flatMap (blockRefs H M.tab)

def exported (I : Module) (f : FnId) : Bool := (I.fn? f).any fun x => x.head.symbol.isSome && x.body.isSome

def exportNames (I : Module) : List String :=
  (List.range I.fns.size).filterMap fun f => (I.fn? f).bind fun x => if x.body.isSome then x.head.symbol else none

def fromC (I : Module) (own : List String) (f : FnId) : Bool :=
  (I.fn? f).any fun x => x.body.isNone && x.head.library.isSome && x.head.symbol.any fun s => !own.contains s

def callsC (I : Module) (own : List String) (f : FnId) : Bool :=
  ((I.body? f).getD #[]).any fun b => b.insts.any fun i => match i.op with | .call g => fromC I own g | _ => false

def usesC (I O : Module) : Bool :=
  let own := exportNames I
  (List.range I.fns.size).any fun f => !gone I O f && callsC I own f

def opens (I : Module) (f : FnId) : Bool :=
  ((I.body? f).getD #[]).any fun b => b.insts.any fun i => match i.op with | .sys .dlOpen => true | _ => false

def opensLeft (I O : Module) : Bool := (List.range I.fns.size).any fun f => !gone I O f && opens I f

def pathAt (I : Module) (path : String) : Option FnId :=
  (List.range I.fns.size).find? fun f => (I.fn? f).any fun x => x.head.path == path && x.body.isSome

inductive System | linux | macos | wasm | none
deriving DecidableEq, Repr

def systemOf (target : String) : System :=
  let has := fun p => (target.splitOn p).length > 1
  if has "-macos" then .macos else if has "wasm" then .wasm else if has "-none" then .none else .linux

def entryOf (I : Module) : Option FnId :=
  match systemOf I.tab.target with
  | .macos => pathAt I "runtime.start.macos_entry"
  | .wasm => known I "runtime.start.entry_wasm"
  | .none => known I "runtime.start.entry"
  | .linux => if usesC I I then known I "runtime.start.c_entry" else known I "runtime.start.entry"

def rootList (H : Hooks) (I : Module) : List (FnId × String) :=
  I.tab.main.toList.map (·, "main") ++ (entryOf I).toList.map (·, "program entry") ++
    (known I "runtime.panic.trap").toList.map (·, "trap handler") ++ (known I "runtime.panic.begin").toList.map (·, "start of a panic") ++
    (if systemOf I.tab.target = .linux then H.signal.toList.map (·, "signal handler") ++ H.thread.toList.map (·, "thread entry") else []) ++
    ((List.range I.fns.size).filter (exported I)).map (·, "export")

def losesC (I O : Module) : Bool := systemOf I.tab.target = .linux && usesC I I && !usesC I O

def losesLoader (I O : Module) : Bool :=
  systemOf I.tab.target = .linux && !usesC I I && opensLeft I I && !opensLeft I O

def missing (I : Module) : Option String :=
  if systemOf I.tab.target = .linux && I.tab.main.isSome then
    if (entryOf I).isNone then some "program entry"
    else if (known I "runtime.panic.trap").isNone then some "trap handler"
    else none
  else none

def Root (I : Module) (f : FnId) : Prop := f ∈ (rootList (Hooks.of I) I).map (·.1)

inductive Flaw
  | tables | size
  | changed (f : FnId)
  | refers (f g : FnId)
  | root (f : FnId) (what : String)
  | c
  | loader
  | missing (what : String)
deriving Repr, DecidableEq

def Flaw.kind : Flaw → String
  | .tables => "tables" | .size => "size" | .changed _ => "changed" | .refers _ _ => "refers" | .root _ _ => "root" | .c => "c"
  | .loader => "loader" | .missing _ => "missing"

def Flaw.text (I O : Module) : Flaw → String
  | .tables => "the texts have different tables"
  | .size => "the texts have tables of functions of different size"
  | .changed f => s!"{if (I.fn? f).isSome then Face.fnFace I f else Face.fnFace O f}: kept, and not the same as before"
  | .refers f g => s!"{Face.fnFace I f}: kept, and it refers to {Face.fnFace I g}, which is gone"
  | .root f w => s!"{Face.fnFace I f}: gone, and it is a root ({w})"
  | .c => "the program calls C, and every function that does is gone: it would start without the C library that its runtime was built for"
  | .loader => "the program opens libraries, and every function that does is gone: it would be a static image with a runtime that was built for a dynamic one"
  | .missing w => s!"the text has no {w}, so whether it is kept can not be judged"

deriving instance DecidableEq for Types
deriving instance DecidableEq for Tables

def fnFlaw (H : Hooks) (I O : Module) (f : FnId) : Option Flaw :=
  if gone I O f then none
  else if I.fn? f = O.fn? f then ((refs H I f).find? (gone I O)).map (.refers f)
  else some (.changed f)

def rootFlaw (H : Hooks) (I O : Module) : Option Flaw :=
  ((rootList H I).find? fun r => gone I O r.1).map fun r => .root r.1 r.2

def flaw (I O : Module) : Option Flaw :=
  if I.tab = O.tab then
    if I.fns.size = O.fns.size then
      let H := Hooks.of I
      match missing I with
      | some w => some (.missing w)
      | none =>
        match rootFlaw H I O with
        | some x => some x
        | none =>
          if losesC I O then some .c
          else if losesLoader I O then some .loader
          else (List.range I.fns.size).findSome? (fnFlaw H I O)
    else some .size
  else some .tables

structure Cut (I O : Module) : Prop where
  tab : I.tab = O.tab
  size : I.fns.size = O.fns.size
  same : ∀ f, gone I O f = false → I.fn? f = O.fn? f
  closed : ∀ f g, gone I O f = false → g ∈ refs (Hooks.of I) I f → gone I O g = false
  rooted : ∀ f, Root I f → gone I O f = false
  hosted : losesC I O = false
  loaded : losesLoader I O = false
  whole : missing I = none

theorem fn_past {M : Module} {f : FnId} (h : M.fns.size ≤ f) : M.fn? f = none := by
  unfold Module.fn?; rw [Array.getElem?_eq_none h]; rfl

theorem fnFlaw_none {H : Hooks} {I O : Module} {f : FnId} (h : fnFlaw H I O f = none) (k : gone I O f = false) :
    I.fn? f = O.fn? f ∧ ∀ g ∈ refs H I f, gone I O g = false := by
  unfold fnFlaw at h
  rw [k] at h
  simp only [Bool.false_eq_true, ite_false] at h
  split at h
  · rename_i e
    refine ⟨e, fun g hg => ?_⟩
    have := List.find?_eq_none.mp (Option.map_eq_none_iff.mp h) g hg
    simpa using this
  · cases h

theorem flaw_cut {I O : Module} (h : flaw I O = none) : Cut I O := by
  unfold flaw at h
  split at h
  · rename_i ht
    split at h
    · rename_i hs
      dsimp only at h
      split at h
      · cases h
      rename_i hm
      split at h
      · cases h
      · rename_i hr
        split at h
        · cases h
        rename_i hc
        split at h
        · cases h
        rename_i hl
        have hf : ∀ f, gone I O f = false → I.fn? f = O.fn? f ∧ ∀ g ∈ refs (Hooks.of I) I f, gone I O g = false := by
          intro f k
          by_cases hl : f < I.fns.size
          · exact fnFlaw_none (List.findSome?_eq_none_iff.mp h f (List.mem_range.mpr hl)) k
          · have a := fn_past (M := I) (Nat.le_of_not_lt hl)
            have b := fn_past (M := O) (hs ▸ Nat.le_of_not_lt hl)
            refine ⟨a.trans b.symm, fun g hg => ?_⟩
            unfold refs Module.body? at hg
            rw [a] at hg
            simp at hg
        refine ⟨ht, hs, fun f k => (hf f k).1, fun f g k hg => (hf f k).2 g hg, fun f hf => ?_, by simpa using hc, by simpa using hl, hm⟩
        obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hf
        have := List.find?_eq_none.mp (Option.map_eq_none_iff.mp hr) r hr'
        simpa using this
    · cases h
  · cases h

theorem Cut.refs_same {I O : Module} (C : Cut I O) {f : FnId} (k : gone I O f = false) (H : Hooks) : refs H O f = refs H I f := by
  unfold refs Module.body?
  rw [C.same f k, C.tab]

theorem Cut.body {I O : Module} (C : Cut I O) {f : FnId} (k : gone I O f = false) : O.body? f = I.body? f := by
  unfold Module.body?; rw [C.same f k]

theorem Cut.block {I O : Module} (C : Cut I O) {f : FnId} (k : gone I O f = false) (b : Bid) : O.block? f b = I.block? f b := by
  unfold Module.block?; rw [C.body k]

theorem Cut.head {I O : Module} (C : Cut I O) {f : FnId} (k : gone I O f = false) : O.head? f = I.head? f := by
  unfold Module.head?; rw [C.same f k]

end Ir.Drop
