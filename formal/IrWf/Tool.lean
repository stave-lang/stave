import IrText.Face
import IrKit.Spoil
import IrWf.Pair
set_option autoImplicit false

namespace Ir.Tool

open Face

structure Asked where
  only : Option String := none
  part : Nat × Nat := (0, 1)
  on : List String := []
  nums : List (String × Nat) := []
  args : List String := []

def Asked.num (a : Asked) (k : String) : Option Nat := a.nums.lookup k
def Asked.has (a : Asked) (k : String) : Bool := a.on.contains k
def Asked.whole (a : Asked) : Bool := a.only.isNone && a.part.2 == 1

structure Tool where
  name : String
  stage : Stage
  before : List Level := [.lowered, .checked, .opt]
  after : List Level := [.lowered, .checked, .opt]
  files : String × String
  check : Asked → Check := fun _ => stage.check
  rests : Asked → Option Stage := fun _ => none
  lost : Option (String × (Module → FnId → Nat)) := none
  idle : Bool := false
  faults : Asked → Module → FnId → Types → Array Block → List Spoil.Mut := fun _ _ _ T bs => Spoil.muts T bs
  switches : List String := []
  numbers : List String := []
  apart : List (String × String) := []
  more : List String := []

def ask (switches numbers : List String) : List String → Except String Asked
  | [] => .ok {}
  | "--only" :: p :: l => (ask switches numbers l).map fun a => { a with only := some p }
  | "--part" :: k :: n :: l => match k.toNat?, n.toNat? with
    | some k, some n => if k < n then (ask switches numbers l).map fun a => { a with part := (k, n) } else .error "--part wants K below N"
    | _, _ => .error "--part wants two numbers"
  | [w] => if w.startsWith "--" && !switches.contains w then .error s!"{w} is no flag, or its value is missing" else
      .ok (if w.startsWith "--" then { on := [w] } else { args := [w] })
  | w :: v :: l =>
    if switches.contains w then (ask switches numbers (v :: l)).map fun a => { a with on := w :: a.on }
    else if numbers.contains w then match v.toNat? with
      | some n => (ask switches numbers l).map fun a => { a with nums := (w, n) :: a.nums }
      | none => .error s!"{w} wants a number"
    else if w.startsWith "--" then .error s!"unknown flag {w}"
    else (ask switches numbers (v :: l)).map fun a => { a with args := w :: a.args }

def Asked.wants (a : Asked) (M : Module) (f : FnId) : Bool :=
  f % a.part.2 == a.part.1 && a.only.all fun p => p == pathOf M f || p == fnFace M f

abbrev Counts := Std.TreeMap String Nat

def Counts.add (c : Counts) (k : String) : Counts := c.insert k (c.getD k 0 + 1)
def Counts.sum (c : Counts) : Nat := c.foldl (fun n _ k => n + k) 0
def Counts.show (c : Counts) : String := toString ((c.toList.mergeSort fun p q => p.2 ≥ q.2).map fun p => s!"{p.2} {p.1}")

def oneLine (s : String) : String := (s.replace "\n" " ").replace "\t" " "

def noPlace (w : String) : Bool :=
  let ds := fun (l : List Char) => !l.isEmpty && l.all (·.isDigit)
  match w.toList with
  | 'f' :: l => !ds l
  | 'b' :: l => !((String.ofList l).splitOn ".").all fun p => ds p.toList
  | _ => true

def sortOf (w : Why) : String :=
  let m := match w with
    | .search _ m | .differs _ _ m | .unsupported m => " " ++ " ".intercalate ((((m.splitOn ";").headD "").splitOn " ").filter noPlace)
    | _ => ""
  kindOf w ++ m

def level : Level → String | .lowered => "lowered" | .checked => "checked" | .opt => "opt"

def fileOf (files : List String) (w : Why) : String :=
  let m := match w with | .text _ m | .unsupported m => m | _ => ""
  (files.zipIdx.find? fun (_, k) => m.startsWith s!"text {k}:" || (m.splitOn s!"(text {k}, line").length > 1).elim
    (" ".intercalate files) (·.1)

def withPair (t : Tool) (x y : String) (go : Module → Module → IO UInt32) : IO UInt32 := do
  match Read.texts (← [x, y].mapM fun (f : String) => IO.FS.readBinFile f) with
  | .error w => IO.println s!"stopped {fileOf [x, y] w}: {kindOf w}: {oneLine (saying ⟨⟨"", false, ⟨#[], #[], #[]⟩, [], #[], #[], #[], none, none, none⟩, .opt, #[]⟩ w)}"; return 2
  | .ok [A, B] =>
    if !t.before.contains A.level || !t.after.contains B.level then
      IO.println s!"stopped {y}: texts of the levels {level A.level} and {level B.level}, wanted {(t.before.map level)} and {(t.after.map level)}"
      return 2
    let wells := [(x, A), (y, B)].map fun (n, M) => (n, M, Task.spawn fun _ => Wf.check M)
    for (n, M, r) in wells do
      if let .error w := r.get then
        IO.println s!"stopped {n}: not well formed: {oneLine (saying M w)}"
        return 2
    go A B
  | .ok _ => IO.println s!"stopped {y}: not two texts"; return 2

def pair (t : Tool) (a : Asked) (name : String) (A B : Module) : IO UInt32 := do
  let out ← IO.getStdout
  let slow := (a.num "--slow").getD 0
  let mut same := 0
  let mut ok := 0
  let mut lost := 0
  let mut bad : Counts := ∅
  let mut under : Counts := ∅
  let t0 ← IO.monoMsNow
  for f in [0:max A.fns.size B.fns.size] do
    let M := if (B.fn? f).isSome then B else A
    if !a.wants M f then continue
    let u ← IO.monoMsNow
    match Pair.look (t.check a) A B f with
    | .absent => continue
    | .same => same := same + 1
    | .fits =>
      ok := ok + 1
      lost := lost + (t.lost.elim 0 fun l => l.2 A f - l.2 B f)
      if let some s := t.rests a then
        let names := (s.given A B f).map (·.name)
        unless names.isEmpty do
          under := under.add (", ".intercalate names)
          if !a.has "--quiet" then out.putStrLn s!"under {", ".intercalate names}: {fnFace M f}"
    | .refused w =>
      bad := bad.add (sortOf w)
      if !a.has "--quiet" then out.putStrLn s!"refused {fnFace M f}: {kindOf w}: {oneLine (saying M w)}"
    let v ← IO.monoMsNow
    if slow > 0 && v - u ≥ slow then
      let size := ((B.body? f).getD #[]).foldl (fun n b => n + b.insts.size + 1) 0
      out.putStrLn s!"slow {fnFace M f}: {size} instructions, {v - u} ms"
      out.flush
  let gone := t.lost.elim "" fun l => s!" without {lost} {l.1}"
  let gone := under.foldl (fun s k n => s ++ s!", {n} of them under {k}") gone
  let part := if a.whole then "" else " (a selection of its functions)"
  out.putStrLn s!"{name}{part}: {same} unchanged, {ok} accepted{gone}, {bad.sum} refused {bad.show}, {(← IO.monoMsNow) - t0} ms"
  if same + ok + bad.sum == 0 then
    out.putStrLn s!"stopped {name}: no function was compared"
    return 2
  return if bad.sum == 0 then 0 else 1

def lineAt (M : Module) (bs : Array Block) (place : String) : String :=
  let site := fun s => s!"!{s}"
  match (place.splitOn ".").map String.toNat? with
  | [some b, some p] => ((bs[b]?).bind (·.insts[p]?)).elim "gone" (instFace M site)
  | some b :: _ => (bs[b]?).elim "gone" fun b => termFace M b.term
  | _ => "?"

def illFormed (M : Module) (ranks : Array Nat) (f : FnId) : Bool :=
  (M.fn? f).any fun x => (x.flaw M).isSome || (Wf.fn M ranks x).toOption.isNone

def plant (t : Tool) (a : Asked) (step : Nat) (A B : Module) : IO UInt32 := do
  let mut all : Counts := ∅
  let mut through : Counts := ∅
  let mut n := 0
  let mut ill := 0
  let mut fns := 0
  let ranks := Wf.ranks B.tab.types
  let chk := t.check a
  for f in [0:B.fns.size] do
    let some bs := B.body? f | continue
    if !a.wants B f then continue
    match Pair.look chk A B f with
    | .fits => pure ()
    | .same => unless t.idle && (chk A B f).toOption.isSome do continue
    | _ => continue
    fns := fns + 1
    for m in t.faults a A f B.tab.types bs do
      n := n + 1
      if n % step != 0 then continue
      all := all.add m.kind
      let C := Spoil.withBody B f m.bs
      if (chk A C f).toOption.isSome then
        if illFormed C ranks f then ill := ill + 1 else
          through := through.add m.kind
          if !a.has "--quiet" then
            IO.println (oneLine s!"accepted {m.kind} at b{m.place} of {fnFace B f}: {lineAt B bs m.place} ==> {lineAt B m.bs m.place}")
  let some := if all.sum == 0 then "stopped: " else ""
  IO.println s!"{some}{fns} functions, {all.sum} planted {all.show}, {all.sum - ill - through.sum} refused, {ill} more ill-formed, {through.sum} accepted {through.show}"
  return if all.sum == 0 then 2 else 0

def dirs (t : Tool) (a : Asked) : List String → IO UInt32
  | [] => return 0
  | d :: ds => do
    let x := s!"{d}/{t.files.1}.txt"
    let y := s!"{d}/{t.files.2}.txt"
    let r ← if (← System.FilePath.pathExists x) && (← System.FilePath.pathExists y) then withPair t x y (pair t a d)
      else do IO.println s!"stopped {d}: no texts"; pure 2
    return max r (← dirs t a ds)

def Tool.usage (t : Tool) : String :=
  let flags := " ".intercalate ((t.switches.map fun s => s!"[{s}]") ++ (t.numbers.map fun s => s!"[{s} N]"))
  "\n".intercalate ([s!"{t.name} pair {flags} [--only FN] [--part K N] {t.files.1} {t.files.2}", s!"{t.name} dirs {flags} DIR..",
    s!"{t.name} plant {flags} [--only FN] [--part K N] STEP {t.files.1} {t.files.2}"] ++ t.more)

def Tool.run (t : Tool) (args : List String) (other : Asked → Option (IO UInt32) := fun _ => none) : IO UInt32 := do
  match ask ("--quiet" :: t.switches) ("--slow" :: t.numbers) args with
  | .error m => IO.eprintln s!"{t.name}: {m}"; return 2
  | .ok a =>
    if let some (x, y) := t.apart.find? fun (x, y) => (a.has x || (a.num x).isSome) && (a.has y || (a.num y).isSome) then
      IO.eprintln s!"{t.name}: {x} and {y} do not go together"
      return 2
    if let some go := other a then return ← go
    match a.args with
    | ["pair", x, y] => withPair t x y (pair t a y)
    | "dirs" :: d :: ds => dirs t a (d :: ds)
    | ["plant", n, x, y] => match n.toNat? with
      | some n => withPair t x y (plant t a (max 1 n))
      | none => IO.eprintln s!"{t.name}: plant wants a number"; return 2
    | _ => IO.eprintln t.usage; return 2

end Ir.Tool
