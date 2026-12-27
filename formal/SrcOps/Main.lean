import IrText
import SrcOps.Extra
import SrcOps.Dump
open Ir Ir.Read Ir.Src

def showWhy : Why → String
  | .text l m => s!"text {l}: {m}"
  | .unsupported m => s!"unsupported: {m}"
  | _ => "other"

def Ir.Src.Place.show (p : Place) : String := s!"{String.fromUTF8! ⟨p.file.toArray⟩}:{p.line}:{p.col}"

def Ir.Src.Want.show : Want → String
  | .arith o s w => s!"{((repr o).pretty.splitOn ".").getLastD ""} {if s then "s" else "u"}{if w == .size then "size" else toString w.bits}"
  | .index => "index"
  | .range => "range"

def at? (p : Option Place) : String := (p.map Place.show).getD "no place"

def Ir.Src.Fault.show : Fault → String
  | .missing r => s!"missing {r.want.show} at {r.place.show}"
  | .extra w p => s!"extra {w.show} at {at? p}"
  | .stray k p => s!"stray {((repr k).pretty.splitOn ".").getLastD ""} at {at? p}"
  | .pick p => s!"pick at {at? p}"
  | .lanes p => s!"lanes at {at? p}"

def Ir.Src.Fault.kind : Fault → String
  | .missing r => s!"missing {match r.want with | .arith .. => "arith" | .index => "index" | .range => "range"}"
  | .extra _ _ => "extra" | .stray _ _ => "stray" | .pick _ => "pick" | .lanes _ => "lanes"

def tally (l : List (String × Nat)) (k : String) (n : Nat := 1) : List (String × Nat) :=
  if l.any (·.1 == k) then l.map fun p => if p.1 == k then (k, p.2 + n) else p else l ++ [(k, n)]

instance : Hashable Place := ⟨fun p => mixHash (hash p.line) (hash p.col)⟩

structure Loaded where
  dump : Dump
  names : Std.HashMap Nat (List UInt8)
  lines : Std.HashMap Nat Lines
  bytes : Std.HashMap Nat ByteArray
  decls : Std.HashMap Place Decl
  mod : Module

def sources (tree main : String) (package : Bool) (ps : List String) : List (String × String) :=
  let own := ((main.splitOn "/").getLastD main)
  let rest := fun (r : List String) => "/".intercalate r ++ ".stv"
  match ps with
  | [] => []
  | [p] => if package then ["lib.stv", "main.stv"].flatMap fun f =>
        (s!"src/{p}.stv", s!"{main}/src/{p}.stv") :: if p == own || p == "main" then [(s!"src/{f}", s!"{main}/src/{f}")] else [s!"../{p}", s!"../{p}/seq", p, s!"{p}/seq"].map fun q => (s!"{q}/src/{f}", s!"{main}/{q}/src/{f}")
      else [(own, main)]
  | p :: r =>
    let split := match p.splitOn "_" with
      | a :: b :: bs => [(s!"{p}/{rest r}", s!"{tree}/{a}/{"_".intercalate (b :: bs)}/{rest r}")]
      | _ => []
    let deps := if !package then [] else (s!"src/{rest ps}", s!"{main}/src/{rest ps}") :: [s!"../{p}", s!"../{p}/seq", p, s!"{p}/seq"].map fun q => (s!"{q}/src/{rest r}", s!"{main}/{q}/src/{rest r}")
    deps ++ [(s!"{p}/{rest r}", s!"{tree}/{p}/{rest r}")] ++ split

def load (tree main dir : String) : IO (Except String Loaded) := do
  let read := fun n => IO.FS.readFile s!"{dir}/{n}.txt"
  let strs := readStrings (← read "strings")
  let toks := readToks (← read "tokens")
  let items := readItems (← read "items")
  let nodes := readNodes (← read "ast")
  let (keys, types) := readTypes (← read "types")
  let sigs ← read "sigs"
  let modules := readModules strs sigs
  let D : Dump := ⟨toks, items, nodes, keys, types, modules, readConsts sigs (← read "names")⟩
  let package ← System.FilePath.isDir main
  let mut ls : Std.HashMap Nat Lines := ∅
  let mut bs : Std.HashMap Nat ByteArray := ∅
  let mut ns : Std.HashMap Nat (List UInt8) := ∅
  for (f, ps) in modules do
    for (name, p) in sources tree main package ps do
      if ← System.FilePath.pathExists p then
        let b ← IO.FS.readBinFile p
        bs := bs.insert f b
        ls := ls.insert f (Lines.of b)
        ns := ns.insert f name.toUTF8.toList
        break
  let mut ds : Std.HashMap Place Decl := ∅
  for d in D.decls do
    let f := (items.getD d.item default).file
    let some l := ls[f]? | continue
    let some n := ns[f]? | continue
    let (a, b) := l.at ((toks.getD f #[]).getD d.name default).off
    ds := ds.insert ⟨a, b, n⟩ d
  match texts [← IO.FS.readBinFile s!"{dir}/lir.txt"] with
  | .error w => return .error (showWhy w)
  | .ok [M] => return .ok ⟨D, ns, ls, bs, ds, M⟩
  | .ok _ => return .error "no text"

structure Source where
  made : Made := {}
  literal : List Place := []
  nodes : List (Place × Nat) := []

def Loaded.owner (L : Loaded) (h : Head) : Option (Decl × Option Nat) := do
  let (n, k) := match h.name.id with | [n, k] => (n, some k) | n :: _ => (n, none) | [] => (0, none)
  let g ← if k.isNone then some h else (L.mod.fns.findSome? fun f => f.bind fun f => if f.head.name.id == [n] then some f.head else none)
  let s ← g.site.bind (L.mod.tab.sites[·]?)
  let d ← L.decls[(⟨s.line, s.col, s.file⟩ : Place)]?
  return (d, k)

def word (b : ByteArray) (i : Nat) : String :=
  let r := (List.range 32).takeWhile fun k => isWord (at' b (i + k)) && at' b (i + k) != 46
  (String.fromUTF8? (b.extract i (i + r.length))).getD ""

def Loaded.source (L : Loaded) (h : Head) : Option Source := do
  let (d, k) ← L.owner h
  let f := (L.dump.items.getD d.item default).file
  let T := L.dump.toks.getD f #[]
  let l ← L.lines[f]?
  let n ← L.names[f]?
  let b := L.bytes.getD f ∅
  return (L.dump.needs (fun t => word b (T.getD t default).off) d k).foldl (fun s x =>
    let (r, c) := l.at (T.getD x.tok default).off
    let p : Place := ⟨r, c, n⟩
    let m := x.made L.mod.tab.types L.dump.keys h.gargs p
    { made := { hard := m.hard ++ s.made.hard, soft := m.soft ++ s.made.soft, unchecked := m.unchecked + s.made.unchecked,
                unknown := m.unknown.map (s!"{·} at {p.show}") ++ s.made.unknown },
      literal := (match x.raw with | .index true => [p] | _ => []) ++ s.literal,
      nodes := (p, x.node) :: s.nodes }) {}

def present (M : Module) (f : FnId) (m : Made) : List Src.Row :=
  let is := (insts ((M.body? f).getD #[])).filter fun i => (told M.tab.types i).isSome || picks i
  m.soft.foldl (fun kept r =>
    if (m.hard.count r + kept.count r) < (is.filter (answers M.tab r)).length then r :: kept else kept) []

def Loaded.gone (L : Loaded) (h : Head) (is : List Inst) (g : List (Place × Nat)) (r : Src.Row) : Bool := Id.run do
  let some (d, _) := L.owner h | return false
  let some n := (g.find? (·.1 == r.place)).map (·.2) | return false
  let some (a, b) := L.dump.arm d n | return false
  let f := (L.dump.items.getD d.item default).file
  let some l := L.lines[f]? | return false
  let T := L.dump.toks.getD f #[]
  let lo := l.at (T.getD a default).off
  let hi := l.at (T.getD (b - 1) default).off
  let le := fun (x y : Nat × Nat) => x.1 < y.1 || x.1 == y.1 && x.2 ≤ y.2
  return !is.any fun i => match place? L.mod.tab i with
    | some p => p.file == r.place.file && le lo (p.line, p.col) && le (p.line, p.col) hi
    | none => false

def Loaded.reason (L : Loaded) (h : Head) (is : List Inst) (s : Source) : Fault → String
  | .missing r =>
    if r.want == .index && is.any fun i => place? L.mod.tab i == some r.place && told L.mod.tab.types i == some .range then "index past a constant end"
    else if s.literal.contains r.place then "constant index without a test"
    else if L.gone h is s.nodes r then "arm without instructions"
    else (Fault.missing r).kind
  | .extra .range p => if s.nodes.any (some ·.1 == p) then "index past a constant end" else "extra"
  | e => e.kind

structure Count where
  good : Nat := 0
  bad : Nat := 0
  silent : Nat := 0
  hard : Nat := 0
  soft : Nat := 0
  untested : Nat := 0
  unchecked : Nat := 0
  lanes : Nat := 0
  kinds : List (String × Nat) := []
  wants : List (String × Nat) := []

def check (tree main dir : String) : IO UInt32 := do
  match ← load tree main dir with
  | .error w => IO.println s!"unread {main}: {w}"; return 2
  | .ok L =>
    let M := L.mod
    let mut c : Count := {}
    for f in [0:M.fns.size] do
      let some x := M.fn? f | continue
      let some bs := x.body | continue
      let is := insts bs
      c := { c with lanes := c.lanes + (is.filter fun i => lanes i.op).length }
      match L.source x.head with
      | none =>
        c := { c with silent := c.silent + 1 }
        IO.println s!"nosource {main}: {x.head.path} {(is.filter fun i => (told M.tab.types i).isSome).length}"
      | some s =>
        let there := present M f s.made
        let rs := s.made.hard ++ there
        c := { c with unchecked := c.unchecked + s.made.unchecked }
        if accepts M f rs && s.made.unknown.isEmpty then
          IO.println s!"accepted {main}: {x.head.path} {s.made.hard.length} {there.length}"
          c := { c with good := c.good + 1, hard := c.hard + s.made.hard.length, soft := c.soft + there.length,
                         untested := c.untested + ((s.made.soft.filter (·.want == .range)).length - (there.filter (·.want == .range)).length) }
          for r in rs do c := { c with wants := tally c.wants ((r.want.show.splitOn " ").headD "") }
        else
          c := { c with bad := c.bad + 1 }
          for e in faults M.tab bs rs do
            let k := L.reason x.head is s e
            c := { c with kinds := tally c.kinds k }
            IO.println s!"refused {main}: {x.head.path}: [{k}] {e.show}"
          for m in s.made.unknown do
            c := { c with kinds := tally c.kinds "unknown" }
            IO.println s!"refused {main}: {x.head.path}: [unknown] {m}"
    IO.println s!"total {main}: accepted {c.good} refused {c.bad} nosource {c.silent} hard {c.hard} soft {c.soft} constant-untested {c.untested} unchecked {c.unchecked} lanes {c.lanes} kinds {c.kinds} wants {c.wants}"
    return if c.bad == 0 then 0 else 1

def refusedBy (M : Module) (f : FnId) (s : Source) : List Fault :=
  faults M.tab ((M.body? f).getD #[]) (s.made.hard ++ present M f s.made)

def change (M : Module) (f : FnId) (b k : Nat) (i : Option Inst) : Module :=
  { M with fns := M.fns.modify f fun x => x.map fun x => { x with body := x.body.map fun bs => bs.modify b fun y =>
      { y with insts := match i with | some i => y.insts.set! k i | none => (y.insts.toList.eraseIdx k).toArray } } }

def neighbour (B : Tables) (n : Nat) : Option Nat :=
  let line := fun k => (B.sites[k]?).map fun s => (s.line, s.file)
  ((List.range 40).flatMap fun d => [n + d + 1, n - (d + 1)]).find? fun k => (line k).isSome && line k != line n

def otherWidth (T : Types) (t : Ty) : Option Ty :=
  match T.key t with
  | .int s w => (List.range T.keys.size).find? fun u => match T.key u with | .int s' w' => s == s' && w != w' && w'.bits > w.bits | _ => false
  | _ => none

def otherSign (T : Types) (t : Ty) : Option Ty :=
  match T.key t with
  | .int s w => (List.range T.keys.size).find? fun u => match T.key u with | .int s' w' => s != s' && w == w' | _ => false
  | _ => none

def planted (B : Tables) (i : Inst) : List (String × Option Inst) :=
  let gone := match i.op with
    | .arith .add => some { i with op := .total .addWrap, site := none }
    | .arith .sub => some { i with op := .total .subWrap, site := none }
    | .arith .mul => some { i with op := .total .mulWrap, site := none }
    | .arith .shl => some { i with op := .total .shlWrap, site := none }
    | .arith .shr => some { i with op := .total .shrWrap, site := none }
    | _ => none
  let kind := match i.op with
    | .arith .add => .arith .sub | .arith .sub => .arith .add | .arith .mul => .arith .add | .arith .div => .arith .rem
    | .arith .rem => .arith .div | .arith .shl => .arith .shr | .arith .shr => .arith .shl | .arith .neg => .arith .sub
    | .checkBounds => .panic .assert | _ => .panic .overflow
  let line := (i.site.bind (neighbour B)).map fun n => ("another line", some { i with site := some n })
  let retype := fun (what : String) (t : Option Ty) => (t.map fun u => (what, some { i with ty := some u, tys := i.tys.map fun _ => some u })).toList
  let types := match i.op, i.ty with
    | .arith _, some t => retype "wider type" (otherWidth B.types t) ++ retype "other sign" (otherSign B.types t)
    | _, _ => []
  [("check left out", gone), ("another kind", some { i with op := kind })] ++ line.toList ++ types

def plant (step : Nat) (tree main dir : String) : IO UInt32 := do
  match ← load tree main dir with
  | .error w => IO.println s!"unread {main}: {w}"; return 2
  | .ok L =>
    let M := L.mod
    let mut n := 0
    let mut made : List (String × Nat) := []
    let mut through : List (String × Nat) := []
    for f in [0:M.fns.size] do
      let some x := M.fn? f | continue
      let some s := L.source x.head | continue
      unless (refusedBy M f s).isEmpty do continue
      for (y, b) in (x.body.getD #[]).toList.zipIdx do
        for (i, k) in y.insts.toList.zipIdx do
          if (told M.tab.types i).isNone then continue
          for (what, j) in planted M.tab i do
            n := n + 1
            if n % step != 0 then continue
            made := tally made what
            let N := change M f b k j
            if (refusedBy N f s).isEmpty then
              through := tally through what
              IO.println s!"through {main}: {x.head.path}: {what}: {((told M.tab.types i).map (·.show)).getD ""} at {at? (place? M.tab i)}"
    IO.println s!"planted {main}: {made} accepted {through}"
    return 0

def main : List String → IO UInt32
  | ["check", tree, main, dir] => check tree main dir
  | ["plant", step, tree, main, dir] => plant (max 1 step.toNat!) tree main dir
  | _ => do IO.eprintln "srcops check TREE MAIN DUMPDIR | plant STEP TREE MAIN DUMPDIR"; return 2
