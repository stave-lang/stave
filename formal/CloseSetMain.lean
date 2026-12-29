import Leaf.CloseSetX64
import Leaf.CloseSetA64
import Std.Data.HashMap
import IrText.Texts

set_option autoImplicit false

namespace CloseSetMain

open Ir (Module FnId Ask)
open Leaf.CloseSet

structure Args where
  irPath : String := ""
  codePath : String := ""
  base : BitVec 64 := 0#64
  hasBase : Bool := false
  mapPath : String := ""
  trapTablePath : Option String := none
  handler : Option (BitVec 64) := none
  stubsPath : Option String := none
  recordsPath : Option String := none
  names : List String := []
  extra : List String := []
  asks : List String := []
  bare : Bool := false
  rows : Bool := false
  maxSteps : Nat := 1024

private def parseArgs : List String → Args → Except String Args
  | [], a => .ok a
  | "--ir" :: p :: rest, a => parseArgs rest { a with irPath := p }
  | "--code" :: p :: rest, a => parseArgs rest { a with codePath := p }
  | "--base" :: s :: rest, a =>
    match A64Leaf.parseHexBv64 s with
    | some bv => parseArgs rest { a with base := bv, hasBase := true }
    | none => .error s!"bad --base hex: {s}"
  | "--map" :: p :: rest, a => parseArgs rest { a with mapPath := p }
  | "--trap-table" :: p :: rest, a => parseArgs rest { a with trapTablePath := some p }
  | "--linked" :: s :: rest, a =>
    match A64Leaf.parseHexBv64 s with
    | some bv => parseArgs rest { a with handler := some bv }
    | none => .error s!"bad --linked hex: {s}"
  | "--records" :: p :: rest, a => parseArgs rest { a with recordsPath := some p }
  | "--fn" :: s :: rest, a => parseArgs rest { a with names := s :: a.names }
  | "--also" :: s :: rest, a => parseArgs rest { a with extra := s :: a.extra }
  | "--ask" :: s :: rest, a => parseArgs rest { a with asks := s :: a.asks }
  | "--bare" :: rest, a => parseArgs rest { a with bare := true }
  | "--rows" :: rest, a => parseArgs rest { a with rows := true }
  | "--max-steps" :: s :: rest, a =>
    match A64Leaf.parseDecNat s with
    | some n => parseArgs rest { a with maxSteps := n }
    | none => .error s!"bad --max-steps: {s}"
  | "--stubs" :: p :: rest, a => parseArgs rest { a with stubsPath := some p }
  | tok :: _, _ => .error s!"unknown argument: {tok}"

private def parseTrapTable (txt : String) : Except String Traps := do
  let mut out : Traps := {}
  for rawLine in txt.splitOn "\n" do
    match (rawLine.trimAscii.toString.splitOn " ").filter (fun s => !s.isEmpty) with
    | [] => pure ()
    | ["handler", hTok] =>
      match A64Leaf.parseHexBv64 hTok with
      | some bv => out := { out with handler := some bv }
      | none => .error s!"bad handler pc: {hTok}"
    | "stub" :: pcTok :: kTok :: site =>
      match A64Leaf.parseHexBv64 pcTok, A64Leaf.parseTrapKind kTok, site with
      | some pc, some k, [] => out := { out with entries := (pc, k, none) :: out.entries }
      | some pc, some k, [sTok] =>
        match A64Leaf.parseDecNat sTok with
        | some s => out := { out with entries := (pc, k, some s) :: out.entries }
        | none => .error s!"bad stub line: {rawLine}"
      | _, _, _ => .error s!"bad stub line: {rawLine}"
    | _ => .error s!"unknown trap table line: {rawLine}"
  pure out

private def showWhy : Ir.Why → String
  | .text l m => s!"line {l}: {m}"
  | .unsupported m => s!"unsupported: {m}"
  | _ => "reader error"

private def symbolOf (h : Ir.Head) : String :=
  h.path ++ "@" ++ ".".intercalate (h.name.id.map toString) ++ (if h.name.unchecked then ".u" else "")

private def wrongName? (M : Module) (fns : List A64Leaf.FnHint) : Option String :=
  fns.findSome? fun h =>
    match M.head? h.fnId with
    | none => some s!"the map has @{h.fnId} {h.sym}, the IR has no such function"
    | some hd =>
      if h.sym == hd.path || h.sym == symbolOf hd then none
      else some s!"@{h.fnId} is {h.sym} in the map and {hd.path} in the IR"

private def oneLine (s : String) : String :=
  " ".intercalate ((s.splitOn "\n").map fun l => l.trimAscii.toString)

structure Machine where
  name : String
  target : String
  hint : A64Leaf.FnHint → A64Leaf.FnHint
  accept : Linked → FnId → Except String Item
  usable : Linked → FnId → Bool
  item : Linked → FnId → Item
  answerable : Ask → Bool

private def x64 : Machine where
  name := "x64"
  target := "x86_64"
  hint h := { h with relocs := [] }
  accept I f := match Leaf.CloseX.accept I f with
    | .ok i => .ok i
    | .error e => .error s!"{e.tag} {oneLine (toString (repr e))}"
  usable _ _ := true
  item I f := Leaf.CloseX.itemOf I f
  answerable := Leaf.X.answerable

private def a64 : Machine where
  name := "a64"
  target := "aarch64"
  hint h := { h with relocs := [], entryOff := if h.frameless then 0 else h.entryOff }
  accept I f := match Leaf.CloseA.accept I f with
    | .ok i => .ok i
    | .error e => .error s!"{e.tag} {oneLine (toString (repr e))}"
  usable := Leaf.CloseA.usable
  item I f := Leaf.CloseA.itemOf I f
  answerable := Leaf.A.answerable

abbrev Hints := Std.HashMap Nat A64Leaf.FnHint

private def label (hints : Hints) (f : FnId) : String :=
  match hints[f]? with
  | some h => h.sym
  | none => s!"@{f}"

private def setsThread (M : Module) (f : FnId) : Bool :=
  (M.body? f).any fun bs => bs.any fun b => b.insts.any fun i => i.op == .setThreadBlock

private def asksOf (M : Module) (f : FnId) : List Ask :=
  match M.body? f with
  | none => [.extern f]
  | some bs => (bs.toList.flatMap fun b => b.insts.toList.filterMap fun i => match i.op with
    | .sys o => some (Ask.sys o)
    | _ => none).eraseDups

private def goesTo (M : Module) (f : FnId) : List FnId :=
  match M.body? f with
  | none => []
  | some bs => bs.toList.flatMap fun b => b.insts.toList.filterMap Leaf.Split.calls

private def opaqueCall (M : Module) (f : FnId) : Bool :=
  (M.body? f).any fun bs => bs.any fun b => b.insts.any fun i => match i.op with
    | .callInd | .cpuInit | .callOnStack => true
    | _ => false

private def reach (next : FnId → List FnId) (fuel : Nat) (f : FnId) : List FnId := Id.run do
  let mut seen : Std.HashSet FnId := {f}
  let mut todo := [f]
  let mut out := []
  for _ in [0:fuel] do
    match todo with
    | [] => break
    | g :: rest =>
      todo := rest
      out := g :: out
      for h in next g do
        unless seen.contains h do
          seen := seen.insert h
          todo := h :: todo
  return out.reverse

private def askName : Ask → String
  | .sys o => (((toString (repr o)).splitOn ".").getLast?).getD ""
  | .extern _ => "extern"

private def share (n total : Nat) : String :=
  let t := if total = 0 then 0 else (n * 1000 + total / 2) / total
  s!"{t / 10}.{t % 10} %"

private def acceptedIds (txt : String) : List FnId :=
  (txt.splitOn "\n").filterMap fun line =>
    match line.splitOn "\t" with
    | id :: _ :: _ :: _ :: "accept" :: _ => A64Leaf.parseDecNat id
    | _ => none

def run (m : Machine) (argv : List String) : IO UInt32 := do
  let args ← match parseArgs argv {} with
    | .ok a => pure a
    | .error e =>
      IO.eprintln s!"error: {e}"
      return 2
  if args.irPath.isEmpty || args.codePath.isEmpty || args.mapPath.isEmpty || !args.hasBase then
    IO.eprintln "usage: closeset x64|a64 --ir TEXT --code BIN --base HEX --map MAP [--linked HANDLER_HEX | --trap-table TBL] [--stubs FILE] [--records TSV | --fn NAME ...] [--bare] [--also NAME ...] [--ask NAME ...] [--rows] [--max-steps N]"
    return 2
  let M ← match Ir.Read.texts [← IO.FS.readBinFile args.irPath] with
    | .ok [m] => pure m
    | .ok _ =>
      IO.eprintln "error: expected single IR module"
      return 2
    | .error w =>
      IO.eprintln s!"error: the IR text is refused: {showWhy w}"
      return 2
  let bytes ← IO.FS.readBinFile args.codePath
  let mf ← match A64Leaf.parseMap (← IO.FS.readBinFile args.mapPath) with
    | .ok mf => pure mf
    | .error e =>
      IO.eprintln s!"error: bad map file: {e}"
      return 2
  if !mf.target.startsWith m.target then
    IO.eprintln s!"error: the map is for {mf.target}"
    return 2
  if A64Leaf.inX28 mf.target != A64Leaf.inX28 M.tab.target then
    IO.eprintln s!"error: the map is for {mf.target}, the IR for {M.tab.target}"
    return 2
  let stubs ← match args.stubsPath with
    | none => pure []
    | some p => match A64Leaf.Mac.parseStubs (← IO.FS.readFile p) with
      | .ok l => pure l
      | .error e =>
        IO.eprintln s!"error: bad stub table: {e}"
        return 2
  if let some e := A64Leaf.Mac.tableFault M ⟨args.base, bytes⟩ stubs then
    IO.eprintln s!"error: bad stub table: {e}"
    return 2
  let doors := Leaf.A.doorsOf M stubs
  let stubOf (f : FnId) : Option A64Leaf.Mac.Stub := (doors.door f).bind fun d => stubs.find? (·.addr == d.1)
  let cGiven (s : A64Leaf.Mac.Stub) : Bool :=
    args.extra.contains s.name || (!args.bare && s.library == libSystemPath && libSystem.contains s.name)
  let answers (o : Ask) : Bool := m.answerable o || (match o with | .extern f => (stubOf f).isSome | .sys _ => false)
  let text : A64Leaf.Code := ⟨args.base, bytes⟩
  if A64Leaf.inX28 mf.target then
    let syms : Std.HashSet String := .ofList (mf.fns.map (·.sym))
    let outside : Std.HashSet String := .ofList (A64Leaf.Mac.cNames M)
    for h in mf.fns do
      if let some e := A64Leaf.Mac.codeFault M h.fnId text (slice text h) syms.contains outside.contains stubs h.relocs then
        IO.eprintln s!"error: {h.sym}: {e}"
        return 2
  if let some e := wrongName? M mf.fns then
    IO.eprintln s!"error: map of another program: {e}"
    return 2
  let table ← match args.trapTablePath with
    | none => pure {}
    | some p => match parseTrapTable (← IO.FS.readFile p) with
      | .ok t => pure t
      | .error e =>
        IO.eprintln s!"error: bad trap table: {e}"
        return 2
  let traps : Traps := if args.handler.isSome then { table with handler := args.handler } else table
  let hints : Hints := mf.fns.foldl (fun t h => if t.contains h.fnId then t else t.insert h.fnId (m.hint h)) ∅
  let ids : Std.HashMap String FnId := mf.fns.foldl (fun t h => if t.contains h.sym then t else t.insert h.sym h.fnId) ∅
  let I ← match Linked.make M ⟨args.base, bytes⟩ (fun f => hints[f]?) { maxBlockSteps := args.maxSteps } traps with
    | .ok I => pure I
    | .error e =>
      IO.eprintln s!"error: {e}"
      return 2
  let find (s : String) : IO FnId := match ids[s]? with
    | some f => pure f
    | none => throw (IO.userError s!"no function {s} in the map")
  let bytesOf (fs : List FnId) : Nat := (fs.map fun f => ((hints[f]?).map (·.size)).getD 0).sum
  let every := mf.fns.map (·.fnId)
  let all := every.length
  let allBytes := bytesOf every
  let names ← match args.recordsPath with
    | some p => pure (acceptedIds (← IO.FS.readFile p))
    | none => if args.names.isEmpty then pure every else args.names.reverse.mapM find
  let listed := (if args.bare then [] else runtime) ++ args.extra.reverse
  let known := listed.filterMap fun s => ids[s]?
  let gs := known.filter (m.usable I)
  let tried := acceptAll (m.accept I) names
  let rows := rowsOf tried
  let line (what : String) (fs : List FnId) : String :=
    s!"{what} {fs.length} {share fs.length all} bytes {bytesOf fs} {share (bytesOf fs) allBytes}"
  let none := closeOf [] rows
  let set := closeOf gs rows
  IO.println s!"machine {m.name}"
  IO.println s!"module well formed {I.whole}"
  IO.println s!"trap table entries {traps.entries.length} without an unnamed overflow {traps.named}"
  IO.println s!"reachable {all} bytes {allBytes}"
  IO.println s!"tried {names.length}"
  IO.println (line "accepted alone" (rows.map (·.1)))
  IO.println (line "closed, nothing given" (none.rows.map (·.1)))
  IO.println (line "closed above the list" (set.rows.map (·.1)))
  IO.println s!"closed above the list, with calls {(set.rows.filter fun r => !r.2.calls.isEmpty).length}"
  IO.println s!"given {set.asked.length}"
  for g in set.asked do
    let i := m.item I g
    IO.println s!"given {label hints g} size={i.size} own={i.own}"
  let tameless (h : FnId) : Option String :=
    if !A64Leaf.inX28 mf.target || (M.body? h).isNone then .none
    else match hints[h]? with
      | .none => some "which has no code in the map"
      | some x => if (slice text x).size == 0 then some "whose range in the map does not fit the code" else match A64Leaf.Mac.faults (slice text x) with
        | [] => .none
        | (pc, s) :: more => some s!"where the instruction at {A64Leaf.Mac.shown pc} {s}{if more.isEmpty then "" else s!", and {more.length} more"}"
  let mut silent : List FnId := []
  for g in set.asked do
    let under := reach (goesTo M) (M.fns.size + 1) g
    let found := under.flatMap fun h => ((asksOf M h).filter fun o => !answers o).map fun o => (h, o)
    let unlisted := under.filterMap fun h => (stubOf h).bind fun s => if cGiven s then .none else some (h, s)
    let wild := under.filterMap fun h => (tameless h).map fun s => (h, s)
    unless found.isEmpty && unlisted.isEmpty && wild.isEmpty do
      silent := g :: silent
      for (h, s) in wild do
        IO.println s!"needs a premise: {label hints g} reaches {label hints h}, {s}"
      for (h, s) in unlisted do
        let fs := (under.filter fun f => (goesTo M f).contains h).map (label hints)
        IO.println s!"needs a premise: {label hints g} reaches the C function {s.name} of {s.library}, which is not in the list, from {", ".intercalate (fs.take 6)}{if fs.length > 6 then ", .." else ""}"
      for o in (found.map (·.2)).eraseDups do
        let fs := (found.filter fun p => p.2 == o).map fun p => label hints p.1
        IO.println s!"needs a premise: {label hints g} reaches {askName o} in {fs.length} functions, where no kernel may answer: {", ".intercalate (fs.take 6)}{if fs.length > 6 then ", .." else ""}"
    if under.any (opaqueCall M) then IO.println s!"{label hints g} reaches a call whose target is not followed"
  let outside := ((set.asked.flatMap fun g => (reach (goesTo M) (M.fns.size + 1) g).filter fun h => (M.body? h).isNone).eraseDups).filterMap fun h =>
    (stubOf h).bind fun s => if cGiven s then some (s, ((M.head? h).map (·.params.length)).getD 0) else .none
  if A64Leaf.inX28 mf.target then
    IO.println s!"C functions under the given ones {outside.length}"
    for (s, n) in outside do
      IO.println s!"given C function {s.name} stub {A64Leaf.Mac.shown s.addr} named parameters {n} library {s.library}"
  let table : Std.HashMap FnId (List FnId) := .ofList (set.rows.map fun r => (r.1, r.2.calls))
  let over := (set.rows.map (·.1)).map fun f => (reach (fun g => (table[g]?).getD []) (all + 1) f).filter set.asked.contains
  for g in set.asked do
    IO.println s!"above {label hints g}: {(over.filter (·.contains g)).length}"
  IO.println s!"above a function that needs such a premise {(over.filter fun gs => gs.any silent.contains).length}"
  for s in listed do
    match ids[s]? with
    | .none =>
      if !stubs.any (·.name == s) then IO.println s!"listed {s}: not in the program"
      else if !outside.any (·.1.name == s) then IO.println s!"listed {s}: a C function that no given function reaches"
    | some f =>
      if !m.usable I f then IO.println s!"listed {s}: may return and does not begin with its frame record, not used"
      else if set.rows.any (·.1 == f) then IO.println s!"listed {s}: proved, not given"
      else if !set.asked.contains f then IO.println s!"listed {s}: no function of the set reaches it"
  let inSet : Std.HashSet FnId := .ofList (rows.map (·.1) ++ gs)
  let wanted : Std.HashSet FnId := .ofList ((rows.flatMap fun r => r.2.calls).filter fun g => !inSet.contains g)
  let asks := if args.asks.isEmpty then
      every.filter fun f => wanted.contains f && ((label hints f).startsWith "std.slice." || setsThread M f)
    else args.asks.reverse.filterMap fun s => ids[s]?
  for s in args.asks.reverse do
    if (ids[s]?).isNone then IO.println s!"ask {s}: not in the program"
  let added (l : List FnId) : String :=
    let more := (closeOf (l ++ gs) rows).rows.map (·.1)
    s!"+{more.length - set.rows.length} functions +{bytesOf more - bytesOf (set.rows.map (·.1))} bytes"
  for f in asks do
    if !m.usable I f then IO.println s!"ask {label hints f}: may return and does not begin with its frame record"
    else IO.println s!"ask {label hints f}: {added [f]}"
  if asks.length > 1 then IO.println s!"ask all {asks.length}: {added (asks.filter (m.usable I))}"
  if args.rows then
    let inside : Std.HashSet FnId := .ofList (set.rows.map (·.1))
    let alone : Std.HashSet FnId := .ofList (none.rows.map (·.1))
    for p in tried do
      match p.2 with
      | .error e => IO.println s!"refuse {label hints p.1} {e}"
      | .ok i =>
        let state := if alone.contains p.1 then "closed" else if inside.contains p.1 then "closed-above" else "open"
        let calls := if i.calls.isEmpty then "-" else ",".intercalate (i.calls.map (label hints))
        IO.println s!"{state} {label hints p.1} calls={calls} size={i.size} own={i.own} by={if i.kind = .leaf then "leaf" else "calls"}"
  return 0

end CloseSetMain

def main : List String → IO UInt32
  | "x64" :: rest => CloseSetMain.run CloseSetMain.x64 rest
  | "a64" :: rest => CloseSetMain.run CloseSetMain.a64 rest
  | _ => do
    IO.eprintln "usage: closeset x64|a64 ..."
    return 2
