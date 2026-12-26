import IrGate
open Ir Ir.Gate Ir.Face

structure Asked where
  name : String := ""
  part : Nat × Nat := (0, 1)
  quiet : Bool := false
  only : String := ""
  args : List String := []

def ask : List String → Except String Asked
  | "--name" :: n :: l => (ask l).map fun a => { a with name := n }
  | "--only" :: n :: l => (ask l).map fun a => { a with only := n }
  | "--quiet" :: l => (ask l).map fun a => { a with quiet := true }
  | "--part" :: k :: n :: l => match k.toNat?, n.toNat? with
    | some k, some n => if k < n then (ask l).map fun a => { a with part := (k, n) } else .error "--part wants K below N"
    | _, _ => .error "--part wants two numbers"
  | a :: l => if a.startsWith "--" then .error s!"unknown flag {a}" else (ask l).map fun r => { r with args := a :: r.args }
  | [] => .ok {}

def texts (files : List String) : IO (List ByteArray) := files.mapM fun (f : String) => IO.FS.readBinFile f

def oneLine (s : String) : String := (s.replace "\n" " ").replace "\t" " "

def fitsUnrefused (ss : List Stage) (x : Found) (r : Refusal) : Bool :=
  match ss[r.stage]?, x.read[r.stage]?, x.read[r.stage + 1]? with
  | some s, some A, some B => x.report.refused.any (·.stage < r.stage) && (s.check A B r.fn).toOption.isSome
  | _, _, _ => false

def beyond (ss : List Stage) (x : Found) (r : Refusal) : List (Nat × Pair.Look) :=
  ((ss.zip (x.read.zip (x.read.drop 1))).zipIdx.drop (r.stage + 1)).map fun ((s, A, B), k) => (k, Pair.look s.check A B r.fn)

def named (A B : Module) (f : FnId) : String := if (B.fn? f).isSome then fnFace B f else fnFace A f

def levels (ss : List Stage) (Ms : List Module) : Option String :=
  (ss.zip (Ms.zip (Ms.drop 1))).findSome? fun (s, A, B) =>
    let want := if s.name == "elide" then (some Level.lowered, Level.checked) else (if s.name == "calls" then some .checked else none, .opt)
    if want.1.all (· == A.level) && want.2 == B.level then none
    else some s!"the step {s.name} has a text of another level before or after it"

def report (a : Asked) (plain rs : List Stage) (files : List String) : IO UInt32 := do
  let name := if a.name == "" then files.headD "" else a.name
  if files.length != plain.length + 1 then
    IO.eprintln s!"irproof: {plain.length + 1} texts are needed, {files.length} are given"
    return 2
  let ts ← texts files
  let t0 ← IO.monoMsNow
  let stopped := fun (w : Why) => do
    IO.println s!"stopped\t{name}\t{kindOf w}\t{oneLine (saying nothing w)}"
    return (2 : UInt32)
  match Read.texts ts with
  | .error w =>
    if kindOf w == "unsupported" then
      IO.println s!"refused\t{name}\tall of {(name.splitOn " ").headD ""}\treader\tunsupported\tnone\t{oneLine (saying nothing w)}"
      return 3
    stopped w
  | .ok Ms => match widened wellCheck plain rs Ms (plain.length + 1) [] with
  | .error w => stopped w
  | .ok (on, x) =>
    let ss := mixed on 0 plain rs
    let step := fun (k : Nat) => ((plain[k]?).map (·.name)).getD "?"
    if let some w := levels plain x.read then
      IO.println s!"stopped\t{name}\ttext\t{w}"
      return 2
    let pairs := x.pairs
    let pair := fun (r : Refusal) => pairs[r.stage]?.getD (nothing, nothing)
    let marks := x.report.refused.map fun r => Task.spawn fun _ =>
      let near := if step r.stage == "elide" then around (pair r).2 r.fn else []
      (mark (pair r).1 (pair r).2 (r.fn :: near), fitsUnrefused ss x r)
    let far := x.report.refused.map fun r => (r.fn, Task.spawn fun _ => beyond ss x r)
    let row := fun (A B : Module) (f : FnId) (k : Nat) (kind mark said : String) =>
      IO.println s!"refused\t{name}\t{named A B f}\t{step k}\t{kind}\t{mark}\t{oneLine said}"
    for (r, m) in x.report.refused.zip marks do
      let (A, B) := pair r
      let (kind, said) := if m.get.2 then ("callee", "it holds a copy of a function that was refused in a step before") else
        (kindOf r.why, match r.why with
          | .callee g => s!"it calls {if (A.head? g).isSome then pathOf A g else pathOf B g}, which the first text lacks"
          | w => saying A w)
      row A B r.fn r.stage kind m.get.1 said
    let mut later := 0
    for (f, t) in far do
      for (k, l) in t.get do
        if let .refused w := l then
          let A := x.read[k]?.getD nothing
          let B := x.read[k + 1]?.getD nothing
          later := later + 1
          row A B f k (kindOf w) (mark A B [f]) (saying A w)
    let looks := far.flatMap (·.2.get)
    for ((s, t), k) in (plain.zip x.stages).zipIdx do
      let held := x.report.refused.filter fun r => r.stage ≤ k && ((pair r).1.fn? r.fn).isSome
      let at_ := fun (p : Pair.Look → Bool) => (looks.filter fun l => l.1 == k && p l.2).length
      let bad := (x.report.refused.filter (·.stage == k)).length + at_ (!·.good)
      IO.println s!"stage\t{name}\t{s.name}\t{t.same - held.length + at_ (· matches .same)} equal\t{t.fits + at_ (· matches .fits)} accepted\t{bad} refused"
    let leaning := leansOf rs on x
    let kept := (x.report.texts 0 (x.read.headD nothing) x.read.tail).toArray
    let under := fun (l : List (Nat × Leaning)) => ", ".intercalate (l.flatMap (·.2.on)).eraseDups
    for (k, l) in leaning do
      if !l.on.isEmpty then
        IO.println s!"under\t{name}\t{fnFace (kept[k + 1]?.getD nothing) l.fn}\t{step k}\t{under [(k, l)]}\t{if l.own then "its own entry is not promised" else "its own entry is promised"}"
    let first := kept[0]?.getD nothing
    let begun := (List.range first.fns.size).filter (Elide.begins first)
    let named := fun (l : List String) => l.flatMap fun p => begun.filter (pathOf first · == p)
    let doors := if first.tab.target.startsWith "wasm32" then named ["runtime.start.entry_wasm"] ++ first.tab.main.toList
      else match named ["runtime.start.entry"] with
        | [] => begun
        | l => l
    for k in on do
      let l := leaning.filter (·.1 == k)
      let door := fun f => s!"{pathOf first f} is {if l.any fun l => l.2.fn == f && l.2.own then "not promised" else "promised"}"
      let all := (List.range (kept[k + 1]?.getD nothing).fns.size).filter fun f => ((kept[k + 1]?.getD nothing).fn? f).isSome
      IO.println s!"rests\t{name}\t{step k}\t{under l}\t{(l.filter fun l => !l.2.on.isEmpty).length} functions\t{(l.filter (·.2.own)).length} of {all.length} functions without a promise about their own entry\tfrom the loaded program {if doors.isEmpty then "no start is promised" else ", then ".intercalate (doors.map door)}"
    let n := x.report.refused.length + later
    let word := if n != 0 then "in parts" else if on.isEmpty then "whole" else s!"whole under {under leaning}"
    IO.println s!"program\t{name}\t{word}\t{n} refused\t{x.rounds} rounds\t{(← IO.monoMsNow) - t0} ms"
    return if n != 0 then 1 else if on.isEmpty then 0 else 4

def wellCases (s : String) : List (String × ByteArray) :=
  ((("\n" ++ s).splitOn "\n== ").drop 1).map fun c => match c.splitOn "\n" with
    | name :: ls => (name, ("\n".intercalate ls ++ if ls.getLast? == some "" then "" else "\n").toUTF8)
    | [] => ("", .empty)

def wellIn (file : String) : IO (Nat × Nat) := do
  let mut refused := 0
  let mut bad := 0
  for (name, text) in wellCases (← IO.FS.readFile file) do
    let r := match Read.texts [text] with
      | .ok [M] => wellCheck M
      | .ok _ => .error (.text 1 "no text")
      | .error w => .error w
    match r, name.startsWith "right " with
    | .ok _, true => IO.println s!"  well-formed {name}: accepted"
    | .error w, false =>
      refused := refused + 1
      IO.println s!"  well-formed {name}: refused, {oneLine (saying nothing w)}"
    | .ok _, false =>
      bad := bad + 1
      IO.println s!"FAULT: well-formed {name}: accepted"
    | .error w, true =>
      bad := bad + 1
      IO.println s!"FAULT: well-formed {name}: refused, {oneLine (saying nothing w)}"
  return (refused, bad)

def plantedIn (dir : String) : IO UInt32 := do
  let open_ := (← IO.FS.readFile s!"{dir}/open.txt").splitOn "\n" |>.filter (· != "")
  let mut bad := 0
  let mut n := 0
  let mut w := 0
  let mut h := 0
  let mut opens := 0
  for s in stages do
    for (d, on, change) in [(s!"{dir}/{s.name}", "", id), (s!"{dir}/{s.name}", "on wasm32: ", onWasm), (s!"{dir}/wasm/{s.name}", "wasm32: ", id)] do
      let v := planted s ((← texts [d ++ "/in.ir", d ++ "/out.ir"]).map change) (← IO.FS.readFile (d ++ "/list.txt")) open_
      for l in v.lines do IO.println s!"  {on}{l}"
      for l in v.opens do IO.println s!"open: {on}{l}"
      for l in v.faults do IO.println s!"FAULT: {on}{l}"
      let k := (v.lines.filter fun l => (l.splitOn ": refused, ").length > 1).length
      if on == "" then n := n + k else w := w + k
      opens := opens + v.opens.length
      bad := bad + v.faults.length
  let vh := planted Arms.stage (← texts [s!"{dir}/hal/in.ir", s!"{dir}/hal/out.ir"]) (← IO.FS.readFile s!"{dir}/hal/list.txt") open_
  for l in vh.lines do IO.println s!"  aarch64-none: {l}"
  for l in vh.opens do IO.println s!"open: aarch64-none: {l}"
  for l in vh.faults do IO.println s!"FAULT: aarch64-none: {l}"
  h := (vh.lines.filter fun l => (l.splitOn ": refused, ").length > 1).length
  opens := opens + vh.opens.length
  bad := bad + vh.faults.length
  for l in open_ do
    unless stages.any fun s => l.startsWith (s.name ++ " ") do
      IO.println s!"FAULT: open.txt names no stage: {l}"
      bad := bad + 1
  let (ill, worse) ← wellIn s!"{dir}/wf.txt"
  bad := bad + worse
  if n == 0 || w <= n || h == 0 || ill == 0 then IO.println "FAULT: no planted fault was refused"
  IO.println s!"{n} planted faults refused, {w} on wasm32, {h} on aarch64-none, {ill} ill-formed texts refused, {opens} twins without a fault still refused, {bad} faults of the gate"
  return if bad == 0 && n > 0 && w > n && h > 0 && ill > 0 then 0 else 1

def plantedOne (stageName dir : String) : IO UInt32 := do
  let some s := stages.find? (·.name == stageName) | do IO.eprintln s!"irproof: no stage {stageName}"; return 2
  let v := planted s (← texts [dir ++ "/in.ir", dir ++ "/out.ir"]) (← IO.FS.readFile (dir ++ "/list.txt")) []
  for l in v.lines do IO.println s!"  {l}"
  for l in v.opens do IO.println s!"open: {l}"
  for l in v.faults do IO.println s!"FAULT: {l}"
  let k := (v.lines.filter fun l => (l.splitOn ": refused, ").length > 1).length
  IO.println s!"{k} planted faults refused, {v.opens.length} twins without a fault still refused, {v.faults.length} faults of the gate"
  return if v.faults.isEmpty && k > 0 then 0 else 1

def spoil (a : Asked) (step : Nat) (name : String) (files : List String) : IO UInt32 := do
  let some s := stages.find? (·.name == name) | do IO.eprintln s!"irproof: no stage {name}"; return 2
  match Read.texts (← texts files) with
  | .ok [A, B] =>
    let mut r : Spoiled := {}
    let mut fns := 0
    for f in [0:B.fns.size] do
      if f % a.part.2 != a.part.1 || !(pathOf B f).startsWith a.only || (A.fn? f).isNone || A.head? f != B.head? f then continue
      if (s.check A B f).toOption.isNone then continue
      fns := fns + 1
      r := spoilOne s A B step f r
    unless a.quiet do for l in r.lines do IO.println l
    IO.println s!"{fns} functions, {total r.planted} faults {r.planted}, {r.unwell} no longer a well-formed text, {total r.through} accepted {r.through}, {r.bad} of them differ when they run"
    return if r.bad == 0 && total r.planted > 0 then 0 else 1
  | .ok _ => IO.eprintln "irproof: two texts are needed"; return 2
  | .error w => IO.println s!"stopped\t{a.name}\t{kindOf w}"; return 2

def counts (a : Asked) (files : List String) : IO UInt32 := do
  match Read.texts (← texts files) with
  | .error w => IO.println s!"stopped\t{a.name}\t{kindOf w}"; return 2
  | .ok [] => IO.eprintln "irproof: no text"; return 2
  | .ok Ms =>
    for (M, f) in Ms.zip files do
      let c := countOf (fun p => p.startsWith a.only) M
      IO.println s!"count\t{a.name}\t{(f.splitOn "/").getLastD f}\t{c.text}"
    return 0

def chosen (s : String) : Option (List Stage × List Stage) :=
  if s == "apart" then some ([Apart.never], [Apart.stage]) else
  let all := stages.zip wide
  let l := match s with
    | "all" => some all
    | "opt" => some (all.drop 1)
    | s => (s.splitOn ",").mapM fun n => all.find? (·.1.name == n)
  l.map List.unzip

def usage : String :=
  "irproof all [--name ROOT] LIR IR INLINE CLEAN OPT
irproof opt [--name ROOT] IR INLINE CLEAN OPT
irproof STEP[,STEP..] [--name ROOT] TEXT TEXT..
irproof apart [--name ROOT] TEXT TEXT
irproof planted DIR
irproof planted-one STAGE DIR
irproof spoil [--quiet] [--part K N] [--only PREFIX] STEP STAGE IN OUT
irproof counts [--name ROOT] [--only PREFIX] TEXT.."

def main (args : List String) : IO UInt32 := do
  match ask args with
  | .error m => IO.eprintln s!"irproof: {m}"; return 2
  | .ok a => match a.args with
    | ["planted", dir] => plantedIn dir
    | ["planted-one", stageName, dir] => plantedOne stageName dir
    | "spoil" :: step :: s :: files => match step.toNat? with
      | some n => spoil a (max 1 n) s files
      | none => IO.eprintln usage; return 2
    | "counts" :: files => counts a files
    | word :: files => match chosen word with
      | some (ss, rs) => report a ss rs files
      | none => IO.eprintln usage; return 2
    | [] => IO.eprintln usage; return 2
