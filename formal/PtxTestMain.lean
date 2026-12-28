import Ptx
import Ptx.Probe

open Ptx

def readFile (path : String) : IO (String × Module) := do
  let t ← IO.FS.readFile path
  match Ptx.read t with
  | .ok m => return (t, m)
  | .error e => throw (IO.userError s!"{path}: {e}")

def illTyped (m : Module) : Nat :=
  m.funcs.foldl (fun n f => n + f.body.toList.countP fun s => !s.typed) 0

def roundTrip (path : String) (exact : Bool) : IO Bool := do
  let (t, m) ← readFile path
  let p := Ptx.print m
  let same := if exact then p == t else strips p.toList == strips t.toList
  let n := m.funcs.foldl (fun n f => n + f.body.size) 0
  IO.println s!"{path}: functions {m.funcs.length} statements {n} ill-typed {illTyped m} good {decide m.good} same {same}"
  if !same then
    match ((splitNl t.toList).zip (splitNl p.toList)).find? fun (a, b) => a != b with
    | some (a, b) => IO.println s!"  text  {String.ofList a}\n  print {String.ofList b}"
    | none => pure ()
  return same && illTyped m == 0 && decide m.good

def pick (words : List String) : List Probe.Case :=
  if words.isEmpty then Probe.cases
  else Probe.cases.filter fun c => words.any fun w => w.toList.isPrefixOf c.name.toList

def gen (dir : String) (words : List String) : IO UInt32 := do
  let cs := pick words
  let m := Probe.moduleOf cs
  if illTyped m != 0 then
    IO.eprintln "ptxtest: a probe is ill-typed"
    return 2
  if (Ptx.read (Ptx.print m)).toOption != some m then
    IO.eprintln "ptxtest: the probes do not read back"
    return 2
  IO.FS.createDirAll dir
  IO.FS.writeFile s!"{dir}/cases.ptx" (Ptx.print m)
  IO.FS.writeFile s!"{dir}/cases.txt" (String.join (cs.map fun c => c.name ++ "\n"))
  IO.FS.writeBinFile s!"{dir}/cases.in" (Probe.buffers.foldl (· ++ ·) ByteArray.empty)
  IO.println s!"cases {cs.length} buffers {Probe.buffers.length} threads {Probe.threads}"
  return 0

def check (dir : String) (words : List String) : IO UInt32 := do
  let names := ((← IO.FS.readFile s!"{dir}/cases.txt").splitOn "\n").filter (· != "")
  let cs := (pick words).filter fun c => names.contains c.name
  let out ← IO.FS.readBinFile s!"{dir}/cases.out"
  let k := Probe.buffers.length
  if names.length * k * Probe.bufSize != out.size || cs.length != names.length || cs.isEmpty then
    IO.eprintln s!"ptxtest: {out.size} bytes of results for {names.length} probes, {cs.length} known"
    return 2
  let e := Probe.env (Probe.moduleOf cs)
  let bufs := Probe.buffers.toArray
  let tasks := (cs.zipIdx).map fun (c, i) => Task.spawn fun _ =>
    (List.range k).map fun j =>
      Probe.judge e c bufs[j]! out ((i * k + j) * Probe.bufSize)
  let mut same := 0
  let mut bad := 0
  let mut opens := 0
  let mut empty := 0
  for (c, t) in cs.zip tasks do
    let ts := t.get
    let b := (ts.map (·.bad)).sum
    let o := (ts.map (·.open')).sum
    let s := (ts.map (·.same)).sum
    same := same + s
    bad := bad + b
    opens := opens + o
    if s == 0 then empty := empty + 1
    if b != 0 || o != 0 then
      IO.println s!"{c.name}: same {s} open {o} different {b}"
      match ts.find? (·.bad != 0) with
      | some x => IO.println s!"  {x.note}"
      | none => match ts.find? (·.open' != 0) with
        | some x => IO.println s!"  {x.note}"
        | none => pure ()
  IO.println s!"probes {cs.length} runs {same + bad + opens} same {same} open {opens} different {bad} probes without a compared run {empty}"
  return if bad == 0 && empty == 0 then 0 else 1

def forms (path : String) : IO Bool := do
  let lines := ((← IO.FS.readFile path).splitOn "\n").filter (· != "")
  let kinds := lines.map fun l => (l, how l.toList)
  for (l, k) in kinds do
    if k == .typed || k == .unread then IO.println s!"{repr k}: {l}"
  let count := fun k => (kinds.filter (·.2 == k)).length
  IO.println s!"{path}: forms {lines.length} step {count .step} ask {count .ask} ill-typed {count .typed} unread {count .unread}"
  return count .typed + count .unread == 0

def main (args : List String) : IO UInt32 := do
  match args with
  | "same" :: files | "lines" :: files =>
    if files.isEmpty then
      IO.eprintln "ptxtest: no files"
      return 2
    let mut bad := 0
    for f in files do
      let ok ← try roundTrip f (args.head? == some "same") catch e => do
        IO.println s!"{e}"
        pure false
      if !ok then bad := bad + 1
    IO.println s!"files {files.length} bad {bad}"
    return if bad == 0 then 0 else 1
  | ["forms", file] => return if ← forms file then 0 else 1
  | "gen" :: dir :: words => gen dir words
  | "check" :: dir :: words => check dir words
  | _ =>
    IO.eprintln "usage: ptxtest same|lines FILE... | forms FILE | gen|check DIR [PREFIX...]"
    return 2
