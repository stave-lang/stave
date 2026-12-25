import IrText
import IrText.Test
open Ir Ir.Read

def showWhy : Why → String
  | .text l m => s!"line {l}: {m}"
  | .unsupported m => s!"unsupported: {m}"
  | _ => "other"

def withTexts (files : List String) (f : List ByteArray → List (Numbers × Module) → IO UInt32) : IO UInt32 := do
  let bs ← files.mapM fun (f : String) => IO.FS.readBinFile f
  match numbered bs with
  | .error w => IO.println s!"refused {files.headD ""}: {showWhy w}"; return 1
  | .ok xs => f bs xs

def check (files : List String) : IO UInt32 := do
  let t ← IO.monoMsNow
  withTexts files fun bs xs => do
    let n := xs.foldl (fun n x => n + (x.2.fns.filter Option.isSome).size) 0
    let u ← IO.monoMsNow
    IO.println s!"equal {files.headD ""}: {xs.length} texts, {bs.foldl (fun n b => n + b.size) 0} bytes, {n} functions, {u - t} ms"
    return 0

def layoutsOf (files : List String) : IO UInt32 := withTexts files fun _ xs => do
  for (N, M) in xs do
    let own : Types := ⟨N.types.map fun t => (M.tab.types.key t), N.types.map fun t => M.tab.types.shapes.getD t none,
      N.types.map M.tab.types.lay⟩
    let back := back N.types M.tab.types.keys.size
    let T : Types := ⟨own.keys.map (fun k => (Key.over (m := Id) (fun t => back.getD t 0) k)),
      own.shapes.map (·.bind fun s => (Shape.over (fun t => .ok (back.getD t 0)) s).toOption), own.lays⟩
    IO.println s!"types {T.keys.size}"
    for t in [0:T.keys.size] do IO.println (layoutLine T t)
  return 0

def places (files : List String) : IO UInt32 := withTexts files fun _ xs => do
  let mut code := 0
  for (_, M) in xs do
    let B := (({ Pool.empty with keys := M.tab.types.keys, keyAt := M.tab.types.keys.zipIdx.foldl (fun m x => m.insert x.1 x.2) ∅ } :
      Pool).base).2
    let n := tally B M
    IO.println s!"{files.headD ""}: {n.named} named agree, {n.differ.length} differ, constants {n.placed} at a known type and {n.guessed} at a guessed one, free {n.free.toList.map fun x => s!"{x.1}:{x.2}"}"
    for m in n.differ.take 5 do IO.println s!"  {m}"
    unless n.differ.isEmpty do code := 1
  return code

def again (files : List String) : IO UInt32 := withTexts files fun _ xs => do
  let bad := xs.filter fun x => match texts [render x.2] with
    | .ok [N] => !Module.same x.2 { N with fns := N.fns ++ .replicate (x.2.fns.size - N.fns.size) none }
    | _ => true
  IO.println s!"{files.headD ""}: {xs.length} modules, {bad.length} change when written and read again"
  return if bad.isEmpty then 0 else 1

def names (grammar table source : String) : IO UInt32 := do
  let fs := namesFaults (← IO.FS.readFile grammar) (← IO.FS.readFile table) (← IO.FS.readFile source)
  for f in fs do IO.println f
  let kinds := (known.map (·.2)).eraseDups
  IO.println s!"{known.length} names: {kinds.map fun k => (k, (known.filter (·.2 == k)).length)}, {fs.length} faults"
  return if fs.isEmpty then 0 else 1

def planted (step : Nat) (files : List String) : IO UInt32 := do
  let mut code := 0
  for f in files do
    code := max code (← withTexts [f] fun bs _ => do
      let n := plant (bs.headD ∅) step
      IO.println s!"{f}: {n.refused} refused, {n.other} read as another module, {n.spare} only change a string nobody names, {n.missed.length} missed"
      for m in n.missed.take 5 do IO.println s!"  {m}"
      return if n.missed.isEmpty then 0 else 1)
  return code

def main : List String → IO UInt32
  | "check" :: files => check files
  | ["layouts", file] => layoutsOf [file]
  | "places" :: files => places files
  | "again" :: files => again files
  | ["ops"] => do for x in known do IO.println s!"{x.2} {x.1}"
                  return 0
  | ["names", grammar, table, source] => names grammar table source
  | "plant" :: step :: files => planted (max 1 step.toNat!) files
  | _ => do
    IO.eprintln "irtext check FILE.. | layouts FILE | places FILE.. | again FILE.. | ops | names GRAMMAR TABLE INTRINSICS_SOURCE | plant STEP FILE.."
    return 2
