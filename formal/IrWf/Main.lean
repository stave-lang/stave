import IrText
import IrWf.Fault
open Ir Ir.Read

def showWhy : Why → String
  | .text l m => s!"text {l}: {m}"
  | .unsupported m => s!"unsupported: {m}"
  | .differs b p m => s!"b{b}.{p}: {m}"
  | _ => "other"

def tally (l : List (String × Nat)) (k : String) (n : Nat := 1) : List (String × Nat) :=
  if l.any (·.1 == k) then l.map fun p => if p.1 == k then (k, p.2 + n) else p else l ++ [(k, n)]

def one (name : String) (M : Module) : IO Bool := do
  let t ← IO.monoMsNow
  let r := Wf.check M
  let n := (M.fns.filter Option.isSome).size
  match r with
  | .ok _ => IO.println s!"accepted {name}: {n} functions, {(← IO.monoMsNow) - t} ms"; return true
  | .error w => IO.println s!"refused {name}: {showWhy w}"; return false

def every (name : String) (M : Module) : IO Bool := do
  let mut bad : List (String × Nat) := []
  let mut n := 0
  let T := M.tab.types
  if let some x := M.flaw then IO.println s!"flaw {name}: {x.what}"; bad := tally bad "flaw"
  let r := Wf.ranks T
  for t in [0:T.keys.size] do
    if let .error e := Wf.typeOk T r t then
      IO.println s!"type {name}: {repr (T.key t)} {repr (T.shape t)} {repr (T.lay t)}: {e}"
      bad := tally bad e
  for f in [0:M.fns.size] do
    let some x := M.fn? f | continue
    n := n + 1
    if let .error (b, p, e) := Wf.fn M r x then
      bad := tally bad e
      let i := ((x.body.getD #[])[b]?).bind (·.insts[p]?)
      IO.println s!"function {name}: {x.head.path} b{b}.{p}: {e}; {(repr (i.map fun i => (i.op, i.ty.map T.key, i.args, i.tys.map (·.map T.key)))).pretty 1000}"
  IO.println s!"{name}: {n} functions, refused {bad}"
  return bad.isEmpty

def plant (step : Nat) (name : String) (M : Module) : IO Bool := do
  let r := Wf.ranks M.tab.types
  let mut n := 0
  let mut all : List (String × Nat) := []
  let mut through : List (String × Nat) := []
  let mut dead := 0
  for f in [0:M.fns.size] do
    let some x := M.fn? f | continue
    for g in Wf.Fault.all M.tab.types (x.body.getD #[]) do
      n := n + 1
      if n % step != 0 then continue
      all := tally all g.kind
      if !Wf.Fault.refused M r x g then
        if Wf.Fault.dead x g then dead := dead + 1
        else through := tally through s!"{g.kind} at {g.op}"
  let sum := fun (l : List (String × Nat)) => (l.map (·.2)).foldl (· + ·) 0
  IO.println s!"planted {name}: {sum all} faults {all}, accepted in code that is never reached {dead}, accepted {sum through} {through}"
  return true

def each (go : String → Module → IO Bool) (files : List String) : IO UInt32 := do
  let mut code := 0
  for f in files do
    match texts [← IO.FS.readBinFile f] with
    | .error w => IO.println s!"unread {f}: {showWhy w}"; code := 1
    | .ok Ms => for M in Ms do unless ← go f M do code := 1
  return code

def main : List String → IO UInt32
  | "every" :: files => each every files
  | "check" :: files => each one files
  | "plant" :: step :: files => each (plant (max 1 step.toNat!)) files
  | _ => do IO.eprintln "irwf check FILE.. | every FILE.. | plant STEP FILE.."; return 2
