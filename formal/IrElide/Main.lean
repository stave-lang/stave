import IrWf.Tool
import IrElide.Whole
open Ir Ir.Face Ir.Tool

def checks (M : Module) (f : FnId) : Nat :=
  ((M.body? f).getD #[]).foldl (fun n b => b.insts.foldl (fun n i => if i.op == .checkBounds then n + 1 else n) n) 0

def tool : Tool where
  name := "irelide"
  stage := Elide.stage
  check := fun a => if a.has "--wide" then Elide.wide.check else Elide.stage.check
  rests := fun a => if a.has "--wide" then some Elide.wide else none
  switches := ["--wide"]
  before := [.lowered]
  after := [.checked]
  files := ("lir", "ir")
  lost := some ("checks", checks)
  more := ["irelide wf TEXT", "irelide rest lir ir"]

def resting (A B : Module) : IO UInt32 := do
  let mut n := 0
  let mut k := 0
  for f in [0:max A.fns.size B.fns.size] do
    let .refused _ := Pair.look Elide.stage.check A B f | continue
    let .fits := Pair.look Elide.wide.check A B f | continue
    if Elide.lax A B f then
      k := k + 1
      IO.println s!"callers {fnFace B f}"
    else
      n := n + 1
      IO.println s!"fields {fnFace B f}"
  IO.println s!"{n} functions rest on fields that stay the same, {k} on the condition that their callers prove"
  return 0

def wellFormed (M : Module) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let mut ok := 0
  let mut bad := 0
  for f in [0:M.fns.size] do
    let some x := M.body? f | continue
    let r := match Elide.Seek.prepare M x with
      | .ok (c, bs) => Checked.Fast.test c.hints bs
      | .error _ => false
    if r then ok := ok + 1
    else
      bad := bad + 1
      IO.println s!"not well formed {fnFace M f}"
  IO.println s!"{ok} well formed, {bad} not, {(← IO.monoMsNow) - t0} ms"
  return if bad == 0 then 0 else 1

def main (args : List String) : IO UInt32 := tool.run args fun a => match a.args with
  | ["wf", file] => some do
    match Read.texts [← IO.FS.readBinFile file] with
    | .ok [M] => wellFormed M
    | .ok _ => return 2
    | .error w => do IO.println s!"stopped {file}: {kindOf w}"; return 2
  | ["rest", x, y] => some (withPair tool x y resting)
  | _ => none
