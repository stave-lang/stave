import IrWf.Tool
import IrArms
open Ir Ir.Face Ir.Tool

namespace Ir.Arms.Program

def judge (a : Asked) : Check :=
  if a.has "--base" then ({} : Kit).check fun A B f => Ir.seek {} {} A B f f
  else match a.num "--steps" with
    | some n => checkWith kit (seek kit { opts with steps := n } false)
    | none => if a.has "--exact" then wideCheck else check

def tool : Tool where
  name := "irarms"
  stage := stage
  before := [.opt]
  after := [.opt]
  files := ("inline", "clean")
  check := judge
  rests := fun a => if a.has "--exact" then some wide else none
  apart := [("--base", "--exact"), ("--base", "--steps"), ("--steps", "--exact")]
  idle := true
  switches := ["--base", "--loud", "--exact"]
  numbers := ["--steps", "--manner"]
  more := ["irarms why [--loud] [--exact] [--manner N] --only FN inline clean"]

def empty : Module := ⟨⟨"", false, ⟨#[], #[], #[]⟩, [], #[], #[], #[], none, none, none⟩, .opt, #[]⟩

def kindOf : Seek.Next → String
  | .one w _ _ _ => match w .ret with
    | .top _ => "top" | .out _ => "out" | .both _ => "both" | .drop _ => "drop" | _ => "one"
  | .two w _ _ => match w .ret .ret with
    | .split _ _ _ => "split" | .case _ _ _ _ => "case" | .forkTop _ _ => "fork input" | _ => "fork output"
  | .done .dead => "dead"
  | .done _ => "return"
  | .land w _ => match w 0 with | .cut _ => "cut" | _ => "call"
  | .past true _ _ => "past input"
  | .past false _ _ => "past output"
  | .stuck => "stuck"

partial def trace (s : Plan) (tab : String) (fuel : Nat) (x : Cfg) (mid i o : Bool) : IO Unit := do
  if fuel == 0 then return
  let n := next s x mid i o
  IO.println s!"{tab}{kindOf n}: input {Seek.spot x.top}, output {Seek.spot x.out}{if mid then " mid" else ""}"
  match n with
  | .one _ y i o => trace s tab (fuel - 1) y mid i o
  | .past top _ y => trace s tab (fuel - 1) y false (i || top) (o || !top)
  | .two _ y z =>
    let mid := turns s x mid o
    trace s (tab ++ "  ") (fuel - 1) y mid i o
    trace s (tab ++ "  ") (fuel - 1) z mid i o
  | _ => return

partial def follow (loud : Bool) (s : Plan) (m : Seek.Memo) : IO Unit := do
  match m.todo with
  | [] => IO.println "accepted by the search"
  | k :: rest =>
    match m.places[k]? with
    | some (d, none) =>
      let some x := d.open_ s.J.home s.homeB | return
      if loud then
        IO.println s!"place {k}"
        trace s "  " 300 x false false false
      match trail s s.opts.steps { m with todo := rest } {} x false false false with
      | .ok r =>
        let places := match r.1.places[k]? with
          | some (d', _) => if r.1.todo.contains k then r.1.places else r.1.places.set! k (d', some r.2)
          | none => r.1.places
        follow loud s { r.1 with places := places }
      | .error w =>
        IO.println s!"{oneLine (saying empty w)}"
        IO.println s!"from input {Seek.spot x.top}, output {Seek.spot x.out}"
        IO.println s!"{repr d}"
    | _ => follow loud s { m with todo := rest }

def explain (loud soft : Bool) (manner : Nat) (A B : Module) (f : FnId) : IO Unit := do
  match ready kit opts (manners.getD manner {}) soft A B f with
  | .ok (s, x) => follow loud s (arrive s.toSetup s.soft s.manner.keen {} x).1
  | .error w => IO.println (oneLine (saying empty w))

def why (a : Asked) (A B : Module) : IO UInt32 := do
  let fs := (List.range B.fns.size).filter fun f => a.wants B f && (A.fn? f).isSome
  if a.whole || fs.isEmpty then
    IO.eprintln "irarms: why wants --only with a function of both texts"
    return 2
  for f in fs do explain (a.has "--loud") (a.has "--exact") ((a.num "--manner").getD 0) A B f
  return 0

end Ir.Arms.Program

def main (args : List String) : IO UInt32 := Ir.Arms.Program.tool.run args fun a => match a.args with
  | ["why", x, y] => some (withPair Ir.Arms.Program.tool x y (Ir.Arms.Program.why a))
  | _ => none
