import IrWf.Tool
import IrKit.Real
open Ir

def opened (a : Tool.Asked) : Seek.Options :=
  let o : Seek.Options := if a.has "--open" then { expand := true, homes := fun A _ f => A.below f } else {}
  { o with steps := (a.num "--steps").getD o.steps }

def main (args : List String) : IO UInt32 := Tool.Tool.run {
  name := "irkit"
  stage := walkStage "common" {} {}
  check := fun a => (walkStage "common" {} (opened a)).check
  files := ("before", "after")
  idle := true
  switches := ["--open"]
  numbers := ["--steps"] } args
