import IrWf.Tool
import IrLoops.Seek
open Ir Ir.Face Ir.Tool

namespace Ir.Loops.Program

def tool : Tool where
  name := "irloops"
  stage := stage
  before := [.opt]
  after := [.opt]
  files := ("unswitch", "loops")
  check := fun _ => check
  idle := true

end Ir.Loops.Program

def main (args : List String) : IO UInt32 := Ir.Loops.Program.tool.run args fun _ => none
