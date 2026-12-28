import IrWf.Tool
import IrLate.Stage
open Ir Ir.Face Ir.Tool

def tool : Tool where
  name := "irlate"
  stage := Late.stage
  before := [.opt]
  after := [.opt]
  files := ("opt", "late")
  rests := fun _ => some Late.stage

def main (args : List String) : IO UInt32 := tool.run args
