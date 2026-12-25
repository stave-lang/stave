import IrWf.Tool
import IrBase

def main (args : List String) : IO UInt32 := Ir.Tool.Tool.run {
  name := "irbase"
  stage := Ir.Base.stage
  before := [.opt]
  after := [.opt]
  files := ("clean", "opt") } args
