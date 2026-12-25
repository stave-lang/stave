import IrWf.Tool
import IrCalls
open Ir

def main (args : List String) : IO UInt32 := Tool.Tool.run {
  name := "ircalls"
  stage := Calls.stage
  before := [.checked]
  after := [.opt]
  files := ("ir", "inline")
  faults := fun a A f T bs => if a.has "--slots" then Calls.slotFaults A f bs else Calls.faults A f T bs
  switches := ["--slots"] } args
