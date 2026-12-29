import A64Safe.NeedRun

set_option autoImplicit false

def main (argv : List String) : IO UInt32 := do
  let text ← (← IO.getStdin).readToEnd
  A64Safe.Need.runNeeds argv (((text.splitOn "\n").map fun l => l.trimAscii.toString).filter (· ≠ ""))
