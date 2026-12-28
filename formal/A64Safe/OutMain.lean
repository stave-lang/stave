import A64Safe.OutRow

set_option autoImplicit false

open A64Safe.OutRow

def main (argv : List String) : IO UInt32 := do
  let text ← (← IO.getStdin).readToEnd
  runAll argv (((text.splitOn "\n").map fun l => l.trimAscii.toString).filter (· ≠ ""))
