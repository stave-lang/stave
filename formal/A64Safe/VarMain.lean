import A64Safe.VarFind

set_option autoImplicit false

def main (argv : List String) : IO UInt32 := do
  let text ← (← IO.getStdin).readToEnd
  let out := argv.headD "."
  for l in ((text.splitOn "\n").map fun l => l.trimAscii.toString).filter (· ≠ "") do
    let (rows, file) := A64Safe.Var.rows l
    if let some (n, t) := file then IO.FS.writeFile (out ++ "/" ++ n ++ ".lean") t
    IO.print rows
  return 0
