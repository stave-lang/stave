import A64Safe.OutRow
import A64Safe.ChkWhole
import A64Safe.RegionRow
import A64Safe.SumText
import A64Safe.Unset

set_option autoImplicit false

open A64Safe.OutRow

def answer (argv : List String) : IO UInt32 := do
  let text ← (← IO.getStdin).readToEnd
  let lines := ((text.splitOn "\n").map fun l => l.trimAscii.toString).filter (· ≠ "")
  let code ← if argv.contains "safe" then sumAll argv lines else runAll argv lines (A64Safe.RegionRow.writeMine (A64Safe.Chk.writeC (← IO.mkRef "")))
  for l in lines do
    if let some r := asked l then if r.odd.isEmpty then IO.print (unsetRow r)
  return code

def main (argv : List String) : IO UInt32 := do
  let code ← answer argv
  (← IO.getStdout).flush
  IO.Process.exit code.toUInt8
