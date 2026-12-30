import Lean.Elab.Frontend
import A64Safe.PassMain
import A64Safe.SumText
import A64Safe.LiveVc
import A64Safe.KnowEnd
import A64Run.KnowTable

set_option autoImplicit false

namespace A64Safe.PassRow

open Lean Elab Command A64Run A64Run.OutPlan A64Safe.OutRow A64Safe.Pass

def written (lines : List String) : List (String × String) := Id.run do
  let mut done : List Done := []
  let mut out : List (String × String) := []
  for rs in group (lines.filterMap reqOf) do
    match rs with
    | [] => pure ()
    | r :: t =>
      if t.isEmpty && !(callsOf r).any fun (_, n) => keyOf n == r.name then
        let (d, text) := stepK [] done r
        done := done ++ [d]
        out := out ++ [(r.name, text.getD "")]
      else match ringStep [] rs with
        | .error e => out := out ++ rs.map fun q => (q.name, "")
        | .ok (ds, texts) =>
          done := done ++ ds
          out := out ++ (ds.zip texts).map fun (d, x) => (d.name, x)
  return out

def accepted (env : Environment) (name : String) (lines : List String) : IO (Option String) := do
  let t := (((written lines).find? (·.1 == name)).map (·.2)).getD ""
  if (t.splitOn s!"theorem {name}.own ").length != 2 then return some "no theorem about own callees"
  let body := "\n".intercalate ((t.splitOn "\n").filter fun l => !l.startsWith "import ")
  let (_, log) ← Lean.Elab.process body env {}
  let bad := log.toList.filter (·.severity == .error)
  if bad.isEmpty then return none
  return some (String.join (← bad.mapM (·.toString)))

elab "own_holds " n:str ls:str+ : command => do
  if let some why ← accepted (← getEnv) n.getString (ls.toList.map (·.getString)) then throwError why

elab "own_open " n:str ls:str+ : command => do
  if (← accepted (← getEnv) n.getString (ls.toList.map (·.getString))).isNone then throwError "Lean accepts it"

own_holds "old_top" "fn old_leaf w 1 p4*1 0 b9400000 d65f03c0" "fn old_top w 1 p4*1 1 old_leaf a9bf7bfd 910003fd @0 a8c17bfd d65f03c0"

own_open "old_short" "fn old_far w 1 p4*2 0 b9400400 d65f03c0" "fn old_short w 1 p4*1 1 old_far a9bf7bfd 910003fd @0 a8c17bfd d65f03c0"

own_holds "old_down" "fn old_down w 1 w 1 old_down a9bf7bfd 910003fd 34000060 51000400 @0 a8c17bfd d65f03c0"

own_open "old_stuck" "fn old_stuck w 1 w 1 old_stuck a9bf7bfd 910003fd 34000060 @0 a8c17bfd d65f03c0"

own_open "old_block" "fn old_leaf w 1 p4*1 0 b9400000 d65f03c0" "fn old_block w 1 p4*1 2 old_leaf !free a9bf7bfd 910003fd @0 d2800000 @1 a8c17bfd d65f03c0"

own_holds "old_use_flag" "fn old_flag_or w 2 p4*1 w 0 885ffc08 2a010109 880afc09 35ffffaa 2a0803e0 d65f03c0" "fn old_use_flag w 2 p4*1 w 1 !flag_or a9bf7bfd 910003fd @0 11000400 a8c17bfd d65f03c0"

own_holds "old_use_deep" "fn old_flag_or w 2 p4*1 w 0 885ffc08 2a010109 880afc09 35ffffaa 2a0803e0 d65f03c0" "fn old_use_flag w 2 p4*1 w 1 !flag_or a9bf7bfd 910003fd @0 11000400 a8c17bfd d65f03c0" "fn old_use_deep w 2 p4*1 w 1 !use_flag a9bf7bfd 910003fd @0 b000400 a8c17bfd d65f03c0"

own_open "old_use_past" "fn old_flag_or w 2 p4*1 w 0 885ffc08 2a010109 880afc09 35ffffaa 2a0803e0 d65f03c0" "fn old_use_past w 2 p4*1 w 1 !flag_or a9bf7bfd 910003fd 91001000 @0 11000400 a8c17bfd d65f03c0"

own_open "old_use_once" "fn old_waits w 2 p4*1 w 0 885ffc08 2a010109 880afc09 34ffffaa 2a0803e0 d65f03c0" "fn old_use_once w 2 p4*1 w 1 !waits a9bf7bfd 910003fd @0 11000400 a8c17bfd d65f03c0"

own_holds "old_use_fill3" "fn old_fill4t x 2 p4*4 w 0 e040c20 %page:8:0 b9000001 %ldrd:1:8:0 11000c28 b9000c08 ea18400 fc004000 d65f03c0 =200000001" "fn old_use_fill3 w 1 w 1 !fill4t d10083ff a9017bfd 910043fd 2a0003e1 910003e0 @0 b94007e8 b9400fe9 a9417bfd b080120 910083ff d65f03c0 &32:16 &* &=1:16:16 &=6:32:16 &=7:32:16 &=8:16:16"

own_open "old_use_fill3" "fn old_fill4t x 2 p4*4 w 0 e040c20 %page:8:0 b9000001 %ldrd:1:8:0 11000c28 b9000408 ea18400 fc004000 d65f03c0 =200000001" "fn old_use_fill3 w 1 w 1 !fill4t d10083ff a9017bfd 910043fd 2a0003e1 910003e0 @0 b94007e8 b9400fe9 a9417bfd b080120 910083ff d65f03c0 &32:16 &* &=1:16:16 &=6:32:16 &=7:32:16 &=8:16:16"

def verdictOf (line : String) : String × Nat := match reqOf line with
  | some r => let (row, texts) := sumRow r; ("\t".intercalate (((row.splitOn "\t").drop 2).take 2), texts.length)
  | none => ("", 0)

#guard verdictOf "fn old_big_frame w 2 w w 0 f81f0ffe d1649fff d13003ff 5283b0a8 5293e009 72adfb28 72a00489 9ba87c08 d374fd08 1b098108 910003e9 b8285921 b8685920 91649fff 913003ff f84107fe d65f03c0 &9600016:9600000 &* &=0:16:8 &=11:9600016:9600000 &=12:9600016:9600000 &=15:16:8" == ("all\tunknown", 0)
#guard 8 * samples deepest * deepest ≤ 2 ^ 27
#guard samples 4096 == 300

end A64Safe.PassRow
