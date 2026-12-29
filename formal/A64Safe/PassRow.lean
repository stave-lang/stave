import Lean.Elab.Frontend
import A64Safe.PassMain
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

end A64Safe.PassRow
