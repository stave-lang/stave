import Lean.Elab.Frontend
import A64Safe.PassMain
import A64Safe.SumText
import A64Safe.LiveVc
import A64Safe.KnowEnd
import A64Run.KnowTable

set_option autoImplicit false

namespace A64Safe.PassRow

open Lean Elab Command A64Run A64Run.OutPlan A64Safe.OutRow A64Safe.Pass

def solved (lines : List String) : List Done × List (String × String) := Id.run do
  let mut done : List Done := []
  let mut out : List (String × String) := []
  let allReqs := lines.filterMap formed
  for rs in group allReqs do
    match rs with
    | [] => pure ()
    | r :: t =>
      if t.isEmpty && !(callsOf r).any fun (_, n) => keyOf n == r.name then
        let (d, text) := stepK [] done r allReqs
        done := done ++ [d]
        out := out ++ [(r.name, text.getD "")]
      else match ringStep [] rs with
        | .error _ => out := out ++ rs.map fun q => (q.name, "")
        | .ok (ds, texts) =>
          done := done ++ ds
          out := out ++ (ds.zip texts).map fun (d, x) => (d.name, x)
  return (done, out)

def written (lines : List String) : List (String × String) := (solved lines).2

def rests (name : String) (lines : List String) : List String :=
  (((solved lines).1.filter (·.name == name)).flatMap fun d => (d.rows.filter fun r => (r.splitOn s!"\t{name}.own\t").length > 1).flatMap namesIn).eraseDups.filter fun n => n != "buffers" && n != "top_byte"

def accepted (env : Environment) (name : String) (lines : List String) : IO (Option String) := do
  let t := (((written lines).find? (·.1 == name)).map (·.2)).getD ""
  if (t.splitOn s!"theorem {name}.own ").length != 2 then return some "no theorem about own callees"
  let body := "\n".intercalate ((t.splitOn "\n").filter fun l => !l.startsWith "import ")
  let (_, log) ← Lean.Elab.process body env {}
  let bad := log.toList.filter (·.severity == .error)
  if bad.isEmpty then return none
  return some (String.join (← bad.mapM (·.toString)))

def leavesAccepted (env : Environment) (name : String) (lines : List String) : IO (Option String) := do
  let t := (((written lines).find? (·.1 == name)).map (·.2)).getD ""
  if (t.splitOn s!"theorem {name}.leaves ").length != 2 then return some "no leaves witness theorem"
  let body := "\n".intercalate ((t.splitOn "\n").filter fun l => !l.startsWith "import ")
  let (_, log) ← Lean.Elab.process body env {}
  let bad := log.toList.filter (·.severity == .error)
  if bad.isEmpty then return none
  return some (String.join (← bad.mapM (·.toString)))

elab "own_holds " n:str ls:str+ : command => do
  if let some why ← accepted (← getEnv) n.getString (ls.toList.map (·.getString)) then throwError why

elab "own_open " n:str ls:str+ : command => do
  if (← accepted (← getEnv) n.getString (ls.toList.map (·.getString))).isNone then throwError "Lean accepts it"

elab "leaves_holds " n:str ls:str+ : command => do
  if let some why ← leavesAccepted (← getEnv) n.getString (ls.toList.map (·.getString)) then throwError why

elab "sum_leaves_holds " line:str : command => do
  let some r := reqOf line.getString | throwError "bad request"
  let (_, texts) := sumRow r
  let some t := texts.head? | throwError "no leaves witness text"
  let body := "\n".intercalate ((t.splitOn "\n").filter fun l => !l.startsWith "import ")
  let (_, log) ← Lean.Elab.process body (← getEnv) {}
  let bad := log.toList.filter (·.severity == .error)
  if !bad.isEmpty then throwError (String.join (← bad.mapM (·.toString)))

own_holds "old_top" "fn old_leaf w 1 p4*1 0 b9400000 d65f03c0" "fn old_top w 1 p4*1 1 old_leaf a9bf7bfd 910003fd @0 a8c17bfd d65f03c0"

own_open "old_short" "fn old_far w 1 p4*2 0 b9400400 d65f03c0" "fn old_short w 1 p4*1 1 old_far a9bf7bfd 910003fd @0 a8c17bfd d65f03c0"

own_holds "old_down" "fn old_down w 1 w 1 old_down a9bf7bfd 910003fd 34000060 51000400 @0 a8c17bfd d65f03c0"

own_open "old_stuck" "fn old_stuck w 1 w 1 old_stuck a9bf7bfd 910003fd 34000060 @0 a8c17bfd d65f03c0"

own_holds "old_low" "fn old_low w 1 w 1 !low a9bf7bfd 910003fd 7100501f 54000088 34000060 51000400 @0 a8c17bfd d65f03c0"

own_holds "old_of_low" "fn old_low w 1 w 1 !low a9bf7bfd 910003fd 7100501f 54000088 34000060 51000400 @0 a8c17bfd d65f03c0" "fn old_of_low w 1 w 1 !low a9bf7bfd 910003fd @0 a8c17bfd d65f03c0"

own_holds "old_high" "fn old_high w 1 w 1 !high a9bf7bfd 910003fd 7101901f 54000069 51000400 @0 a8c17bfd d65f03c0"

own_open "old_of_high" "fn old_high w 1 w 1 !high a9bf7bfd 910003fd 7101901f 54000069 51000400 @0 a8c17bfd d65f03c0" "fn old_of_high w 1 w 1 !high a9bf7bfd 910003fd @0 a8c17bfd d65f03c0"

own_holds "old_rounds" "fn old_rounds w 1 w 2 !rounds !given:ext_get|a=w;tidy a9bf7bfd 910003fd 51000408 7100c91f 54000082 2a0803e0 @0 @1 a8c17bfd d65f03c0"

own_open "old_rounds" "fn old_rounds w 1 w 2 !rounds !given:ext_get|a=w;w0:4;tidy a9bf7bfd 910003fd 51000408 7100c91f 54000082 2a0803e0 @0 @1 a8c17bfd d65f03c0"

own_holds "old_framed" "fn old_framed w 1 w 2 !given:ext_sum|a=xx;r0:a1;tidy !framed 5100f408 3100f11f 54000062 528000e0 d65f03c0 d100c3ff a9024ff4 2a0003f3 aa1f03e8 910023e9 a9017bfd 910043fd 38286933 91000508 f100211f 54ffffa1 910023e0 52800101 @0 2a0003f4 51000660 @1 b140000 a9424ff4 a9417bfd 9100c3ff d65f03c0"

own_open "old_framed" "fn old_framed w 1 w 2 !given:ext_sum|a=xx;r0:a1;tidy !framed 5100f408 3100f11f 54000062 528000e0 d65f03c0 d100c3ff a9024ff4 2a0003f3 aa1f03e8 910023e9 a9017bfd 910043fd 38286933 91000508 f100211f 54ffffa1 910023e0 52800521 @0 2a0003f4 51000660 @1 b140000 a9424ff4 a9417bfd 9100c3ff d65f03c0"

own_holds "old_half" "fn old_half w 1 w 1 !half a9bf7bfd 910003fd 34000060 53017c00 @0 a8c17bfd d65f03c0"

own_open "old_ceil" "fn old_ceil w 1 w 1 !ceil a9bf7bfd 910003fd 34000080 11000400 53017c00 @0 a8c17bfd d65f03c0"

own_holds "old_steps" "fn old_steps w 3 p4@1 w w 1 !steps 6b01005f 54000182 a9be7bfd f9000bf3 b8625813 11000442 910003fd @0 b000408 b130100 f9400bf3 a8c27bfd d65f03c0 2a1f03e0 d65f03c0"

own_holds "old_all_steps" "fn old_steps w 3 p4@1 w w 1 !steps 6b01005f 54000182 a9be7bfd f9000bf3 b8625813 11000442 910003fd @0 b000408 b130100 f9400bf3 a8c27bfd d65f03c0 2a1f03e0 d65f03c0" "fn old_all_steps w 1 p4*7 1 !steps 528000e1 2a1f03e2 %tail:0"

own_open "old_all_steps" "fn old_steps w 3 p4@1 w w 1 !steps 6b01005f 54000182 a9be7bfd f9000bf3 b8625813 11000442 910003fd @0 b000408 b130100 f9400bf3 a8c27bfd d65f03c0 2a1f03e0 d65f03c0" "fn old_all_steps w 1 p4*7 1 !steps 52800121 2a1f03e2 %tail:0"

own_holds "old_heap" "fn old_heap w 3 p4@1 w w 1 !heap 6b01005f 540003c2 a9bc7bfd a9034ff4 aa0003f3 531e7c49 b8625800 f9000bf7 910003fd a90257f6 35000209 52800029 531f7857 2a0003f6 331f7449 aa1303e0 2a0103f4 2a0903e2 @0 2a0003f5 11000ae2 aa1303e0 2a1403e1 @0 b150008 4a160100 a9434ff4 f9400bf7 a94257f6 a8c47bfd d65f03c0 2a1f03e0 d65f03c0"

own_open "old_heap" "fn old_heap w 3 p4@1 w w 1 !heap 6b01005f 54000382 a9bd7bfd a9024ff4 aa0003f3 531e7c49 b8625800 a90157f6 910003fd 35000209 531f7849 2a0003f6 aa1303e0 2a0203f5 2a0103f4 2a0903e2 @0 52800022 2a1403e1 331f76a2 2a0003f5 aa1303e0 @0 b150008 4a160100 a9424ff4 a94157f6 a8c37bfd d65f03c0 2a1f03e0 d65f03c0"

#guard rests "old_low" ["fn old_low w 1 w 1 !low a9bf7bfd 910003fd 7100501f 54000088 34000060 51000400 @0 a8c17bfd d65f03c0"] == ["stack:336"]
#guard rests "old_high" ["fn old_high w 1 w 1 !high a9bf7bfd 910003fd 7101901f 54000069 51000400 @0 a8c17bfd d65f03c0"] == ["stack:(a0+1)*16"]
#guard rests "old_rounds" ["fn old_rounds w 1 w 2 !rounds !given:ext_get|a=w;tidy a9bf7bfd 910003fd 51000408 7100c91f 54000082 2a0803e0 @0 @1 a8c17bfd d65f03c0"] == ["stack:816", "given:ext_get"]
#guard rests "old_half" ["fn old_half w 1 w 1 !half a9bf7bfd 910003fd 34000060 53017c00 @0 a8c17bfd d65f03c0"] == ["stack:528"]
#guard rests "old_steps" ["fn old_steps w 3 p4@1 w w 1 !steps 6b01005f 54000182 a9be7bfd f9000bf3 b8625813 11000442 910003fd @0 b000408 b130100 f9400bf3 a8c27bfd d65f03c0 2a1f03e0 d65f03c0"] == ["stack:((a1-a2)+1)*32"]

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

own_holds "old_top" "fn old_pick w 1 w 0 12000400 %page:8:0 %addlo:8:8:0 b8605900 d65f03c0 $16 #0:0:0" "fn old_top w 1 w 1 !pick a9bf7bfd 910003fd @0 a8c17bfd d65f03c0"

own_open "old_top" "fn old_pick w 1 w 0 12000800 %page:8:0 %addlo:8:8:0 b8605900 d65f03c0 $16 #0:0:0" "fn old_top w 1 w 1 !pick a9bf7bfd 910003fd @0 a8c17bfd d65f03c0"

own_holds "old_top" "fn old_first w 3 d p4@2 w 0 34000041 b9400000 d65f03c0" "fn old_top w 1 p4*1 1 !first a9bf7bfd 910003fd 52800021 @0 a8c17bfd d65f03c0"

own_open "old_top" "fn old_first w 3 d p4@2 w 0 34000041 b9400000 d65f03c0" "fn old_top w 1 p4*1 1 !first a9bf7bfd 910003fd 52800041 @0 a8c17bfd d65f03c0"

own_holds "old_maybe" "fn old_leaf w 1 p4*1 0 b9400000 d65f03c0" "fn old_maybe w 1 B:0:4:-:1 1 !leaf a9bf7bfd 910003fd b4000040 @0 a8c17bfd d65f03c0"

own_open "old_maybe" "fn old_leaf w 1 p4*1 0 b9400000 d65f03c0" "fn old_maybe w 1 B:0:4:-:1 1 !leaf a9bf7bfd 910003fd @0 a8c17bfd d65f03c0"

own_open "old_maybe" "fn old_leaf w 1 p4*1 0 b9400000 d65f03c0" "fn old_maybe w 1 B:0:4:-:1 1 !leaf a9bf7bfd 910003fd b5000040 @0 a8c17bfd d65f03c0"

own_holds "old_top" "fn old_by_case w 2 c4@1:0-0*1,1-4294967295*2 w 0 34000061 b9400400 d65f03c0 b9400000 d65f03c0" "fn old_top w 1 p4*1 1 !by_case a9bf7bfd 910003fd 2a1f03e1 @0 a8c17bfd d65f03c0"

own_open "old_top" "fn old_by_case w 2 c4@1:0-0*1,1-4294967295*2 w 0 34000061 b9400400 d65f03c0 b9400000 d65f03c0" "fn old_top w 1 p4*1 1 !by_case a9bf7bfd 910003fd 52800021 @0 a8c17bfd d65f03c0"

own_holds "old_top" "fn old_span w 2 e1@1 x 0 eb01001f 54000062 39400000 d65f03c0 52800000 d65f03c0" "fn old_top w 1 p1*4 1 !span a9bf7bfd 910003fd 91001001 @0 a8c17bfd d65f03c0"

own_open "old_top" "fn old_span w 2 e1@1 x 0 eb01001f 54000062 39400000 d65f03c0 52800000 d65f03c0" "fn old_top w 1 p1*4 1 !span a9bf7bfd 910003fd 91001401 @0 a8c17bfd d65f03c0"

#guard (rests "old_top" ["fn old_span w 2 e1@1 x 0 eb01001f 54000062 39400000 d65f03c0 52800000 d65f03c0", "fn old_top w 1 p1*4 1 !span a9bf7bfd 910003fd 91001001 @0 a8c17bfd d65f03c0"]).contains "len:ptrdiff"

leaves_holds "old_short" "fn old_far w 1 p4*2 0 b9400400 d65f03c0" "fn old_short w 1 p4*1 1 !far a9bf7bfd 910003fd @0 a8c17bfd d65f03c0"

leaves_holds "old_short_ssp" "fn old_far w 1 p4*2 0 b9400400 d65f03c0" "fn old_short_ssp w 1 p4*1 2 old_far !__stack_chk_fail a9bf7bfd 910003fd 52800008 35000088 @0 a8c17bfd d65f03c0 @1 d4200020"

#guard (((solved ["fn old_far w 1 p4*2 0 b9400400 d65f03c0", "fn old_short w 1 p4*1 1 !far a9bf7bfd 910003fd @0 a8c17bfd d65f03c0"]).1.find? (·.name == "old_short")).map fun d => d.rows.any (fun r => (r.splitOn "\told_short.leaves\t").length == 2 && (r.splitOn "contract:old_far").length == 1 && (r.splitOn "callee:old_far").length == 1)) == some true

#guard verdictOf "fn old_halves w 2 w w 0 1ac10800 d65f03c0" == ("div0\tinput", 1)

sum_leaves_holds "fn old_halves w 2 w w 0 1ac10800 d65f03c0"

own_holds "old_top" "fn old_vec_case w 2 c4@1:0-0*4,1-4294967295*5 w 0 3dc00000 4eb1b800 34000061 b9401000 d65f03c0 1e260000 d65f03c0" "fn old_top w 1 p4*4 1 !vec_case a9bf7bfd 910003fd 2a1f03e1 @0 a8c17bfd d65f03c0"

own_open "old_top" "fn old_vec_case w 2 c4@1:0-0*4,1-4294967295*5 w 0 3dc00000 4eb1b800 34000061 b9401000 d65f03c0 1e260000 d65f03c0" "fn old_top w 1 p4*4 1 !vec_case a9bf7bfd 910003fd 52800021 @0 a8c17bfd d65f03c0"

leaves_holds "old_top" "fn old_vec_case w 2 c4@1:0-0*4,1-4294967295*5 w 0 3dc00000 4eb1b800 34000061 b9401000 d65f03c0 1e260000 d65f03c0" "fn old_top w 1 p4*4 1 !vec_case a9bf7bfd 910003fd 52800021 @0 a8c17bfd d65f03c0"

end A64Safe.PassRow
