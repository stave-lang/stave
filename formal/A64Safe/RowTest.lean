import Lean.Elab.Frontend
import A64Safe.OutRow
import A64Safe.LiveVc
import A64Safe.OutHit
import A64Safe.HeapRow
import A64Safe.HeapEnd
import A64Safe.HeapTac
import A64Run.KnowTable

set_option autoImplicit false

namespace A64Safe.RowTest

open Lean Elab Command A64Run.OutPlan A64Safe.OutRow

def studied (line : String) : Option Verdict :=
  (reqOf line).bind fun r0 =>
    let r := { r0 with strangers := r0.callees ++ r0.strangers, callees := [] }
    if !r.odd.isEmpty then none else
    match planO (askOf r []) with
    | .error _ => none
    | .ok l => some (study1 r l).1

def says (line text : String) : Bool := 2 ≤ ((rowText line).splitOn text).length

def written (line : String) : List String × String × String :=
  match A64Safe.HeapRow.special line with
  | some (t, _) => (t.rows, "open A64Safe.Heap\n" ++ t.lean, t.lean)
  | none => match studied line with
    | some v => ([v.row], v.lean, v.lean)
    | none => (["not lifted"], "", "")

def accepted (env : Environment) (line : String) : IO (Option String) := do
  let (rows, text, t) := written line
  if t == "" then return some ("\n".intercalate rows)
  let (_, log) ← Lean.Elab.process ("set_option linter.unusedVariables false\nset_option maxRecDepth 100000\nopen A64 A64Run\n" ++ text) env {}
  let bad := log.toList.filter (·.severity == .error)
  if bad.isEmpty then return none
  return some (String.join (← bad.mapM (·.toString)))

elab "row_holds " s:str : command => do
  if let some why ← accepted (← getEnv) s.getString then throwError why

elab "row_open " s:str : command => do
  if (← accepted (← getEnv) s.getString).isNone then throwError "Lean accepts it"

def guarded (store last : String) : String :=
  "a9be7bfd %page:1:0 910003fd %memlo:x:1:1:0 f9400022 f9000fe2 " ++ store ++
    " %page:1:0 %memlo:x:1:1:0 f9400fe2 f9400023 eb030042 54000081 52800000 a8c27bfd d65f03c0 @0 $8 #0:0:0" ++ last

row_holds "fn guard_kept w 1 p4*1 1 !__stack_chk_fail a9be7bfd %page:1:0 910003fd %memlo:x:1:1:0 f9400022 f9000fe2 b900001f %page:1:0 %memlo:x:1:1:0 f9400fe2 f9400023 eb030042 54000081 52800000 a8c27bfd d65f03c0 @0 $8 #0:0:0 ?0:1"

row_open "fn guard_not_named w 1 p4*1 1 !__stack_chk_fail a9be7bfd %page:1:0 910003fd %memlo:x:1:1:0 f9400022 f9000fe2 b900001f %page:1:0 %memlo:x:1:1:0 f9400fe2 f9400023 eb030042 54000081 52800000 a8c27bfd d65f03c0 @0 $8 #0:0:0"

row_holds "fn guard_loop w 2 p4@1 w 1 !__stack_chk_fail a9be7bfd %page:2:0 910003fd %memlo:x:2:2:0 f9400043 f9000fe3 34000081 b800441f 71000421 54ffffc1 %page:2:0 %memlo:x:2:2:0 f9400fe3 f9400044 eb040063 54000081 52800000 a8c27bfd d65f03c0 @0 $8 #0:0:0 ?0:1"

row_holds "fn guard_near w 1 w 1 !__stack_chk_fail a9be7bfd %page:8:0 910003fd %memlo:x:9:8:0 f9000fe9 %page:8:0 %memlo:x:9:8:0 f9400fea eb0a0129 54000081 52800000 a8c27bfd d65f03c0 @0 $8 #0:0:0 ?0:0"

#guard says ("fn guard_written w 1 p4*1 1 !__stack_chk_fail " ++ guarded "f900003f" " ?0:1") "a place that has to keep its value"

#guard says ("fn guard_copy_written w 1 x 1 !__stack_chk_fail " ++ guarded "f9000fe0" " ?0:1") "__stack_chk_fail"

row_holds "fn made_and_freed w 0 2 !malloc !free a9bf7bfd 910003fd d2800200 @0 b4000060 b900001f @1 a8c17bfd d65f03c0"

row_holds "fn made_twice w 0 2 !malloc !free a9bf7bfd 910003fd d2800200 @0 @1 d2800200 @0 b4000060 b900001f @1 a8c17bfd d65f03c0"

row_open "fn made_without_test w 0 2 !malloc !free a9bf7bfd 910003fd d2800200 @0 b900001f @1 a8c17bfd d65f03c0"

row_holds "fn guard_beside_block w 0 3 !malloc !free !__stack_chk_fail a9be7bfd %page:8:0 910003fd %memlo:x:8:8:0 f9400109 f9000fe9 d2800200 @0 b4000060 b900001f @1 %page:8:0 %memlo:x:8:8:0 f9400fea f9400109 eb0a0129 54000081 52800000 a8c27bfd d65f03c0 @2 $8 #0:0:0 ?0:1"

row_holds "fn through_a_field w 1 p8*1+0:p4*4 1 !use|a=x;cell=0.0.x;r0:8;r1:16;tidy a9bf7bfd 910003fd @0 a8c17bfd d65f03c0"

row_open "fn past_a_field w 1 p8*1+0:p4*4 1 !use|a=x;cell=0.0.x;r0:8;r1:20;tidy a9bf7bfd 910003fd @0 a8c17bfd d65f03c0"

row_holds "fn text_start w 2 p1*8 p1*8 1 !strncpy a9bf7bfd 910003fd d2800102 @0 a8c17bfd d65f03c0"

row_open "fn text_start_long w 2 p1*8 p1*4 1 !strncpy a9bf7bfd 910003fd d2800102 @0 a8c17bfd d65f03c0"

#guard says "fn text_start_long w 2 p1*8 p1*4 1 !strncpy a9bf7bfd 910003fd d2800102 @0 a8c17bfd d65f03c0" "strncpy is asked to read"

row_holds "fn text_cut w 2 p1*8 t1 1 !strncpy a9bf7bfd 910003fd d2800102 @0 a8c17bfd d65f03c0"

row_open "fn text_cut_over w 2 p1*4 t1 1 !strncpy a9bf7bfd 910003fd d2800102 @0 a8c17bfd d65f03c0"

#guard (tabOf? "=0:f,g:.rodata").isSome
#guard (tabOf? "=0:f,g").isNone
#guard (tabOf? "=0:f,g:").isNone

#guard says "fn past_a_field w 1 p8*1+0:p4*4 1 !use|a=x;cell=0.0.x;r0:8;r1:20;tidy a9bf7bfd 910003fd @0 a8c17bfd d65f03c0" "use is asked to read 20 bytes"

row_holds "fn count_behind_a_pointer w 2 p8*2 p1*64 1 !use|a=xx;cell=0.8.w;r0:16;r1:a2:?lt.a2.65;tidy a9bf7bfd 910003fd @0 a8c17bfd d65f03c0"

row_holds "fn store_by_field w 1 p8*2+8:p4*4 0 f9400408 b9000d1f d65f03c0"

#guard says "fn store_past_field w 1 p8*2+8:p4*4 0 f9400408 b900111f d65f03c0" "store of 4 bytes"

row_holds "fn field_overwritten w 1 p8*2+8:p4*4 0 f900041f f9400408 b9000d1f d65f03c0"
#guard says "fn field_overwritten w 1 p8*2+8:p4*4 0 f900041f f9400408 b9000d1f d65f03c0" "field_overwritten.leaves"
#guard !says "fn field_overwritten w 1 p8*2+8:p4*4 0 f900041f f9400408 b9000d1f d65f03c0" "field_overwritten.outside"

def picks : String := "fn picks x 2 x w 0 %page:8:0 %addlo:8:8:0 12000021 f8615901 d61f0020 $16 #0:0:0 =0:f,g:.rodata"

row_holds "fn leaves_to x 2 x x 0 b4000041 d61f0020 d65f03c0"

#guard says "fn leaves_to x 2 x x 0 b4000041 d61f0020 d65f03c0" "[assume callee:pointer]"

row_holds "fn leaves_to_null x 2 x x 0 d61f0020"
#guard says "fn leaves_to_null x 2 x x 0 d61f0020" "leaves_to_null.leaves"

row_holds "fn leaves_after x 1 x 1 !use a9be7bfd 910003fd f9000bf3 aa0003f3 @0 aa1303e1 f9400bf3 a8c27bfd b4000041 d61f0020 d65f03c0"

#guard (studied "fn leaves_after x 1 x 1 !use a9be7bfd 910003fd f9000bf3 aa0003f3 @0 aa1303e1 f9400bf3 a8c27bfd b4000041 d61f0020 d65f03c0").isSome
#guard (studied "fn leaves_unrestored x 1 x 1 !use a9be7bfd 910003fd f9000bf3 aa0003f3 @0 aa1303e1 d503201f a8c27bfd b4000041 d61f0020 d65f03c0").isNone

#guard (studied "fn leaves_with_frame x 2 x x 0 b4000061 d10043ff d61f0020 d65f03c0").isNone

row_holds "fn picks x 2 x w 0 %page:8:0 %addlo:8:8:0 12000021 f8615901 d61f0020 $16 #0:0:0 =0:f,g:.rodata"

#guard says picks "[assume callee:f callee:g table:fixed:.rodata]"

#guard (reqOf picks).any fun r => r.data.isEmpty && r.tabs.length == 1

row_open "fn picks_past x 2 x w 0 %page:8:0 %addlo:8:8:0 12000421 f8615901 d61f0020 $16 #0:0:0 =0:f,g:.rodata"

def looks (n : String) (last : String := " &!0:.rodata") : String :=
  s!"fn looks_up w 2 w p4*{n} 0 12000808 %page:9:0 %addlo:9:9:0 b8685928 b8685820 d65f03c0 *0100000002000000030000000400000005000000060000000700000008000000 @0:0:0" ++ last

row_holds "fn looks_up w 2 w p4*9 0 12000808 %page:9:0 %addlo:9:9:0 b8685928 b8685820 d65f03c0 *0100000002000000030000000400000005000000060000000700000008000000 @0:0:0 &!0:.rodata"

#guard looks "9" == "fn looks_up w 2 w p4*9 0 12000808 %page:9:0 %addlo:9:9:0 b8685928 b8685820 d65f03c0 *0100000002000000030000000400000005000000060000000700000008000000 @0:0:0 &!0:.rodata"
#guard says (looks "9") "[assume table:fixed:.rodata]" && says (looks "9" "") "[assume table:fixed]"
#guard !says (looks "8") "\topen\t"

row_holds "fn looks_short w 1 p4*1 0 %page:9:0 %addlo:9:9:0 b9400128 b8687800 d65f03c0 *04000000 @0:0:0 &!0:.rodata"

#guard says "fn looks_short w 1 p4*1 0 %page:9:0 %addlo:9:9:0 b9400128 b8687800 d65f03c0 *04000000 @0:0:0 &!0:.rodata" "looks_short.leaves"

end A64Safe.RowTest
