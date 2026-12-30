import A64Safe.OutRow
import A64Safe.SumText

set_option autoImplicit false

namespace A64Safe.FixedTest

open A64 A64Run A64Safe OutRow

def lifted (line : String) : Option (Req × A64Run.OutPlan.OLifted) := (reqOf line).bind fun r => match A64Run.OutPlan.planO (askOf r []) with
  | .ok l => some (r, l)
  | .error _ => none

def writes (line : String) : Option (List Nat) := (lifted line).map fun (r, l) => Fixed.writes l r.args.length r.globs.length r.still

def rows (line : String) : List (List String) := match lifted line with
  | some (r, l) => let (v, acc) := study1 r l; (acc ++ [v.row]).map fun s => ((s.splitOn "\t").drop 1).take 3
  | none => []

def reads := "fn old_w_ok w 2 p4*8 w 0 12000829 %page:10:0 %addlo:10:10:0 aa0003e8 b9400000 b8695949 b9000509 d65f03c0 *0100000002000000030000000400000005000000060000000700000008000000 @0:0:0 ^0:4:0:32:0"
def stores := ("fn old_w_loop_bad w 2 p4*8 w 0 b9400008 aa1f03e9 %page:10:0 %addlo:10:10:0 b869694b 91001129 7100813f b0b0108 b9000008 54ffff61 2a0803e0 d65f03c0 *0100000002000000030000000400000005000000060000000700000008000000 @0:0:0 ^0:4:0:32:0".replace "b869694b" "b8296948").replace " b0b0108 " " 11000508 "

#guard writes reads == some []
#guard writes stores == some [4]
#guard writes (stores.replace "b8296948" "b8696948") == some []
#guard writes ((stores.replace "@0:0:0" "#0:0:0").replace "*0100000002000000030000000400000005000000060000000700000008000000" "$32") == some []
#guard writes (((stores.replace "@0:0:0" "#0:0:0").replace "*0100000002000000030000000400000005000000060000000700000008000000" "$32") ++ " &!0") == some [4]
def whole (line : String) : Option Req := (reqOf (line.replace "^0:4:0:32:0" "^0:4:4:40:0")).map fun r => r.widen 4

#guard OutRow.joined [(1, [2#8]), (0, [1#8])] == [1#8, 2#8] && OutRow.joined [(4, [1#8])] == [] && OutRow.joined [(0, [1#8]), (4, [2#8])] == [1#8]
#guard (whole reads).any fun r => r.globs == [40] && r.datas == [] && r.solid == [] && r.still == [0]
#guard ((reqOf reads).map fun r => { r.widen 4 with globs := [40] }).any fun r => r.datas.length == 1 && r.solid == []
#guard ((reqOf reads).map fun r => { r with fixed := true }).any fun r => r.solid == [0] && r.fixedNames == ["table:fixed"]
#guard ((reqOf (reads ++ " &!0:.rodata")).map fun r => { r with fixed := true }).any fun r => r.fixedNames == ["table:fixed:.rodata"] && r.placeOf 0 == " in .rodata"
def placed := reads.replace "^0:4:0:32:0" "^0:4:4:40:1 ^=4:00000000010000000200000003000000040000000500000006000000070000000800000000000000 &!0:.rodata"
def joinedTo (line : String) : Option (Req × String) := (lifted line).map fun (r, l) => (r, (study1 r l).1.row)

#guard ((reqOf placed).map fun r => r.widen 4).any fun r => r.datas.map (fun p => (p.1, p.2.length)) == [(0, 40)] && r.names == ["globals:section"] && r.hazy == []
#guard ((reqOf (placed.replace "000000 &!0" " &!0")).map fun r => r.widen 4).any fun r => r.datas == [] && r.hazy == [0]
#guard (reqOf reads).any fun r => r.names == [] && r.hazy == []
#guard (reqOf (reads ++ " &?table:fixed:.rodata &?globals")).any fun r => r.names == ["table:fixed:.rodata", "globals"] && r.edges.isEmpty && r.strays == []
#guard (joinedTo placed).any fun p => (p.2.splitOn "[assume globals:section]").length == 2

def reached (why : String) (a n : Nat) : Option Nat := (reqOf (reads.replace "^0:4:0:32:0" "^0:4:4:40:1")).bind fun r =>
  r.crossed { heads := #[], bad := some (0, { as := [], bufs := #[(2, 4096#64, 32)] }, { pc := 0, a := BitVec.ofNat 64 a, n := n, st := false, why := why }, 0) }

#guard reached "" 4128 4 == some 4 && reached "" 4128 8 == none && reached "" 4091 1 == none && reached "" 4092 4 == some 4
#guard reached "snprintf" 4128 261 == some 4 && reached "snprintf" 4132 1 == none

def zeroText (g : String) : String := s!"def f.zeros (g0 : BitVec 64) : A64Safe.Zeros := [(a1, g1.toNat), ({g}, 32)]\n\ntheorem f.outside (hz : A64Safe.ZerosHold (f.zeros g0) M)"

#guard (reqOf (reads ++ " &!0:.rodata")).any fun r => r.zeroNames (zeroText "g0") == ["table:fixed:.rodata"] && r.zeroNames (zeroText "a0") == [] && r.zeroNames ((zeroText "g0").replace "ZerosHold" "") == []

def heaped := "f\t+0x8\toutside\tinput\t\tload of 4 bytes at g0 + 20 with a0 -> object; seen in a run of the model, no theorem\n"

#guard stamped "fn f w 0 0 d65f03c0 $16 #0:0:0" heaped == heaped
#guard stamped "fn f w 0 0 d65f03c0 $16 #0:0:0 ^0:4:0:40:1" heaped == "f\t+0x8\toutside\tunknown\t\tload of 4 bytes at g0 + 20 with a0 -> object; the border of that variable is a guess, so it decides nothing; [assume globals:section]\n"
#guard stamped "fn f w 0 0 d65f03c0 $16 #0:0:0 ^0:4:0:40:1" (heaped.replace " at g0" " at a0") == (heaped.replace " at g0" " at a0").replace "\n" "; [assume globals:section]\n"
#guard ((stamped "fn f w 0 0 d65f03c0 $16 #0:0:0 &!0:.rodata" (heaped.replace " at g0" " at a0")).splitOn "\tunknown\t").length == 2
#guard stamped "fn f w 0 0 d65f03c0 $16 #0:0:0 =0:f,g:.rodata &!0:.rodata" heaped == heaped

def dark (tail : String) : List String := match lifted s!"fn f w 1 w 0 71000c1f 54000108 %page:1:0 %addlo:1:1:0 b8605821 %page:2:1 %addlo:2:2:1 b8616840 d65f03c0 52800000 d65f03c0 {tail}" with
  | some (r, l) => (((study1 r l).1.row.splitOn "\t").drop 1).take 3
  | none => []

#guard (dark "$16 $16 #0:0:0 #1:1:0")[2]? == some "input"
#guard (dark "$16 $16 #0:0:0 #1:1:0 &!0:.data.rel.ro")[2]? == some "unknown"
#guard (dark "$16 $16 #0:0:0 #1:1:0 &!1:.data.rel.ro")[2]? == some "input"

#guard (rows stores).contains ["+0x10", "table_write", "unknown"] && !(rows reads).any fun r => r[1]? == some "table_write"

def inside := "fn old_l_ok w 2 p4*4 w 0 d10083ff aa1f03e8 910043e9 910003ea b868780b b8287948 b828792b 91000508 f100111f 54ffff61 12000428 910043e9 910003ea b8685929 b8685948 b090100 910083ff d65f03c0 &16:16 &32:16 &* &=5:32:16 &=6:16:16 &=13:16:16 &=14:32:16"
def next := "fn old_l_bad w 2 p4*4 w 0 d10083ff aa1f03e8 910043e9 910003ea b868780b b8287948 b828792b 91000508 f100111f 54ffff61 12000428 910043e9 910003eb 1100050a b8685928 b86a5969 b080120 910083ff d65f03c0 &16:16 &32:16 &* &=5:32:16 &=6:16:16 &=14:16:16 &=15:32:16"
def fixed_ := "fn old_l_fix_bad w 2 p4*4 w 0 d10083ff f9000fe0 b90017e1 f9400fe8 b9400108 b90017e8 b90003ff 14000001 b94003e8 71001108 540001c2 14000001 f9400fe8 b94003e9 b8697908 b94003e9 2a0903ea 910013e9 b82a7928 14000001 b94003e8 11000508 b90003e8 17fffff1 b94017e8 12000509 910013e8 b8695900 910083ff d65f03c0 &8:8 &12:4 &28:16 &32:4 &* &=1:8:8 &=2:12:4 &=3:8:8 &=6:32:4 &=8:32:4 &=12:8:8 &=13:32:4 &=15:32:4 &=18:28:16 &=20:32:4 &=22:32:4 &=24:12:4 &=27:28:16 &-:5"

def crosses (line : String) : List (List String) := (rows line).filter fun r => r[1]? == some "crosses"

def based (line : String) : List String := match lifted line with
  | some (r, l) => (study1 r l).2.filterMap fun s => if (s.splitOn "border:base").length > 1 then ((s.splitOn "\t").drop 1).head? else none
  | none => []

#guard (crosses inside).length == 4 && (crosses inside).all (·[2]? == some "open") && (rows inside).any (·.contains "whole")
#guard (crosses next).any fun r => r[0]? == some "+0x3c" && r[2]? != some "open"
#guard based inside == [] && based (inside.replace " &=13:16:16" "") == ["+0x34"]
def assumed (line : String) : List String := match lifted line with
  | some (r, l) => (study1 r l).2.filterMap fun s => if (s.splitOn "\tcrosses\t").length > 1 then some (Border.assumed s) else none
  | none => []

#guard (assumed inside).eraseDups == ["; [assume border:debug]"]
#guard (assumed (inside.replace "&=13:16:16" "&=13:16:16:2")).eraseDups.length == 2 && (assumed (inside.replace "&=13:16:16" "&=13:16:16:2")).contains "; [assume border:source source:given]"
#guard (crosses (inside.replace "&=13:16:16" "&=13:32:16:1")).any fun r => r[0]? == some "+0x34" && r[2]? != some "open"
#guard (crosses fixed_).contains ["+0x14", "crosses", "unknown"]

def settled (line : String) : List String := match reqOf line with
  | some r => ((sumRow r).1.splitOn "\t").drop 1 |>.take 3
  | none => []

def guessed_ := "fn old_digits w 2 w p1*11 0 d10043ff 529999a9 910003e6 d2800024 72b99989 d503201f d503201f d503201f 9ba97c03 8b0400c8 2a0003e7 aa0403e5 91000484 d363fc63 b030862 4b020402 2a0303e0 1100c042 381ff102 710024ff 54fffe88 510004a0 aa0103e3 8b0000c0 39400004 eb06001f 38001464 d1000400 54ffff81 3825683f 2a0503e0 910043ff d65f03c0 &16:10"

#guard (settled guessed_)[2]? != some "input"
#guard settled "fn old_halves w 2 w w 0 1ac10800 d65f03c0" == ["+0x0", "div0", "input"]
#guard settled "fn old_shares w 1 w 1 !other a9bf7bfd 910003fd @0 52800141 1ac00820 a8c17bfd d65f03c0" == ["+0x10", "div0", "unknown"]

end A64Safe.FixedTest
