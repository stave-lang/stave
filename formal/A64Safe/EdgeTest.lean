import A64Safe.Main

set_option autoImplicit false

namespace A64Safe.EdgeTest

open A64 A64Run A64Safe

def rows (line : String) : List (Nat × String × String × Bool) :=
  match Main.read [] (line.splitOn " ") with
  | .ok i => (Main.study [] i 300).rows.filterMap fun r => if r.kind == "crosses" then some (((A64Run.hexDigits? (r.addr.drop 3).toString).getD 0) / 4, r.kind, r.verdict, (r.detail.splitOn "border:base").length > 1) else none
  | .error _ => []

def proved (line : String) (pc : Nat) : Bool := (rows line).any (fun r => r.1 == pc && r.2.2.1 == "proved" && !r.2.2.2) && (rows line).all fun r => r.1 != pc || r.2.2.1 == "proved"

def clean (line : String) : Bool := !(rows line).isEmpty && (rows line).all fun r => r.2.2.1 == "proved" && !r.2.2.2

def two := "ok_two w 1 w 0 d10103ff 531f7808 531e740a 71000c1f 290403ff b000109 290003ff 290527e8 290127e8 b000148 290623ea 290223ea 531f7928 531d7009 4b000129 290727e8 290327e8 54000081 52800020 910103ff d65f03c0 12000808 910083e9 910003ea b8685929 b8685948 b090100 910103ff d65f03c0"
def twoAt := "&32:32 &64:32 &* &=4:32:32 &=6:64:32 &=7:32:32 &=8:64:32 &=10:32:32 &=11:64:32 &=15:32:32 &=16:64:32 &=24:32:32 &=25:64:32"

#guard clean s!"{two} {twoAt}"
#guard clean s!"{two} {twoAt.replace " &=6:64:32" ""}" == false && (rows s!"{two} {twoAt.replace " &=6:64:32" ""}").contains (6, "crosses", "unknown", false)
#guard (rows s!"{two} {twoAt.replace "&=6:64:32" "&=6:32:32"}").contains (6, "crosses", "unknown", false)
#guard (rows s!"{two} {twoAt.replace " &=24:32:32" ""}").contains (24, "crosses", "proved", true)
#guard !proved s!"{two} {twoAt.replace "&=24:32:32" "&=24:64:32"}" 24

def assumed (line : String) (pc : Nat) : List String :=
  match Main.read [] (line.splitOn " ") with
  | .ok i => ((Main.study [] i 300).rows.filterMap fun r => if r.kind == "crosses" && ((A64Run.hexDigits? (r.addr.drop 3).toString).getD 0) / 4 == pc then some (Border.assumed r.detail) else none).eraseDups
  | .error _ => []

#guard assumed s!"{two} {twoAt}" 24 == ["; [assume border:debug]"]
#guard assumed s!"{two} {twoAt.replace "&=24:32:32" "&=24:32:32:1"}" 24 == ["; [assume border:source]"] && proved s!"{two} {twoAt.replace "&=24:32:32" "&=24:32:32:1"}" 24
#guard assumed s!"{two} {twoAt.replace "&=24:32:32" "&=24:32:32:2"}" 24 == ["; [assume border:source source:given]"]
#guard (rows s!"{two} {twoAt.replace "&=6:64:32" "&=6:32:32:2"}").contains (6, "crosses", "unknown", false)
#guard !proved s!"{two} {twoAt.replace "&=24:32:32" "&=24:64:32:1"}" 24 && (assumed s!"{two} {twoAt.replace "&=24:32:32" "&=24:64:32:1"}" 24).all (· != "; [assume border:debug]")

def next := "bad_next w 1 w 0 b81e0fff 52800028 5280008a b90013ff b90007e8 3300040a 52800069 b90017e8 52800048 b9000be8 b9001be8 910003e8 b9000fe9 b9001fe9 12000409 b82a5900 910043ea b869594a b8695908 b0a0100 910083ff d65f03c0"
def nextAt := "&16:16 &32:16 &* &=0:32:16 &=3:16:16 &=4:32:16 &=7:16:16 &=9:32:16 &=10:16:16 &=12:32:16 &=13:16:16 &=15:32:16 &=17:16:16 &=18:32:16"

#guard !proved s!"{next} {nextAt}" 15 && proved s!"{next} {nextAt}" 17 && proved s!"{next} {nextAt}" 18

def fix := "bad_fix w 1 w 0 d100c3ff b9002fe0 b9402fe8 b9002fe8 b9000bff 14000001 b9400be8 71002108 54000182 14000001 b9400be8 b9400be9 2a0903ea 910033e9 b82a7928 14000001 b9400be8 11000508 b9000be8 17fffff3 b9402fe8 12000909 910033e8 b8695900 9100c3ff d65f03c0 &4:4 &36:32 &40:4 &* &=1:4:4 &=4:40:4 &=6:40:4 &=10:40:4 &=11:40:4 &=14:36:32 &=16:40:4 &=18:40:4 &=20:4:4 &=23:36:32 &-:2 &-:3"

#guard (rows fix).contains (2, "crosses", "unknown", false) && (rows fix).contains (3, "crosses", "unknown", false) && proved fix 23

def through := "bad_ptr w 1 w 0 d10103ff b9003fe0 910073e8 f9000be8 b9403fe8 f9400be9 b9002128 b9000fff 14000001 b9400fe8 71002108 54000182 14000001 b9400fe8 b9400fe9 2a0903ea 910073e9 b82a7928 14000001 b9400fe8 11000508 b9000fe8 17fffff3 b9403fe8 12000909 910073e8 b8695900 910103ff d65f03c0 &4:4 &36:32 &48:8 &52:4 &* &=1:4:4 &=3:48:8 &=4:4:4 &=5:48:8 &=7:52:4 &=9:52:4 &=13:52:4 &=14:52:4 &=17:36:32 &=19:52:4 &=21:52:4 &=23:4:4 &=26:36:32 &-:6"

#guard (rows through).contains (6, "crosses", "unknown", false) && proved through 26

def read_ok := "read_ok w 1 w 0 d100c3ff b9000fe0 b9400fe0 b9002fe0 b9400fe0 11000400 b9001be0 b9400fe0 11000800 b9002be0 910063e0 f90013e0 f94013e0 b9400000 b9001fe0 b9401fe1 b9402fe0 b000021 b9401be0 b000021 b9402be0 b000020 9100c3ff d65f03c0 &4:4 &8:4 &16:8 &20:4 &24:4 &36:4 &* &=1:36:4 &=2:36:4:2 &=3:4:4:2 &=4:36:4:2 &=6:24:4:2 &=7:36:4:2 &=9:8:4:2 &=11:16:8:2 &=12:16:8:2 &=13:24:4:2 &=14:20:4:2 &=15:20:4:2 &=16:4:4:2 &=18:24:4:2 &=20:8:4:2"
def macro_bad := "macro_bad w 1 w 0 d10083ff b9000fe0 b9400fe0 b9001fe0 b9400fe0 11000400 b90017e0 b9400fe0 11000800 b9001be0 910053e0 91001000 52800081 b9000001 b94017e1 b9401fe0 b000021 b9401be0 b000020 910083ff d65f03c0 &4:4 &8:4 &12:4 &20:4 &* &=1:20:4 &=2:20:4:2 &=3:4:4:2 &=4:20:4:2 &=6:12:4:2 &=7:20:4:2 &=9:8:4:2 &=14:12:4:2 &=15:4:4:2 &=17:8:4:2 &-:13"

#guard (Main.read [] (read_ok.splitOn " ")).toOption.isSome && rows read_ok == [] && rows s!"{read_ok} &-:12" == [(12, "crosses", "unknown", false)]
#guard rows macro_bad == [(13, "crosses", "unknown", false)]

end A64Safe.EdgeTest
