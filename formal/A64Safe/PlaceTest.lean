import A64Safe.OutRow

set_option autoImplicit false

namespace A64Safe.PlaceTest

open A64 A64Run A64Safe OutRow

def rows (line : String) : List (List String) := match (reqOf line).bind fun r => match A64Run.OutPlan.planO (askOf r []) with
    | .ok l => some (r, l)
    | .error _ => none with
  | some (r, l) => let (v, acc) := study1 r l; (acc ++ [v.row]).map fun s => ((s.splitOn "\t").drop 1).take 3
  | none => []

def whole (line : String) : Bool := (rows line).contains ["", "whole", "open"]

def shut (line : String) : List String := (rows line).filterMap fun r => if r[1]? == some "crosses" && r[2]? != some "open" then r[0]? else none

def set_ok := "fn old_set_ok w 1 w 1 !memset d10103ff a9037bfd 9100c3fd b81fc3a0 b85fc3a8 b90013e8 910053e0 f90007e0 2a1f03e1 d2800302 @0 f94007e8 b85fc3a9 528000cb 1acb092a 1b0b7d4a 6b0a0129 b8695908 b94013e9 b090100 a9437bfd 910103ff d65f03c0 &20:4 &44:24 &48:4 &* &@10:0:44:24:1 &=1:16:16 &=3:20:4 &=4:20:4:1 &=5:48:4:1 &=7:56:8:1 &=11:56:8:1 &=12:20:4:1 &=17:44:24 &=18:48:4:1 &=20:16:16"
def set_bad := "fn old_set_bad w 1 w 1 !memset d10083ff a9017bfd 910043fd b81fc3a0 b85fc3a8 52800069 1b097d08 b9000be8 910013e0 2a1f03e1 d2800102 @0 b94007e8 b9400be9 b090100 a9417bfd 910083ff d65f03c0 &20:4 &24:4 &28:4 &* &@11:0:28:4:1 &=1:16:16 &=3:20:4 &=4:20:4:1 &=7:24:4:1 &=12:28:4 &=13:24:4:1 &=15:16:16"
def one_ok := "fn old_one_ok w 1 w 1 !memset d10083ff a9017bfd 910043fd b81fc3a0 910023e0 2a1f03e1 d2800082 @0 b9400be8 b85fc3a9 b090100 a9417bfd 910083ff d65f03c0 &20:4 &24:4 &@7:0:24:4:1"
def one_bad := "fn old_one_bad w 1 w 1 !memset d10083ff a9017bfd 910043fd b81fc3a0 b85fc3a8 b9000be8 910013e0 2a1f03e1 d2800102 @0 b94007e8 b9400be9 b090100 a9417bfd 910083ff d65f03c0 &20:4 &24:4 &28:4 &@9:0:28:4:1"

def bare (line : String) : String := " ".intercalate ((line.splitOn " ").filter fun w => !w.startsWith "&")

#guard whole set_ok && shut set_ok == [] && (rows set_ok).any (·.contains "crosses")
#guard shut (set_ok.replace " &@10:0:44:24:1" "") == ["+0x28"]
#guard shut (set_ok.replace "&@10:0:44:24:1" "&@10:1:44:24:1") == ["+0x28"]
#guard shut (set_ok.replace "&@10:0:44:24:1" "&@9:0:44:24:1") == ["+0x28"]
#guard shut (set_ok.replace "&@10:0:44:24:1" "&@10:0:44:20:1") == ["+0x28"]
#guard shut (set_ok.replace "&@10:0:44:24:1" "&@10:0:40:24:1") == ["+0x28"]
#guard shut (set_ok.replace "&@10:0:44:24:1" "&@10:0:44:24 &@10:0:48:4") == ["+0x28"]
#guard shut (set_ok.replace "&@10:0:44:24:1" "&@10:0:44:24") == []
#guard whole set_bad && shut set_bad == ["+0x2c"]
#guard shut (set_bad.replace "&@11:0:28:4:1" "&=11:28:8") == ["+0x2c"]
#guard whole one_ok && shut one_ok == []
#guard whole one_bad && shut one_bad == ["+0x24"]
#guard whole (bare one_ok) && shut (bare one_ok) == ["+0x1c"]

def reader (s : A64Run.Size) (o : E) : List SBlk :=
  [⟨[.move (.deal 8 1 { name := "f", args := [.x, .w], spans := [{ at_ := 0, size := s }] } 0 [.own 32 o, .val .w (.var .w 0)])], .ret (.lit 0)⟩]

#guard All.lends (reader (.lit 16) (.lit 8)) == [(8, 0, some (8, 24))]
#guard All.lends (reader (.arg 1) (.lit 8)) == [(8, 0, none)]
#guard All.lends (reader (.lit 4) (.bin .add (.lit 8) (.shi .lsl (.var .x 0) 2))) == [(8, 0, none)]

end A64Safe.PlaceTest
