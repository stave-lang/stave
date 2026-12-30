import A64Safe.OutRow
import A64Safe.LiveVc

set_option autoImplicit false
set_option maxRecDepth 100000

namespace A64Safe.AimTest

open A64 A64Run A64Run.OutPlan A64Safe.OutRow A64Safe.Aim

def quietW : String := "a=w;tidy"

def called (args : String) (code said : String) : String := s!"fn old_f w {args} 0 a9bf7bfd 910003fd {code} 11000400 a8c17bfd d65f03c0 {said}"

def pinned (l : String) : List (Nat × Src) := ((reqOf l).map (·.held)).getD []

def pinNames (l : String) : List String := ((reqOf l).map fun r => (r.deals.filter fun p => p.1 ≥ regBase).map (·.2.name)).getD []

def byArg : String := "&a1|pointer:(u32)->u32|" ++ quietW

#guard pinned (called "2 w f" "d63f0020" byArg) == [(regBase + 2, .arg 1)]
#guard pinNames (called "2 w f" "d63f0020" byArg) == ["pointer:(u32)->u32"]
#guard pinned (called "2 w x" "d63f0020" byArg) == [(regBase + 2, .arg 1)]
#guard pinned (called "2 w f" "d63f0020" "") == []
#guard pinned (called "2 x f" "d63f0000" byArg) == []
#guard pinned (called "2 w f" "91001021 d63f0020" byArg) == []
#guard pinned (called "3 w f f" "7100001f 9a820021 d63f0020" byArg) == []
#guard pinned (called "2 p8*1 f" "f9400002 d63f0040" byArg) == []
#guard pinned (called "2 w f" "aa0103e8 d63f0100" byArg) == [(regBase + 3, .arg 1)]
#guard pinned (called "2 w f" "aa0103e8 d63f0020 d63f0100" byArg) == []

def hook (code said : String) (args : String := "2 w w") : String :=
  s!"fn old_f w {args} 0 a9bf7bfd 910003fd %page:2:0 %addlo:2:2:0 {code} 11000400 a8c17bfd d65f03c0 $64 #0:0:0 {said}"

def byCell : String := "&g0|pointer:hook|" ++ quietW

#guard pinned (hook "92400803 f8637841 d63f0020" byCell) == [(regBase + 6, .cell 0)]
#guard pinned (hook "f9400841 d63f0020" byCell) == [(regBase + 5, .cell 0)]
#guard pinned (hook "92400803 f8637841 d63f0020" "") == []
#guard pinned (hook "92400803 f8637841 d63f0020" ("&g1|pointer:hook|" ++ quietW)) == []
#guard pinned (hook "f8404041 d63f0020" byCell) == []
#guard pinned (hook "f9000843 f9400841 d63f0020" byCell) == []
#guard pinned (hook "f9000003 f9400841 d63f0020" byCell "2 p8*1 w") == []

def again (r : String) : String := s!"f9400841 {r} %page:2:0 %addlo:2:2:0 f9400841 d63f0020"

#guard pinned (hook (again "d63f0020") byCell) == [(regBase + 5, .cell 0), (regBase + 9, .cell 0)]
#guard pinned (hook (again "d63f0060") byCell) == []
#guard pinned (hook (again "d63f0020") "&g0|pointer:hook|a=w") == []
#guard pinned (hook (again "d63f0020") "&g0|pointer:hook|a=x;w0:8;tidy") == []

#guard ((reqOf (hook "f9400841 d63f0020" byCell)).map fun r => ({ r with areas := [⟨0, 4, 0, 64, false⟩] }.widen 4).deals.length) == some 0
#guard ((reqOf (called "2 w f" "d63f0020" byArg)).map fun r => ({ r with areas := [⟨0, 4, 0, 64, false⟩], globs := [64] }.widen 4).deals.length) == some 1

def said (l : String) : List String :=
  let row := (rowText l).splitOn "[assume "
  (row.drop 1).flatMap fun t => ((t.splitOn "]").headD "").splitOn " "

#guard said (called "2 w f" "d63f0020" byArg) == ["pointer:(u32)->u32", "not_null:a1"]
#guard said (called "2 w f" "d63f0020" "") == ["callee:pointer", "not_null:a1"]
#guard said (called "2 x f" "d63f0000" byArg) == ["callee:pointer"]

def found (l : String) : List String := ((rowText l).splitOn "\n").map fun t => ((t.splitOn "\t").getD 3 "")

#guard found (called "2 w f" "d63f0020" byArg) == ["open"]
#guard found (called "2 w x" "d63f0020" byArg) == ["input"]

def calls (args deal code : String) : String := s!"fn old_f x {args} 1 !{deal} a9bf7bfd 910003fd {code} a8c17bfd d65f03c0"

def sums : String := "given:ext_sum|a=xx;r0:a1;tidy"

def reads : String := "given:ext_read|a=xx;w0:a1:fmul.ret.sub.1.min.1.sub.ret.a1;ret=signed.x.a1;tidy"

#guard found (calls "2 p1@1 x" sums "@0") == ["open"]
#guard said (calls "2 p1@1 x" sums "@0") == ["given:ext_sum"]
#guard found (calls "2 p1@1 x" sums "91000421 @0") == ["input"]
#guard found (calls "2 p1@1 x" sums "91000400 @0") == ["input"]
#guard found (calls "2 p1*8 x" sums "@0") == ["input"]
#guard found (calls "2 p1@1 x" reads "@0") == ["open"]
#guard found (calls "2 p1@1 x" reads "91000421 @0") == ["input"]
#guard found (calls "2 p1*8 x" reads "@0") == ["input"]

def guarded (branch : String) : String := s!"fn old_f x 3 p1@1 x x 1 !given:ext_fail|gone a9bf7bfd 910003fd eb01005f {branch} 38626800 a8c17bfd d65f03c0 @0"

#guard found (guarded "54000082") == ["open"]
#guard said (guarded "54000082") == ["given:ext_fail"]
#guard found (guarded "54000088") == ["input"]

def prints (args deal code : String) : String := calls args ("snprintf|a=xxxx;w0:a1:f0;r2:t2:z;" ++ deal ++ ";tidy") (code ++ " %page:2:0 %addlo:2:2:0 @0") ++ " *257300 @0:0:0"

#guard found (prints "2 p1*16 t1" "r3:t3:z;apart=0-1,0-2" "aa0103e3 d2800201") == ["open"]
#guard said (prints "2 p1*16 t1" "r3:t3:z;apart=0-1,0-2" "aa0103e3 d2800201") == ["contract:snprintf", "ends:a1", "objects:apart", "table:fixed"]
#guard said (prints "2 p1*16 t1" "r3:t3:z;apart=0-1,0-2" "aa0103e3 d2800201" ++ " &!0:.rodata") == ["contract:snprintf", "ends:a1", "objects:apart", "table:fixed:.rodata"]
#guard found (prints "1 t1" "r3:t3:z;apart=0-1,0-2" "aa0003e3 d2800021") == ["input"]
#guard found (prints "1 t1" "r3:t3:z;apart=0-1" "aa0003e3 d2800021") == ["open"]
#guard found (prints "2 p1*16 p1*4" "r3:4:u;apart=0-1,0-2" "aa0103e3 d2800201") == ["open"]
#guard found (prints "2 p1*16 p1*3" "r3:4:u;apart=0-1,0-2" "aa0103e3 d2800201") == ["input"]
#guard said (prints "2 p1*16 t1" "r3:t3:z;apart=0-1,0-2;ret=is.w.4294967296" "aa0103e3 d2800201") == ["callee:snprintf", "ends:a1"]

def counted (text ret load : String) : String :=
  s!"fn old_f w 2 p1*16 w 1 !snprintf|a=xxxw;w0:a1:f0;r2:t2:z;apart=0-1;{ret};tidy a9be7bfd 2a0103e3 %page:2:0 910003fd %addlo:2:2:0 f9000bf3 aa0003f3 d2800201 @0 8b20c260 f9400bf3 {load} a8c27bfd d65f03c0 *{text} @0:0:0 &!0:.rodata"

#guard found (counted "257500" "ret=between.w.1.10" "385ff000") == ["open"]
#guard found (counted "257500" "ret=between.w.1.10" "385fe000") == ["input"]
#guard found (counted "257500" "ret=upto.w.10" "385ff000") == ["unknown"]
#guard found (counted "257500" "ret=is.w.4294967295" "385ff000") == ["unknown"]
#guard found (counted "252e307500" "ret=upto.w.10" "385ff000") == ["input"]
#guard found (counted "25387500" "ret=between.w.8.10" "385f8000") == ["open"]
#guard found (counted "25387500" "ret=between.w.8.10" "385f7000") == ["input"]
#guard found (counted "252a7500" "ret=any" "385ff000") == ["unknown"]

def tab (code names : String) : String :=
  s!"fn old_f w 2 w w 0 a9bf7bfd 910003fd %page:2:0 %addlo:2:2:0 {code} 11000400 a8c17bfd d65f03c0 $16 #0:0:0 {names}"

#guard said (tab "92400003 f8637841 d63f0020" "=0:one,two:.rodata") == ["callee:one", "callee:two", "table:fixed:.rodata"]
#guard said (tab "f9400041 d63f0020" "=0:one,two:.rodata") == ["callee:one", "callee:two", "table:fixed:.rodata"]


def spilled (code names : String) : String :=
  s!"fn old_f w 2 w w 0 a9be7bfd 910003fd b90013e1 %page:2:0 %addlo:2:2:0 {code} b94013e1 d63f0040 11000400 a8c27bfd d65f03c0 $16 #0:0:0 {names}"

#guard found (spilled "92400003 f8637842" "=0:one,two:.rodata") == ["open"]
#guard said (spilled "92400003 f8637842" "=0:one,two:.rodata") == ["callee:one", "callee:two", "table:fixed:.rodata"]
#guard found (spilled "92400003 f8637842" "") == ["unknown"]
#guard found (spilled "92400403 f8637842" "=0:one,two:.rodata") == ["input"]
#guard found (spilled "f8404042" "=0:one,two:.rodata") == ["unknown"]

open A64Safe in
example {B : Bufs} {I : Nat → List Val → Prop} (h : BodyT B I [(4096#64, 16)] (.callP .x (outBase + 6) [(.x, .lit 4100)] (.jump 1 [(.x, .var .x 0)])) 0 (fun _ => .x 0#64) [] []) : ∀ v : BitVec 64, v.toNat < 2 ^ 64 → I 1 [.x v] :=
  fun v hv => h.2 v ⟨fun _ h8 => absurd h8 (by decide), trivial⟩ hv

#guard nameOf "given:ext_get" == "given:ext_get"
#guard nameOf "memcpy" == "contract:memcpy"
#guard nameOf "given" == "contract:given"
#guard nameOf "pointer:(u32, u8)->u32" == "pointer:(u32,_u8)->u32"
#guard Aim.bare "given:ext_fail" == "ext_fail"
#guard Aim.bare "abort" == "abort"

end A64Safe.AimTest
