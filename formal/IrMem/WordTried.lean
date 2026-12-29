import IrMem.WordPlan
import IrText.Sample
import IrWf.Real
set_option autoImplicit false

namespace Ir.Opt.Word.Tried

def top : List String := [
  "stave.ir 4 \"x86_64-linux-v2\" release opt",
  "type t0 int u 32",
  "type t1 int u size",
  "type t2 tuple t1 t1 t0",
  "type t3 ref mut t2",
  "type t4 ref mut t0",
  "type t5 int s size",
  "type t6 int u 8",
  "type t7 ptr mut t6",
  "main @6",
  "fn @0 runtime.panic.set_user_site(t0) {",
  "b0(%0: t0):",
  "  %1 = intrinsic.thread_block t1",
  "  %2 = cast t3 %1",
  "  %3 = addr.field t4 %2 2",
  "  store () %3 %0",
  "  ret",
  "}",
  "fn @1 runtime.panic.user_site() -> t0 {",
  "b0():",
  "  %0 = intrinsic.thread_block t1",
  "  %1 = cast t3 %0",
  "  %2 = addr.field t4 %1 2",
  "  %3 = load t0 %2",
  "  ret %3",
  "}",
  "fn @2 app.reads() -> t0 {",
  "b0():",
  "  %0 = call t0 @1",
  "  ret %0",
  "}",
  "fn @3 app.quiet(t0) -> t0 {",
  "b0(%0: t0):",
  "  %1 = add.wrap t0 %0 1",
  "  ret %1",
  "}",
  "fn @4 app.inlined() -> t0 {",
  "b0():",
  "  %0 = intrinsic.thread_block t1",
  "  %1 = cast t3 %0",
  "  %2 = addr.field t4 %1 2",
  "  %3 = load t0 %2",
  "  ret %3",
  "}",
  "fn @5 app.writes() -> t0 {",
  "b0():",
  "  call () @0 5",
  "  ret 0",
  "}",
  "fn @6 app.main(t0) -> t0 {"]

def program (body : List String) : Except String Module :=
  match Read.texts [Read.Sample.text (top ++ body ++ ["}"])] with
  | .ok [M] => .ok M
  | .ok _ => .error "not one text"
  | .error w => .error (toString (repr w))

def told (a b : List String) : String :=
  match program a, program b with
  | .ok A, .ok B =>
    if !(Wf.good A && Wf.good B) then "not well formed" else
    match worded A B with
    | .error s => s
    | .ok w => if !w.plan.check A w.out then "plan refused" else if w.kept.isEmpty then "whole" else "kept"
  | .error s, _ | _, .error s => s

def line (r : String) : String := "  ret " ++ r

def twice : List String := ["b0(%0: t0):", "  call () @0 5", "  %1 = call t0 @3 %0", "  call () @0 6", "  %2 = call t0 @2", line "%2"]
def first : List String := ["b0(%0: t0):", "  %1 = call t0 @3 %0", "  call () @0 6", "  %2 = call t0 @2", line "%2"]
def sunk : List String := ["b0(%0: t0):", "  %1 = call t0 @3 %0", "  %2 = call t0 @2", "  call () @0 6", line "%2"]
def wrong : List String := ["b0(%0: t0):", "  %1 = call t0 @3 %0", "  call () @0 5", "  %2 = call t0 @2", line "%2"]
def early : List String := ["b0(%0: t0):", "  call () @0 6", "  %1 = call t0 @3 %0", "  %2 = call t0 @2", line "%2"]

#guard told twice twice == "whole"
#guard told twice first == "whole"
#guard told twice sunk == "kept"
#guard told twice wrong == "kept"
#guard told twice early == "kept"

def again (mid : List String) : List String := ["b0(%0: t0):", "  call () @0 6", "  %1 = call t0 @3 %0"] ++ mid ++ ["  %3 = call t0 @2", "  ret %3"]
def between : List String := again ["  call () @0 5", "  %2 = call t0 @3 %1", "  call () @0 6"]
def written : List String := again ["  %2 = call t0 @5", "  call () @0 6"]

#guard told between (again ["  %2 = call t0 @3 %1"]) == "whole"
#guard told between (again ["  call () @0 5", "  %2 = call t0 @3 %1"]) == "kept"
#guard told (between.set 1 "  call () @0 7") ((again ["  %2 = call t0 @3 %1"]).set 1 "  call () @0 7") == "kept"
#guard told written (again ["  %2 = call t0 @5"]) == "kept"

def twiceRead : List String := again ["  %2 = call t0 @2", "  call () @0 6"]
def reading (a b : List String) : List String :=
  ["b0(%0: t0):", "  call () @0 6", "  %1 = call t0 @3 %0", "  %2 = call t0 @2"] ++ a ++ ["  %3 = call t0 @3 %2"] ++ b ++ ["  %4 = call t0 @2", line "%4"]
#guard told twiceRead (again ["  %2 = call t0 @2"]) == "whole"
#guard told (twiceRead.set 1 "  call () @0 5") ((again ["  %2 = call t0 @2"]).set 1 "  call () @0 5") == "kept"
#guard told twiceRead ((again ["  %2 = call t0 @2"]).eraseIdx 1) == "kept"
#guard told (reading ["  call () @0 5"] ["  call () @0 6"]) (reading [] []) == "whole"
#guard told (reading ["  call () @0 5"] ["  call () @0 6"]) (reading ["  call () @0 5"] []) == "kept"

def field : List String := ["b0(%0: t0):", "  call () @0 5", "  %1 = call t0 @3 %0", "  call () @0 6", "  %2 = call t0 @4", line "%2"]
#guard told field (field.eraseIdx 1) == "whole"
#guard told field (field.eraseIdx 3) == "kept"

def got : List String := ["b0(%0: t0):", "  call () @0 7", "  %1 = call t0 @1", line "%1"]
#guard told got ["b0(%0: t0):", "  call () @0 7", line "7"] == "whole"
#guard told got ["b0(%0: t0):", "  call () @0 7", line "8"] == "kept"

def chain (k : Nat) : List String := ["  %1 = intrinsic.thread_block t1", "  %2 = add.wrap t1 %1 " ++ toString k, "  %3 = cast t4 %2", "  %4 = load t0 %3"]
def opened (a : List String) (r : String) : List String := ["b0(%0: t0):", "  call () @0 7"] ++ a ++ [line r]
def based : List String := ["  %1 = intrinsic.thread_block t1"]
def fields : List String := ["  %1 = intrinsic.thread_block t1", "  %2 = cast t3 %1", "  %3 = addr.field t4 %2 2", "  %4 = load t0 %3"]
#guard told (opened fields "%4") (opened based "7") == "whole"
#guard told (opened fields "%4") (opened based "8") == "kept"
#guard told (opened fields "%4") (opened [] "7") == "kept"
#guard told (opened (chain 16) "%4") (opened based "7") == "whole"
#guard told (opened (chain 8) "%4") (opened based "7") == "kept"
#guard told (opened (chain 20) "%4") (opened based "7") == "kept"
#guard told (opened (chain 16) "%4") ((opened based "7").eraseIdx 1) == "whole"
#guard told (opened (chain 16 ++ ["  %5 = call t0 @3 %4"]) "%5") (opened (based ++ ["  %2 = call t0 @3 7"]) "%2") == "whole"
#guard told (opened (chain 16 ++ ["  %5 = call t0 @3 %4"]) "%5") (opened based "8") == "kept"
def spoiled (r : String) : List String := ["b0(%0: t0):", "  call () @0 7", "  %1 = call t0 @5", "  %2 = intrinsic.thread_block t1"] ++ (if r == "%5" then ["  %3 = add.wrap t1 %2 16", "  %4 = cast t4 %3", "  %5 = load t0 %4"] else []) ++ [line r]
#guard told (spoiled "%5") (spoiled "%5") == "whole"
#guard told (spoiled "%5") (spoiled "7") == "kept"
#guard told (spoiled "%5") (spoiled "5") == "kept"
#guard told (opened (chain 16 ++ ["  call () @0 9", "  %5 = load t0 %3"]) "%5") (opened (based ++ ["  call () @0 9"]) "9") == "whole"
#guard told (opened (chain 16 ++ ["  call () @0 9", "  %5 = load t0 %3"]) "%5") (opened (based ++ ["  call () @0 9"]) "7") == "kept"
#guard told (opened ["  %1 = cast t1 %0", "  %2 = add.wrap t1 %1 16", "  %3 = cast t4 %2", "  %4 = load t0 %3"] "%4") (opened [] "7") == "kept"

def far (one two : String) : List String :=
  based ++ ["  %2 = cast t1 %1", "  %3 = " ++ one, "  %4 = " ++ two, "  %5 = cast t1 %4", "  %6 = cast t4 %5"]
def round : List String := far "add.wrap t1 %2 20" "add.wrap t1 %3 18446744073709551612"
def back : List String := far "add.wrap t1 %2 20" "sub.wrap t1 %3 4"
def under : List String := far "sub.wrap t1 %2 4" "add.wrap t1 %3 20"
def beyond : List String := far "add.wrap t1 %2 20" "sub.wrap t1 %3 8"
def signed : List String :=
  based ++ ["  %2 = cast.wrap t5 %1", "  %3 = add.wrap t5 %2 20", "  %4 = add.wrap t5 %3 -4", "  %5 = cast.wrap t1 %4", "  %6 = cast t4 %5"]
def ways : List (List String) := [round, back, under]
def readBack : List String := ["  %7 = load t0 %6"]
def asked : List String := ["  %7 = call t0 @1"]
def poke : List String := ["  store () %6 9"]

#guard ways.all fun w => told (opened (w ++ readBack) "%7") (opened based "7") == "whole"
#guard ways.all fun w => told (opened (w ++ readBack) "%7") (opened based "8") == "kept"
#guard told (opened (beyond ++ readBack) "%7") (opened based "7") == "kept"
#guard (signed :: ways).all fun w => told (opened (w ++ poke ++ readBack) "%7") (opened (w ++ poke) "7") == "kept"
#guard (signed :: ways).all fun w => told (opened (w ++ poke ++ asked) "%7") (opened (w ++ poke) "7") == "kept"
#guard (signed :: ways).all fun w => told (opened (w ++ poke ++ ["  call () @0 7"] ++ asked) "%7") (opened (w ++ poke ++ ["  call () @0 7"]) "7") == "whole"

def wiped (n : String) : List String := based ++ ["  %2 = sub.wrap t1 %1 8", "  %3 = cast t7 %2", "  intrinsic.fill_bytes () %3 0 " ++ n]
#guard told (opened (wiped "32" ++ ["  %4 = call t0 @1"]) "%4") (opened (wiped "32") "7") == "kept"

def nameless (b : List String) : Option Bool :=
  match program b with
  | .ok A => match worded A A with
    | .ok w =>
      let P := { w.plan with spots := (Array.range A.fns.size).map fun q => (A.body? q).bind (spotsIn w.plan A.tab.types) }
      let Q := { P with names := P.names.map fun _ => [] }
      if P.spotsOk A 6 then some (Q.spotsOk A 6) else none
    | .error _ => none
  | .error _ => none
#guard nameless (opened (round ++ poke ++ readBack) "%7") == some false
#guard nameless (opened (beyond ++ poke) "0") == some true

def fork (l r : List String) : List String :=
  ["b0(%0: t0):", "  switch %0 0:b1() _:b2()", "b1():"] ++ l ++ ["  br b3()", "b2():"] ++ r ++ ["  br b3()", "b3():", "  %1 = call t0 @2", line "%1"]
#guard told (fork ["  call () @0 5"] ["  call () @0 6"]) (fork ["  call () @0 5"] ["  call () @0 6"]) == "whole"
#guard told (fork ["  call () @0 5"] ["  call () @0 6"]) (fork ["  call () @0 5"] []) == "kept"

def passing (top : String) (more : List String) : List String :=
  ["b0(%0: t0):", "  call () @0 5", top, "b1():", "  br b2(7)", "b2(%1: t0):", line "%1"] ++ more
def direct : List String := passing "  switch %0 0:b1() _:b2(%0)" []
#guard told direct direct == "whole"
#guard told direct (passing "  switch %0 0:b1() _:b3()" ["b3():", "  br b2(%0)"]) == "whole"
#guard told direct (passing "  switch %0 0:b3() _:b2(%0)" ["b3():", "  br b1()"]) == "whole"
#guard told direct (passing "  switch %0 0:b1() _:b3()" ["b3():", "  br b2(8)"]) == "kept"
#guard told direct (passing "  switch %0 0:b1() _:b3()" ["b3():", "  br b1()"]) == "kept"
def doubled : List String := passing "  switch %0 0:b1() 1:b1() _:b2(%0)" []
#guard told doubled (passing "  switch %0 0:b1() 1:b3() _:b2(%0)" ["b3():", "  br b1()"]) == "whole"
#guard told doubled (passing "  switch %0 0:b1() 1:b3() _:b2(%0)" ["b3():", "  br b2(%0)"]) == "kept"
#guard told direct (passing "  switch %0 0:b1() _:b3()" ["b3():", "  call () @0 6", "  br b2(%0)"]) == "kept"
#guard told direct (passing "  switch %0 0:b1() _:b3()" ["b3():", "  %2 = call t0 @5", "  br b2(%0)"]) == "kept"
#guard told direct (passing "  switch %0 0:b1() _:b3()" ["b3():", "  ret %0"]) == "kept"
#guard told direct (passing "  switch %0 1:b1() _:b3()" ["b3():", "  br b2(%0)"]) == "kept"
#guard told direct (passing "  switch %0 0:b1() _:b3()" ["b3():", "  br b4()", "b4():", "  br b2(%0)"]) == "kept"
#guard told (passing "  switch %0 0:b1() _:b3()" ["b3():", "  br b2(%0)"]) direct == "kept"

def merged (first arg : String) (rest : List String) : List String :=
  ["b0(%0: t0):", "  call () @0 5", "  %1 = call t0 @3 %0", "  switch %0 0:b1() _:b2" ++ first, "b1():", "  br b2" ++ arg] ++ rest
def carried : List String := ["b2(%2: t0):", "  %3 = call t0 @3 %2", "  switch %3 0:b3() _:b4()", "b3():", "  ret %2", "b4():", "  ret %3"]
def shared (u v : String) : List String := ["b2():", "  %2 = call t0 @3 " ++ u, "  switch %2 0:b3() _:b4()", "b3():", "  ret " ++ v, "b4():", "  ret %2"]
#guard told (merged "(%1)" "(%1)" carried) (merged "(%1)" "(%1)" carried) == "whole"
#guard told (merged "(%1)" "(%1)" carried) (merged "()" "()" (shared "%1" "%1")) == "whole"
#guard told (merged "(%1)" "(%1)" carried) (merged "()" "()" (shared "%0" "%1")) == "kept"
#guard told (merged "(%1)" "(%1)" carried) (merged "()" "()" (shared "%1" "%0")) == "kept"
#guard told (merged "(%1)" "(%0)" carried) (merged "()" "()" (shared "%1" "%1")) == "kept"
#guard told (merged "(%0)" "(%1)" carried) (merged "()" "()" (shared "%1" "%1")) == "kept"
#guard told (merged "(%1)" "(7)" carried) (merged "()" "()" (shared "%1" "%1")) == "kept"
#guard told (merged "(%1)" "(%1)" carried) ((merged "()" "()" (shared "%1" "%1")).set 2 "  %1 = call t0 @5") == "kept"

def before (k : String) (b : List String) : List String := b.insertIdx 1 ("  call () @0 " ++ k)
def last (b : List String) : List String := b.dropLast.dropLast ++ ["  call () @0 6"] ++ b.drop (b.length - 2)
#guard told (before "6" (last (fork ["  call () @0 5"] []))) (before "6" (fork [] [])) == "whole"
#guard told (before "6" (last (fork ["  call () @0 5"] []))) (before "6" (fork ["  call () @0 5"] [])) == "kept"

def indirect : List String := ["b0(%0: t0):", "  call () @0 5", "  %1 = call t0 @3 %0", "  call () @0 6", "  %2 = call.ind t0 @2", line "%2"]
#guard told indirect (indirect.eraseIdx 1) == "whole"
#guard told indirect (indirect.eraseIdx 3) == "kept"

end Ir.Opt.Word.Tried
