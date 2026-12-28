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

def fork (l r : List String) : List String :=
  ["b0(%0: t0):", "  switch %0 0:b1() _:b2()", "b1():"] ++ l ++ ["  br b3()", "b2():"] ++ r ++ ["  br b3()", "b3():", "  %1 = call t0 @2", line "%1"]
#guard told (fork ["  call () @0 5"] ["  call () @0 6"]) (fork ["  call () @0 5"] ["  call () @0 6"]) == "whole"
#guard told (fork ["  call () @0 5"] ["  call () @0 6"]) (fork ["  call () @0 5"] []) == "kept"

def before (k : String) (b : List String) : List String := b.insertIdx 1 ("  call () @0 " ++ k)
def last (b : List String) : List String := b.dropLast.dropLast ++ ["  call () @0 6"] ++ b.drop (b.length - 2)
#guard told (before "6" (last (fork ["  call () @0 5"] []))) (before "6" (fork [] [])) == "whole"
#guard told (before "6" (last (fork ["  call () @0 5"] []))) (before "6" (fork ["  call () @0 5"] [])) == "kept"

def indirect : List String := ["b0(%0: t0):", "  call () @0 5", "  %1 = call t0 @3 %0", "  call () @0 6", "  %2 = call.ind t0 @2", line "%2"]
#guard told indirect (indirect.eraseIdx 1) == "whole"
#guard told indirect (indirect.eraseIdx 3) == "kept"

end Ir.Opt.Word.Tried
