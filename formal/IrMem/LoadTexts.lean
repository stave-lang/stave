import IrMem.Load
import IrWf.Pair
set_option autoImplicit false

namespace Ir.Opt.Load.Texts

def types : List String :=
  ["stave.ir 4 \"x86_64-linux-v2\" release opt", "decl d0 struct app.S", "decl d1 struct app.E", "type t0 int u 64", "type t1 int u size", "type t2 bool",
   "type t3 ref mut t2", "type t4 adt d0", "type t5 ref mut t4", "type t6 ref mut t1", "type t7 adt d1", "type t8 ref mut t7",
   "shape t4 struct t1 t1 t1", "shape t7 struct", "site 0 \"app.stv\" 1 4 app.f"]

def text (ls : List String) : ByteArray := (String.join ((types ++ ls).map (· ++ "\n"))).toUTF8

def judge (a b : List String) : String := match Read.texts [text a, text b] with
  | .ok [A, B] => if (Wf.check A).toOption.isNone || (Wf.check B).toOption.isNone then "not well formed" else
      match Pair.look check A B 0 with | .same | .fits => "yes" | .refused (.search _ _) => "no" | _ => "other"
  | .ok _ => "count"
  | .error _ => "unread"

def parts (last : List String) : List String :=
  ["fn @0 app.f(t1) -> t1 {", "b0(%0: t1):", "  %1 = slot t5", "  %2 = make t4 %0 7 9", "  store () %1 %2", "  %3 = addr.field t6 %1 2", "  store () %3 8"] ++ last ++ ["}"]
def partsIn (i : Nat) : List String := parts ["  %4 = load t4 %1", s!"  %5 = get t1 %4 {i}", "  ret %5"]

#guard judge (partsIn 0) (parts ["  ret %0"]) == "yes" && judge (partsIn 1) (parts ["  ret 7"]) == "yes" && judge (partsIn 2) (parts ["  ret 8"]) == "yes"
#guard judge (partsIn 0) (parts ["  ret 7"]) == "no" && judge (partsIn 1) (parts ["  ret %0"]) == "no" && judge (partsIn 2) (parts ["  ret 9"]) == "no"

def beside (slot value : String) (last : List String) : List String :=
  ["fn @0 app.f(t6, t7) -> t1 {", "b0(%0: t6, %1: t7):", s!"  %2 = slot {slot}", "  %3 = load t1 %0", s!"  store () %2 {value}"] ++ last ++ ["}"]
def besideIn (slot value : String) : List String := beside slot value ["  %4 = load t1 %0", "  ret %4"]

#guard judge (besideIn "t8" "%1") (beside "t8" "%1" ["  ret %3"]) == "yes" && judge (besideIn "t8" "%1") (beside "t8" "%1" ["  ret 0"]) == "no"
#guard judge (besideIn "t6" "5") (beside "t6" "5" ["  ret %3"]) == "no"

def flagIn : List String :=
  ["fn @0 app.f(t3, t1) -> t1 {", "b0(%0: t3, %1: t1):", "  br b1(%1)", "b1(%2: t1):", "  %3 = load t2 %0", "  cbr %3 b2() b3()", "b2():", "  ret %2", "b3():",
   "  %4 = add.wrap t1 %2 1", "  %5 = lt t2 %4 9", "  cbr %5 b4() b5()", "b4():", "  br b1(%4)", "b5():", "  ret 0", "}"]
def flagOut (again : String) : List String :=
  ["fn @0 app.f(t3, t1) -> t1 {", "b0(%0: t3, %1: t1):", "  %2 = load t2 %0", "  br b1(%1, %2)", "b1(%3: t1, %4: t2):", "  cbr %4 b2() b3()", "b2():", "  ret %3", "b3():",
   "  %5 = add.wrap t1 %3 1", "  %6 = lt t2 %5 9", "  cbr %6 b4() b5()", "b4():", s!"  br b1(%5, {again})", "b5():", "  ret 0", "}"]

#guard judge flagIn (flagOut "%4") == "yes" && judge flagIn (flagOut "0") == "yes" && judge flagIn (flagOut "1") == "no" && judge flagIn (flagOut "%6") == "no"

end Ir.Opt.Load.Texts
