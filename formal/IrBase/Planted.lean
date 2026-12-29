import IrBase.Stage
import IrWf.Pair
set_option autoImplicit false

namespace Ir.Base.Planted

def types : List String :=
  ["stave.ir 4 \"x86_64-linux-v2\" release opt", "type t0 int u 32", "type t1 int u size", "type t2 bool", "type t3 ref t0",
   "type t4 ref t8", "type t5 ref t9", "type t6 ref t7", "type t7 array t0 2", "type t8 slice t0", "type t9 slice t7",
   "type t10 ptr const t0", "type t11 ptr const t7", "type t12 vec t0 4", "type t13 mask 32 4", "site 0 \"app.stv\" 1 4 app.f", "site 1 \"app.stv\" 2 4 app.f"]

def text (ls : List String) : ByteArray := (String.join ((types ++ ls).map (· ++ "\n"))).toUTF8

def judge (a b : List String) : String :=
  match Read.texts [text a, text b] with
  | .ok [A, B] =>
    if (Wf.check A).toOption.isNone || (Wf.check B).toOption.isNone then "not well formed"
    else match Pair.look check A B 0 with
    | .same | .fits => "yes"
    | .absent => "no function"
    | .refused (.search _ m) => m
    | .refused (.differs _ _ m) => m
    | .refused _ => "other"
  | .ok _ => "count"
  | .error (.text _ m) => m
  | .error _ => "unread"

def swap (a b : String) (ls : List String) : List String := ls.map fun l => if l == a then b else l
def gone (a : String) (ls : List String) : List String := ls.filter (· != a)
def before (a b : String) (ls : List String) : List String := ls.flatMap fun l => if l == a then [b, l] else [l]

def sort (s : String) : String := (s.splitOn ":").headD ""
def refused (a b : List String) : Bool := sort (judge a b) == "no step fits"

def grid : List String :=
  ["fn @0 app.f(t5, t1, t1) -> t0 {", "b0(%0: t5, %1: t1, %2: t1):", "  %3 = slice.len t1 %0", "  check.bounds () %1 %3 !0",
   "  %4 = addr.elem t6 %0 %1", "  check.bounds () %2 2 !0", "  %5 = addr.elem t3 %4 %2", "  %6 = load t0 %5", "  ret %6", "}"]

def gridPtr (step : String) : List String :=
  ["fn @0 app.f(t5, t1, t1) -> t0 {", "b0(%0: t5, %1: t1, %2: t1):", "  %3 = slice.len t1 %0", "  check.bounds () %1 %3 !0",
   s!"  %4 = slice.ptr {step} %0", "  %5 = addr.elem t6 %4 %1", "  check.bounds () %2 2 !0", "  %6 = addr.elem t3 %5 %2",
   "  %7 = load t0 %6", "  ret %7", "}"]

#guard judge grid grid == "yes"

def bare (mark : String) : List String := [s!"fn @0 app.f(t0) -> t0 {mark}" ++ "{", "b0(%0: t0):", "  ret %0", "}"]

#guard judge (bare "") (bare "") == "yes"
#guard judge (bare "") (bare "altstack ") == "another header: altstack mark"
#guard judge (bare "") (bare "known ") == "another header: known mark"
#guard judge (bare "") [] == "the output lacks the function"
#guard judge [] (bare "") == "a function that the input lacks"
#guard judge (bare "") ["fn @0 app.g(t0) -> t0 {", "b0(%0: t0):", "  ret %0", "}"] == "text 1: app.g has the name of app.f"
#guard judge grid (gridPtr "t11") == "not well formed"
#guard judge grid (gridPtr "t10") == "not well formed"

def two : List String :=
  ["fn @0 app.f(t4, t4, t1) -> t0 {", "b0(%0: t4, %1: t4, %2: t1):", "  %3 = slice.len t1 %0", "  check.bounds () %2 %3 !0",
   "  %4 = addr.elem t3 %0 %2", "  %5 = load t0 %4", "  %6 = slice.len t1 %1", "  check.bounds () %2 %6 !1", "  %7 = addr.elem t3 %1 %2",
   "  %8 = load t0 %7", "  %9 = slice.len t1 %0", "  check.bounds () 3 %9 !0", "  %10 = vec.load t12 %0 0", "  %11 = add.wrap t0 %5 %8",
   "  ret %11", "}"]

def twoOut : List String :=
  ["fn @0 app.f(t4, t4, t1) -> t0 {", "b0(%0: t4, %1: t4, %2: t1):", "  %3 = slice.ptr t10 %0", "  %4 = slice.len t1 %0",
   "  check.bounds () %2 %4 !0", "  %5 = addr.elem t3 %3 %2", "  %6 = load t0 %5", "  %7 = slice.len t1 %1", "  check.bounds () %2 %7 !1",
   "  %8 = slice.ptr t10 %1", "  %9 = addr.elem t3 %8 %2", "  %10 = load t0 %9", "  check.bounds () 3 %4 !0",
   "  %11 = vec.load t12 %3 0", "  %12 = add.wrap t0 %6 %10", "  ret %12", "}"]

#guard judge two twoOut == "yes"
#guard refused two (swap "  check.bounds () 3 %4 !0" "  check.bounds () 3 %7 !0" twoOut)
#guard refused two (swap "  check.bounds () %2 %7 !1" "  check.bounds () %2 %4 !1" twoOut)
#guard refused two (swap "  %9 = addr.elem t3 %8 %2" "  %9 = addr.elem t3 %3 %2" twoOut)
#guard refused two (swap "  %8 = slice.ptr t10 %1" "  %8 = slice.ptr t10 %0" twoOut)
#guard refused two (swap "  %11 = vec.load t12 %3 0" "  %11 = vec.load t12 %8 0" twoOut)
#guard refused two (swap "  %11 = vec.load t12 %3 0" "  %11 = vec.load t12 %3 1" twoOut)
#guard refused two (swap "  check.bounds () %2 %7 !1" "  check.bounds () %2 %7 !0" twoOut)
#guard refused two (gone "  check.bounds () 3 %4 !0" twoOut)

def joinedLen (last : List String) : List String :=
  ["fn @0 app.f(t10, t1, t2, t1) -> t0 {", "b0(%0: t10, %1: t1, %2: t2, %3: t1):", "  %4 = slice.make t4 %0 %1", "  cbr %2 b1() b2()", "b1():", "  br b3()", "b2():", "  br b3()",
   "b3():"] ++ last ++ ["}"]
def joinedIn : List String := joinedLen ["  %5 = slice.len t1 %4", "  check.bounds () %3 %5 !0", "  %6 = addr.elem t3 %4 %3", "  %7 = load t0 %6", "  ret %7"]
def joinedOut (len base : String) : List String := joinedLen [s!"  check.bounds () %3 {len} !0", s!"  %5 = addr.elem t3 {base} %3", "  %6 = load t0 %5", "  ret %6"]

#guard judge joinedIn (joinedOut "%1" "%0") == "yes"
#guard refused joinedIn (joinedOut "7" "%0")
#guard refused joinedIn (joinedOut "%3" "%0")

def lanes (base : List String) (op at_ : String) : List String :=
  ["fn @0 app.f(t4, t1) -> t12 {", "b0(%0: t4, %1: t1):"] ++ base ++ [s!"  %{base.length + 2} = mask.first_n t13 %1",
    s!"  %{base.length + 3} = {op} t12 {at_} %{base.length + 2} !0", s!"  ret %{base.length + 3}", "}"]

def plain (base : List String) (at_ : String) : List String :=
  ["fn @0 app.f(t4, t1) -> t12 {", "b0(%0: t4, %1: t1):"] ++ base ++ [s!"  %{base.length + 2} = vec.load t12 {at_} %1", s!"  ret %{base.length + 2}", "}"]

def ptrOf : List String := ["  %2 = slice.ptr t10 %0"]

#guard judge (lanes [] "vec.load_masked" "%0 0") (lanes ptrOf "vec.load_masked" "%0 0") == "yes"
#guard judge (lanes [] "vec.load_masked" "%0 0") (lanes ptrOf "vec.load_masked" "%2 0") == "not well formed"
#guard judge (plain [] "%0") (plain ptrOf "%2") == "yes"
#guard refused (plain [] "%0") ["fn @0 app.f(t4, t1) -> t12 {", "b0(%0: t4, %1: t1):", "  %2 = slice.ptr t10 %0", "  %3 = vec.load t12 %2 0", "  ret %3", "}"]

def cell (body : List String) (last : String) : List String := ["fn @0 app.f(t3, t1) -> t0 {", "b0(%0: t3, %1: t1):"] ++ body ++ [s!"  ret {last}", "}"]
def twice : List String := cell ["  %2 = load t0 %0", "  %3 = load t0 %0", "  %4 = add.wrap t0 %2 %3"] "%4"

#guard judge twice twice == "yes"
#guard refused twice (cell ["  %2 = load t0 %0", "  %3 = add.wrap t0 %2 %2"] "%3")
#guard refused (cell ["  %2 = load t0 %0"] "%2") twice

def chunk (a b : Nat) (once : Bool) : List String :=
  ["fn @0 app.f(t3, t1) -> t1 {", "b0(%0: t3, %1: t1):", s!"  %2 = sub.sat t1 %1 {a}"] ++
    (if once then ["  %3 = add.wrap t1 %2 %2", "  ret %3"] else [s!"  %3 = sub.sat t1 %1 {b}", "  %4 = add.wrap t1 %2 %3", "  ret %4"]) ++ ["}"]

#guard judge (chunk 4 4 false) (chunk 4 4 true) == "yes"
#guard refused (chunk 4 8 false) (chunk 4 4 true)
#guard refused (chunk 4 4 false) (chunk 8 8 true)

def paths (early : List String) (late : List String) (last : String) : List String :=
  ["fn @0 app.f(t0, t0, t2) -> t0 {", "b0(%0: t0, %1: t0, %2: t2):"] ++ early ++ ["  cbr %2 b1() b2()", "b1():"] ++ late ++
   ["  br b3()", "b2():", "  br b3()", "b3():", last, "  ret %0", "}"]

def add (r : Nat) (s : Nat) : String := s!"  %{r} = add t0 %0 %1 !{s}"

#guard judge (paths [add 3 0] [] (add 4 1)) (gone "" (paths [add 3 0] [] "")) == "yes"
#guard judge (paths [add 3 0] [add 4 1] (add 5 1)) (gone "" (paths [add 3 0] [] "")) == "yes"
#guard refused (paths [] [add 3 0] (add 4 1)) (gone "" (paths [] [add 3 0] ""))
#guard refused (paths [] [add 3 0] (add 4 1)) (gone "" (paths [] [] ""))
#guard refused (paths [] [add 3 0] (add 4 1)) (gone "" (paths [add 3 0] [] ""))
#guard refused (paths [] [] (add 3 0)) (gone "" (paths [add 3 0] [] ""))
#guard refused (paths [] [add 3 0] "  %4 = sub.wrap t0 %0 %1") (gone "" (paths [add 3 0] [] ""))
#guard refused (paths [add 3 0] [] (add 4 1)) (gone "" (paths [add 3 1] [] ""))
#guard refused (paths [add 3 0] [] (add 4 1)) (gone "" (paths [] [] (add 3 1)))
#guard refused (paths [add 3 0] [] (add 4 1)) (gone "" (paths [] [] (add 3 0)))
#guard refused (paths [add 3 0] [] "  %4 = add t0 %1 %0 !1") (gone "" (paths [add 3 0] [] ""))

def loop (head body : List String) (next : String) : List String :=
  ["fn @0 app.f(t0, t0) -> t0 {", "b0(%0: t0, %1: t0):"] ++ head ++ ["  br b1(%0, 0)", "b1(%10: t0, %11: t0):", "  %12 = lt t2 %10 %1",
   "  cbr %12 b2() b3()", "b2():"] ++ body ++ [next, "b3():", "  ret %11", "}"]

def step : List String := ["  %13 = add t0 %10 1 !0", "  %14 = add.wrap t0 %11 %13", "  %15 = add t0 %10 1 !1"]

def stepOnce : List String := ["  %13 = add t0 %10 1 !0", "  %14 = add.wrap t0 %11 %13"]

def nums (ls : List String) : List String :=
  let ids := (ls.flatMap fun l => ((l.splitOn "%").drop 1).filterMap fun w => (String.ofList (w.toList.takeWhile Char.isDigit)).toNat?).eraseDups
  ls.map fun l => String.intercalate "%" (match l.splitOn "%" with
    | [] => []
    | w :: ws => w :: ws.map fun w =>
      let d := w.toList.takeWhile Char.isDigit
      match (String.ofList d).toNat? with
      | some n => s!"{ids.idxOf n}" ++ String.ofList (w.toList.drop d.length)
      | none => w)

def turn (a b : String) : String := s!"  br b1({a}, {b})"

#guard judge (nums (loop [] step (turn "%15" "%14"))) (nums (loop [] stepOnce (turn "%13" "%14"))) == "yes"
#guard refused (nums (loop [] step (turn "%15" "%14"))) (nums (loop [] stepOnce (turn "%10" "%14")))
#guard refused (nums (loop [] step (turn "%15" "%14"))) (nums (loop [] stepOnce (turn "%13" "%11")))
#guard refused (nums (loop ["  %9 = add t0 %0 1 !0"] step (turn "%15" "%14")))
  (nums (loop ["  %9 = add t0 %0 1 !0"] ["  %14 = add.wrap t0 %11 %9"] (turn "%9" "%14")))
#guard refused (nums (loop [] ["  %13 = add t0 %11 %1 !0", "  %14 = add.wrap t0 %10 1"] (turn "%14" "%11")))
  (nums (loop ["  %9 = add t0 0 %1 !0"] ["  %14 = add.wrap t0 %10 1"] (turn "%14" "%14")))
#guard judge (nums (loop ["  %9 = add t0 %0 %1 !0"] ["  %13 = add t0 %0 %1 !1", "  %14 = add.wrap t0 %10 1"] (turn "%14" "%13")))
  (nums (loop ["  %9 = add t0 %0 %1 !0"] ["  %14 = add.wrap t0 %10 1"] (turn "%14" "%9"))) == "yes"
#guard refused (nums (loop [] ["  %13 = add t0 %0 %1 !1", "  %14 = add.wrap t0 %10 1"] (turn "%14" "%13")))
  (nums (loop ["  %9 = add t0 %0 %1 !1"] ["  %14 = add.wrap t0 %10 1"] (turn "%14" "%9")))

def made (rows : List String) (last : String) : List String :=
  ["fn @0 app.f(t4, t1, t1) -> t1 {", "b0(%0: t4, %1: t1, %2: t1):"] ++ rows ++ [s!"  ret {last}", "}"]

def lengthOf (n : String) : List String := made ["  %3 = slice.ptr t10 %0", s!"  %4 = slice.make t4 %3 {n}", "  %5 = slice.len t1 %4"] "%5"

#guard judge (lengthOf "%1") (made [] "%1") == "yes"
#guard refused (lengthOf "%1") (made [] "%2")
#guard refused (lengthOf "%1") (made ["  %3 = slice.len t1 %0"] "%3")
#guard judge (lengthOf "7") (made [] "7") == "yes"
#guard refused (lengthOf "7") (made [] "8")

def firstOf (p : String) (rows : List String) : List String :=
  nums (["fn @0 app.f(t4, t4, t1) -> t0 {", "b0(%0: t4, %1: t4, %2: t1):", "  %3 = slice.ptr t10 %0", "  %4 = slice.ptr t10 %1"] ++ rows ++
    [s!"  %7 = load t0 {p}", "  ret %7", "}"])

def through : List String := ["  %5 = slice.make t4 %3 %2", "  %6 = slice.ptr t10 %5"]

#guard judge (firstOf "%6" through) (firstOf "%3" []) == "yes"
#guard refused (firstOf "%6" through) (firstOf "%4" [])

def numberOf (rows : List String) (last : String) : List String :=
  nums (["fn @0 app.f(t3, t3, t1) -> t1 {", "b0(%0: t3, %1: t3, %2: t1):"] ++ rows ++ [s!"  %7 = cast t1 {last}", "  ret %7", "}"])

def opaquely : List String := ["  %5 = slice.make t4 %0 %2", "  %6 = slice.ptr t10 %5"]

#guard judge (numberOf opaquely "%6") (numberOf ["  %6 = cast t10 %0"] "%6") == "yes"
#guard refused (numberOf opaquely "%6") (numberOf ["  %6 = cast t10 %1"] "%6")

end Ir.Base.Planted
