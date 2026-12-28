import IrKit.Spoil
import IrMem.Goals
import IrScalar.Kit
import IrText.Texts
set_option autoImplicit false

namespace Ir.Scalar.Real

def linesOf (t : List String) : ByteArray := (String.join (t.map (· ++ "\n"))).toUTF8

def asked (a b : List String) (p : Module → Module → Bool) : Bool :=
  match Read.texts [linesOf a, linesOf b] with | .ok [A, B] => Wf.good A && Wf.good B && p A B | _ => false

def took (a b : List String) : Bool := asked a b fun A B => Pair.every plain A B && Pair.every check A B
def fails (a b : List String) : Bool := asked a b fun A B => !(Pair.look plain A B 0).good && !(Pair.look check A B 0).good

def edit (old new : String) (t : List String) : List String := t.map fun l => if l == old then new else l

def flushTop : List String := [
  "stave.ir 4 \"x86_64-linux-v2\" release opt", "decl d217 struct runtime.panic.Line", "type t0 int u 8", "type t1 int u 32", "type t2 int u size",
  "type t3 int s 32", "type t4 int s size", "type t5 bool", "type t6 ref t0", "type t7 ref t15", "type t8 ref mut t0", "type t9 ref mut t1",
  "type t10 ref mut t2", "type t11 ref mut t14", "type t12 ref mut t15", "type t13 ref mut t16", "type t14 array t0 1024", "type t15 slice t0",
  "type t16 adt d217", "shape t16 struct t14 t2 t1"]

def flushRest : List String := [
  "fn @1 runtime.os.write(t3, t7) -> t4", "fn @2 runtime.panic.wait_writable(t3, t9) -> t5"]

def flushIn : List String := [
  "fn @0 runtime.panic.Line.flush_to(t13, t3) {", "b0(%0: t13, %1: t3):", "  %2 = addr.field t10 %0 1", "  %3 = load t2 %2",
  "  %4 = addr.field t11 %0 0", "  %5 = gt t5 %3 1024", "  cbr %5 b1() b2()", "b1():", "  panic.bounds ()", "  unreachable", "b2():",
  "  %6 = gt t5 0 %3", "  cbr %6 b3() b4()", "b3():", "  panic.bounds ()", "  unreachable", "b4():", "  %7 = addr.elem t8 %4 0",
  "  %8 = slice.make t12 %7 %3", "  %9 = slice.ptr t8 %8", "  %10 = slice.len t2 %8", "  %11 = slice.make t7 %9 %10", "  %12 = addr.field t9 %0 2",
  "  %13 = slice.len t2 %11", "  br b5(0)", "b5(%14: t2):", "  %15 = lt t5 %14 %13", "  cbr %15 b6() b7()", "b6():", "  %16 = slice.len t2 %11",
  "  %17 = gt t5 %13 %16", "  cbr %17 b8() b9()", "b7():", "  %18 = addr.field t10 %0 1", "  store () %18 0", "  ret", "b8():", "  panic.bounds ()",
  "  unreachable", "b9():", "  %19 = gt t5 %14 %13", "  cbr %19 b10() b11()", "b10():", "  panic.bounds ()", "  unreachable", "b11():",
  "  %20 = sub.wrap t2 %13 %14", "  %21 = addr.elem t6 %11 %14", "  %22 = slice.make t7 %21 %20", "  %23 = call t4 @1 %1 %22",
  "  %24 = eq t5 %23 -4", "  cbr %24 b12() b13()", "b12():", "  br b5(%14)", "b13():", "  %25 = eq t5 %23 -11", "  cbr %25 b16() b17(0)", "b14():",
  "  br b5(%14)", "b15():", "  %26 = le t5 %23 0", "  cbr %26 b18() b19()", "b16():", "  %27 = call t5 @2 %1 %12", "  br b17(%27)", "b17(%28: t5):",
  "  cbr %28 b14() b15()", "b18():", "  br b7()", "b19():", "  %29 = cast.wrap t2 %23", "  %30 = add.wrap t2 %14 %29", "  br b5(%30)", "}"]

def flushOut : List String := [
  "fn @0 runtime.panic.Line.flush_to(t13, t3) {", "b0(%0: t13, %1: t3):", "  %2 = addr.field t10 %0 1", "  %3 = load t2 %2",
  "  %4 = addr.field t11 %0 0", "  %5 = gt t5 %3 1024", "  cbr %5 b1() b2()", "b1():", "  panic.bounds ()", "  unreachable", "b2():",
  "  %6 = gt t5 0 %3", "  cbr %6 b3() b4()", "b3():", "  panic.bounds ()", "  unreachable", "b4():", "  %7 = addr.elem t8 %4 0",
  "  %8 = slice.make t12 %7 %3", "  %9 = slice.ptr t8 %8", "  %10 = slice.len t2 %8", "  %11 = slice.make t7 %9 %10", "  %12 = addr.field t9 %0 2",
  "  %13 = slice.len t2 %11", "  br b5(0)", "b5(%14: t2):", "  %15 = lt t5 %14 %13", "  cbr %15 b6() b7()", "b6():", "  %16 = slice.len t2 %11",
  "  %17 = gt t5 %13 %16", "  cbr %17 b8() b9()", "b7():", "  %18 = addr.field t10 %0 1", "  store () %18 0", "  ret", "b8():", "  panic.bounds ()",
  "  unreachable", "b9():", "  %19 = sub.wrap t2 %13 %14", "  %20 = addr.elem t6 %11 %14", "  %21 = slice.make t7 %20 %19",
  "  %22 = call t4 @1 %1 %21", "  %23 = eq t5 %22 -4", "  cbr %23 b10() b11()", "b10():", "  br b5(%14)", "b11():", "  %24 = eq t5 %22 -11",
  "  cbr %24 b14() b13()", "b12():", "  br b5(%14)", "b13():", "  %25 = le t5 %22 0", "  cbr %25 b7() b15()", "b14():", "  %26 = call t5 @2 %1 %12",
  "  cbr %26 b12() b13()", "b15():", "  %27 = cast.wrap t2 %22", "  %28 = add.wrap t2 %14 %27", "  br b5(%28)", "}"]

def flushed (t : List String) : List String := flushTop ++ t ++ flushRest
def flushWrong (old new : String) : Bool := flushOut.contains old && fails (flushed flushIn) (flushed (edit old new flushOut))

#guard took (flushed flushIn) (flushed flushOut)
#guard flushWrong "  %19 = sub.wrap t2 %13 %14" "  %19 = sub.wrap t2 %14 %13"
#guard flushWrong "  cbr %26 b12() b13()" "  cbr %26 b13() b12()"
#guard flushWrong "  cbr %24 b14() b13()" "  cbr %24 b13() b14()"
#guard flushWrong "  cbr %24 b14() b13()" "  cbr %24 b14() b12()"
#guard flushWrong "  cbr %25 b7() b15()" "  cbr %25 b15() b7()"
#guard flushWrong "  cbr %15 b6() b7()" "  br b6()"
#guard flushWrong "  cbr %5 b1() b2()" "  cbr %5 b2() b1()"
#guard flushWrong "  br b5(%28)" "  br b5(%14)"

def fromRow (row old new : String) : List String := let i := flushOut.idxOf row; flushOut.take i ++ edit old new (flushOut.drop i)

#guard fails (flushed flushIn) (flushed (fromRow "b12():" "  br b5(%14)" "  br b4()"))
#guard took (flushed flushIn) (flushed (fromRow "b12():" "  br b5(%14)" "  br b6()"))

def through : List (String × String) :=
  match Read.texts [linesOf (flushed flushIn), linesOf (flushed flushOut)] with
  | .ok [A, B] => ((Spoil.muts B.tab.types ((B.body? 0).getD #[])).filter fun m => (plain A (Spoil.withBody B 0 m.bs) 0).toBool).map fun m => (m.kind, m.place)
  | _ => []

#guard through == [("operand type", "14.0"), ("operand type", "14.0"), ("target", "12.end"), ("swap args", "11.0"), ("swap args", "9.4"),
  ("operand type", "9.3"), ("operand type", "9.3"), ("swap next", "9.0"), ("alive", "8.end"), ("op", "8.0"), ("double", "8.0"),
  ("drop inst noresult", "8.0"), ("operand", "7.1"), ("condition", "6.end"), ("other arm", "6.end"), ("operand", "6.1"),
  ("swap args", "6.1"), ("swap next", "4.5"), ("operand", "4.4"), ("swap next", "4.4"), ("swap next", "4.2"), ("alive", "3.end"),
  ("op", "3.0"), ("double", "3.0"), ("drop inst noresult", "3.0"), ("condition", "2.end"), ("other arm", "2.end"), ("alive", "1.end"),
  ("double", "1.0"), ("swap next", "0.2"), ("swap next", "0.1")]

def small (t : String) (body : List String) : List String :=
  ["stave.ir 4 \"x86_64-linux-v2\" release opt", s!"type t0 {t}", "type t1 int u 32", "type t2 bool", "site 0 \"app.stv\" 1 4 app.f", "fn @0 f(t0, t0, t2) -> t1 {",
    "b0(%0: t0, %1: t0, %2: t2):"] ++ body ++ ["}"]

def twice (first second : String) (known : Bool) : List String :=
  [s!"  %3 = {first} t2 %0 %1", if known then "  cbr %3 b1() b2()" else "  cbr %3 b2() b1()", "b1():", s!"  %4 = {second}", "  cbr %4 b3() b4()",
    "b2():", "  ret 0", "b3():", "  ret 1", "b4():", "  ret 2"]

def once (first : String) (known answer : Bool) : List String :=
  [s!"  %3 = {first} t2 %0 %1", if known then "  cbr %3 b1() b2()" else "  cbr %3 b2() b1()", "b1():", if answer then "  ret 1" else "  ret 2", "b2():", "  ret 0"]

def decides (t first : String) (known : Bool) (second : String) (answer : Bool) : Bool :=
  took (small t (twice first second known)) (small t (once first known answer)) &&
    fails (small t (twice first second known)) (small t (once first known !answer))

def open_ (t first : String) (known : Bool) (second : String) : Bool :=
  [true, false].all fun b => fails (small t (twice first second known)) (small t (once first known b))

def unsigned : String := "int u 64"
def signed : String := "int s 32"
def real : String := "float 64"

#guard [unsigned, signed].all fun t => decides t "lt" true "lt t2 %0 %1" true && decides t "lt" true "ge t2 %0 %1" false && decides t "lt" false "ge t2 %0 %1" true
#guard [unsigned, signed].all fun t => decides t "lt" true "gt t2 %1 %0" true && decides t "lt" true "le t2 %0 %1" true && decides t "lt" true "eq t2 %0 %1" false
#guard [unsigned, signed].all fun t => decides t "gt" true "ne t2 %1 %0" true && decides t "eq" true "le t2 %0 %1" true
#guard [unsigned, signed].all fun t => open_ t "le" true "lt t2 %0 %1" && open_ t "ne" true "lt t2 %0 %1" && open_ t "lt" false "eq t2 %0 %1"
#guard [unsigned, signed].all fun t => open_ t "lt" true "lt t2 %0 5"
#guard open_ real "lt" false "ge t2 %0 %1" && open_ real "eq" false "ne t2 %0 %0" && open_ real "le" false "gt t2 %0 %1"

def threadIn (a b : Nat) : List String := ["  cbr %2 b1() b2()", "b1():", s!"  br b3({a})", "b2():", "  %3 = eq t2 %0 %1", s!"  cbr %3 b4() b3({b})",
  "b3(%4: t2):", "  cbr %4 b4() b5()", "b4():", "  ret 1", "b5():", "  ret 2"]
def threadOut (a b : String) : List String := [s!"  cbr %2 {a}() b1()", "b1():", "  %3 = eq t2 %0 %1", s!"  cbr %3 b2() {b}()", "b2():", "  ret 1", "b3():", "  ret 2"]
def threads (x y : Nat) (a b : String) : Bool := took (small unsigned (threadIn x y)) (small unsigned (threadOut a b))
def astray (x y : Nat) (a b : String) : Bool := fails (small unsigned (threadIn x y)) (small unsigned (threadOut a b))

#guard threads 1 0 "b2" "b3" && threads 0 1 "b3" "b2" && threads 0 0 "b3" "b3"
#guard astray 1 0 "b3" "b2" && astray 1 0 "b3" "b3" && astray 0 1 "b2" "b3" && astray 0 0 "b2" "b3" && astray 0 1 "b3" "b3"

def pairIn (op : String) (known : Bool) (second : String) : List String :=
  ["  %3 = lt t2 %0 %1", s!"  %4 = {op} t2 %3 %2", if known then "  cbr %4 b1() b2()" else "  cbr %4 b2() b1()", "b1():", s!"  %5 = {second}", "  cbr %5 b3() b4()",
    "b2():", "  ret 0", "b3():", "  ret 1", "b4():", "  ret 2"]
def pairOut (op : String) (known answer : Bool) : List String :=
  ["  %3 = lt t2 %0 %1", s!"  %4 = {op} t2 %3 %2", if known then "  cbr %4 b1() b2()" else "  cbr %4 b2() b1()", "b1():",
    if answer then "  ret 1" else "  ret 2", "b2():", "  ret 0"]
def halvesTo (op : String) (known : Bool) (second : String) (answer : Bool) : Bool :=
  took (small unsigned (pairIn op known second)) (small unsigned (pairOut op known answer))
def halvesNot (op : String) (known : Bool) (second : String) (answer : Bool) : Bool :=
  fails (small unsigned (pairIn op known second)) (small unsigned (pairOut op known answer))

#guard halvesTo "and" true "ge t2 %0 %1" false && halvesNot "and" true "ge t2 %0 %1" true
#guard halvesTo "or" false "ge t2 %0 %1" true && halvesNot "or" false "ge t2 %0 %1" false
#guard [true, false].all fun b => halvesNot "and" false "ge t2 %0 %1" b && halvesNot "or" true "lt t2 %0 %1" b

def splitIn : List String := ["  %3 = lt t2 %0 %1", "  cbr %3 b1() b2()", "b1():", "  ret 1", "b2():", "  %4 = eq t2 %1 %0", "  cbr %4 b1() b3()", "b3():", "  ret 2"]
def joinedAs (op a b : String) : List String := [s!"  %3 = {op} t2 %0 %1", s!"  cbr %3 {a}() {b}()", "b1():", "  ret 1", "b2():", "  ret 2"]
def joins (t op a b : String) : Bool := took (small t splitIn) (small t (joinedAs op a b))
def parted (t op a b : String) : Bool := fails (small t splitIn) (small t (joinedAs op a b))

#guard joins unsigned "le" "b1" "b2" && joins signed "gt" "b2" "b1"
#guard parted unsigned "lt" "b1" "b2" && parted unsigned "ge" "b1" "b2" && parted signed "ne" "b1" "b2" && parted signed "le" "b2" "b1"
#guard parted real "gt" "b2" "b1"

def addsIn : List String := ["  %3 = add t0 %0 %1 !0", "  %4 = add t0 %0 %1 !0", "  %5 = eq t2 %4 %3", "  cbr %5 b1() b2()", "b1():", "  ret 1", "b2():", "  ret 2"]
def adds (out : List String) (p : List String → List String → Bool) : Bool := p (small unsigned addsIn) (small unsigned out)

#guard adds ["  %3 = add t0 %0 %1 !0", "  ret 1"] took
#guard adds ["  %3 = add t0 %0 %1 !0", "  ret 2"] fails && adds ["  %3 = add.wrap t0 %0 %1", "  ret 1"] fails && adds ["  ret 1"] fails

end Ir.Scalar.Real
