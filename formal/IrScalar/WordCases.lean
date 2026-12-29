import IrScalar.Real
set_option autoImplicit false

namespace Ir.Scalar.WordCases
open Ir.Scalar.Real

def shell (t : String) (body : List String) : List String :=
  ["stave.ir 4 \"x86_64-linux-v2\" release opt", s!"type t0 {t}", "type t1 bool", "site 0 \"app.stv\" 1 4 app.f", "fn @0 f(t0, t0, t1) -> t0 {",
    "b0(%0: t0, %1: t0, %2: t1):"] ++ body ++ ["}"]

def to (t : String) (a b : List String) : Bool := took (shell t a) (shell t b)
def not_ (t : String) (a b : List String) : Bool := fails (shell t a) (shell t b)

def u64 : String := "int u 64"
def u32 : String := "int u 32"
def i32 : String := "int s 32"

def amountIn (k : Nat) (op : String) : List String := [s!"  %3 = and t0 %1 {k}", s!"  %4 = {op} t0 %0 %3 !0", "  ret %4"]
def amountOut (op : String) : List String := [s!"  %3 = {op} t0 %0 %1", "  ret %3"]

#guard to u64 (amountIn 63 "shl") (amountOut "shl.wrap") && to u64 (amountIn 63 "shr") (amountOut "shr.wrap") && to u32 (amountIn 31 "shl") (amountOut "shl.wrap")
#guard not_ u64 (amountIn 127 "shl") (amountOut "shl.wrap") && not_ u64 (amountIn 63 "shl") (amountOut "shr.wrap") && not_ u32 (amountIn 63 "shl") (amountOut "shl.wrap")
#guard not_ u64 (amountIn 31 "shl") (amountOut "shl.wrap") && not_ u64 ["  %3 = shl t0 %0 %1 !0", "  ret %3"] (amountOut "shl.wrap")

def rollIn (op : String) (k l : Nat) (y : String) : List String := [s!"  %3 = shl.wrap t0 %0 {k}", s!"  %4 = shr.wrap t0 {y} {l}", s!"  %5 = {op} t0 %3 %4", "  ret %5"]
def rollOut (k : Nat) : List String := [s!"  %3 = rotr t0 %0 {k}", "  ret %3"]

#guard to u32 (rollIn "or" 25 7 "%0") (rollOut 7) && to u32 (rollIn "xor" 25 7 "%0") (rollOut 7) && to u64 (rollIn "or" 50 14 "%0") (rollOut 14)
#guard not_ u32 (rollIn "or" 24 7 "%0") (rollOut 7) && not_ u32 (rollIn "or" 25 7 "%1") (rollOut 7) && not_ u32 (rollIn "or" 25 7 "%0") (rollOut 25)
#guard not_ i32 (rollIn "or" 25 7 "%0") (rollOut 7) && not_ u32 (rollIn "and" 25 7 "%0") (rollOut 7)

def deep : List String := ["  %3 = shl t0 %0 24 !0", "  %4 = shl t0 %1 16 !0", "  %5 = or t0 %3 %4", "  %6 = or t0 %5 %1"]
def deepIn (l : Nat) : List String := deep ++ ["  %7 = shr t0 %6 8 !0", s!"  %8 = shl t0 %6 {l} !0", "  %9 = or t0 %7 %8", "  ret %9"]
def deepOut (k : Nat) : List String := deep ++ [s!"  %7 = rotr t0 %6 {k}", "  ret %7"]

#guard to u32 (deepIn 24) (deepOut 8) && not_ u32 (deepIn 24) (deepOut 9) && not_ u32 (deepIn 23) (deepOut 8)

def cutIn (op : String) (k m : Nat) : List String := [s!"  %3 = shl.wrap t0 %0 {k}", s!"  %4 = {op} t0 %3 %1", s!"  %5 = and t0 %4 {m}", "  ret %5"]
def cutOut (m : Nat) : List String := [s!"  %3 = and t0 %1 {m}", "  ret %3"]

#guard to u32 (cutIn "xor" 10 511) (cutOut 511) && to u32 (cutIn "or" 9 511) (cutOut 511) && to u64 (cutIn "xor" 10 1023) (cutOut 1023)
#guard not_ u32 (cutIn "xor" 8 511) (cutOut 511) && not_ u32 (cutIn "xor" 10 2047) (cutOut 2047) && not_ u32 (cutIn "add.wrap" 8 511) (cutOut 511)

def wholeIn (k m : Nat) : List String := [s!"  %3 = shr.wrap t0 %0 {k}", s!"  %4 = and t0 %3 {m}", "  ret %4"]
def wholeOut (k : Nat) : List String := [s!"  %3 = shr.wrap t0 %0 {k}", "  ret %3"]

#guard to u32 (wholeIn 24 255) (wholeOut 24) && to u32 (wholeIn 31 1) (wholeOut 31) && to u64 (wholeIn 56 1023) (wholeOut 56)
#guard not_ u32 (wholeIn 24 127) (wholeOut 24) && not_ u32 (wholeIn 23 255) (wholeOut 23) && not_ u64 (wholeIn 24 255) (wholeOut 24) && not_ i32 (wholeIn 24 255) (wholeOut 24)

def bitIn (a b : Nat) : List String := ["  %3 = lt t1 %0 %1", s!"  %4 = select t0 %3 {a} {b}", "  ret %4"]
def bitOut (op : String) : List String := [s!"  %3 = {op} t1 %0 %1", "  %4 = cast t0 %3", "  ret %4"]

#guard to u32 (bitIn 0 1) (bitOut "ge") && to u32 (bitIn 1 0) (bitOut "lt") && not_ u32 (bitIn 0 1) (bitOut "lt") && not_ u32 (bitIn 0 2) (bitOut "ge")

def endIn (op : String) (a b : String) : List String := [s!"  %3 = {op} t1 {a} {b}", "  cbr %3 b1() b2()", "b1():", "  ret %0", "b2():", "  ret %1"]
def ends (t op a b : String) (known : Bool) : Bool :=
  to t (endIn op a b) [if known then "  ret %0" else "  ret %1"] && not_ t (endIn op a b) [if known then "  ret %1" else "  ret %0"]
def between (t op a b : String) : Bool := [true, false].all fun k => not_ t (endIn op a b) [if k then "  ret %0" else "  ret %1"]

#guard ends u32 "lt" "%0" "0" false && ends u32 "ge" "%0" "0" true && ends u32 "gt" "%0" "4294967295" false && ends u32 "gt" "0" "%0" false
#guard ends i32 "le" "%0" "2147483647" true && ends i32 "lt" "%0" "-2147483648" false && ends i32 "ge" "2147483647" "%0" true
#guard between u32 "gt" "%0" "0" && between u32 "ge" "%0" "4294967295" && between i32 "lt" "%0" "0" && between i32 "le" "%0" "-2147483648" && between u32 "eq" "%0" "0"

def widths (small : String) (body : List String) : List String := ["stave.ir 4 \"x86_64-linux-v2\" release opt", "type t0 int u 64", s!"type t1 {small}", "type t2 bool",
    "type t3 int u size", "site 0 \"app.stv\" 1 4 app.f", "fn @0 f(t1, t0, t0, t3, t3) -> t0 {", "b0(%0: t1, %1: t0, %2: t0, %3: t3, %4: t3):"] ++ body ++ ["}"]

def maskIn (k : Nat) : List String := ["  %5 = cast t0 %0", s!"  %6 = and t0 %5 {k}", "  ret %6"]
def maskOut : List String := ["  %5 = cast t0 %0", "  ret %5"]
def masks (small : String) (k : Nat) : Bool := took (widths small (maskIn k)) (widths small maskOut)
def unmasked (small : String) (k : Nat) : Bool := fails (widths small (maskIn k)) (widths small maskOut)

#guard masks "int u 16" 65535 && masks "int u 16" 131071 && masks "int u 8" 255 && masks "int u 32" 4294967295 && masks "int u 8" 511
#guard unmasked "int u 16" 32767 && unmasked "int u 16" 65534 && unmasked "int u 16" 131070 && unmasked "int u 32" 65535
#guard fails (widths "int s 16" ["  %5 = cast.wrap t0 %0", "  %6 = and t0 %5 65535", "  ret %6"]) (widths "int s 16" ["  %5 = cast.wrap t0 %0", "  ret %5"])

def aloneIn (op : List String) : List String := op ++ ["  ret %1"]
def free (small : String) (op : List String) : Bool := took (widths small (aloneIn op)) (widths small ["  ret %1"])
def bound (small : String) (op : List String) : Bool := fails (widths small (aloneIn op)) (widths small ["  ret %1"])
def widened (op : String) : List String := ["  %5 = cast t0 %0", s!"  %6 = {op} !0"]

#guard free "int u 16" (widened "add t0 %5 1") && free "int u 32" (widened "mul t0 %5 4294967295") && free "int u 16" (widened "sub t0 65535 %5")
#guard bound "int u 8" ["  %5 = add t0 %1 1 !0"] && bound "int u 16" (widened "sub t0 %5 1") && bound "int u 16" (widened "sub t0 65534 %5")
#guard bound "int u 32" (widened "mul t0 %5 4294967298") && bound "int u 16" (widened "div t0 7 %5") && bound "int u 8" (widened "shl t0 1 %5")

def branch (cond : String) (op : List String) : List String := [s!"  %5 = {cond}", "  cbr %5 b1() b2()", "b1():"] ++ op ++ ["  ret %1", "b2():", "  ret %2"]
def after (cond op : String) : Bool := took (widths "int u 8" (branch cond [s!"  {op} !0"])) (widths "int u 8" (branch cond []))
def never (cond op : String) : Bool := fails (widths "int u 8" (branch cond [s!"  {op} !0"])) (widths "int u 8" (branch cond []))

#guard after "lt t2 %1 %2" "%6 = add t0 %1 1" && never "le t2 %1 %2" "%6 = add t0 %1 1" && never "lt t2 %1 %2" "%6 = add t0 %1 2" && never "lt t2 %1 %2" "%6 = add t0 %2 1"
#guard after "le t2 %1 %2" "%6 = sub t0 %2 %1" && never "le t2 %1 %2" "%6 = sub t0 %1 %2" && never "ge t2 %1 %2" "%6 = sub t0 %2 %1"
#guard after "ne t2 %1 0" "%6 = sub t0 %1 1" && never "ne t2 %1 1" "%6 = sub t0 %1 1" && never "ne t2 %1 0" "%6 = sub t0 %1 2" && never "eq t2 %1 0" "%6 = sub t0 %1 1"
#guard after "ne t2 %2 0" "%6 = div t0 %1 %2" && never "ne t2 %1 0" "%6 = div t0 %1 %2" && after "gt t2 %2 0" "%6 = rem t0 %1 %2"
#guard after "lt t2 %1 64" "%6 = shl t0 %2 %1" && never "le t2 %1 64" "%6 = shl t0 %2 %1"
#guard after "lt t2 %3 %4" "check.bounds () %3 %4" && never "le t2 %3 %4" "check.bounds () %3 %4" && never "lt t2 %4 %3" "check.bounds () %3 %4"

end Ir.Scalar.WordCases
