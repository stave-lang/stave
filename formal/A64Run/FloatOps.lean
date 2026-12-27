import A64Run.Spec
import A64Run.Tac

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

low_def fadd64 : BitVec 64 → BitVec 64 → BitVec 64 := fun a b => (Arm64.fpAdd .f64 false a b 0#2 false).1
low_def fsub64 : BitVec 64 → BitVec 64 → BitVec 64 := fun a b => (Arm64.fpSub .f64 false a b 0#2 false).1
low_def fmul64 : BitVec 64 → BitVec 64 → BitVec 64 := fun a b => (Arm64.fpMul .f64 false a b 0#2 false).1
low_def fdiv64 : BitVec 64 → BitVec 64 → BitVec 64 := fun a b => (Arm64.fpDiv .f64 false a b 0#2 false).1
low_def fnmul64 : BitVec 64 → BitVec 64 → BitVec 64 := fun a b => (Arm64.fpNmul .f64 false a b 0#2 false).1
low_def fmadd64 : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 := fun a n m => (Arm64.fpMadd .f64 false a n m 0#2 false).1
low_def f64_of_i32 : BitVec 32 → BitVec 64 := fun a => (Arm64.fpFromSigned .f64 a.toInt 0#2 false).1
low_def f64_of_u32 : BitVec 32 → BitVec 64 := fun a => (Arm64.fpFromUnsigned .f64 a.toNat 0#2 false).1
low_def f64_of_i64 : BitVec 64 → BitVec 64 := fun a => (Arm64.fpFromSigned .f64 a.toInt 0#2 false).1
low_def f64_of_u64 : BitVec 64 → BitVec 64 := fun a => (Arm64.fpFromUnsigned .f64 a.toNat 0#2 false).1
low_def f64_to_i32 : BitVec 64 → BitVec 32 := fun a => ((Arm64.fpToIntTrunc .f64 a 32 true false).1).extractLsb' 0 32
low_def f64_to_u32 : BitVec 64 → BitVec 32 := fun a => ((Arm64.fpToIntTrunc .f64 a 32 false false).1).extractLsb' 0 32
low_def f64_to_i64 : BitVec 64 → BitVec 64 := fun a => (Arm64.fpToIntTrunc .f64 a 64 true false).1
low_def f64_to_u64 : BitVec 64 → BitVec 64 := fun a => (Arm64.fpToIntTrunc .f64 a 64 false false).1

def cmpCode (f : Arm64.Nzcv) : BitVec 32 :=
  if f.n then 0#32 else if f.z then 1#32 else if f.v then 3#32 else 2#32

low_def fcmp64 : BitVec 64 → BitVec 64 → BitVec 32 := fun a b => cmpCode (Arm64.fpCompare .f64 false a b false).1

def fbase : Nat := 1000

def argX (as : List Val) (i : Nat) : BitVec 64 := (as.getD i (.x 0#64)).at64
def argW (as : List Val) (i : Nat) : BitVec 32 := (as.getD i (.x 0#64)).at32

def fopX (g : Nat) (as : List Val) : BitVec 64 :=
  match g with
  | 0 => fadd64 (argX as 0) (argX as 1)
  | 1 => fsub64 (argX as 0) (argX as 1)
  | 2 => fmul64 (argX as 0) (argX as 1)
  | 3 => fdiv64 (argX as 0) (argX as 1)
  | 4 => fnmul64 (argX as 0) (argX as 1)
  | 5 => fmadd64 (argX as 0) (argX as 1) (argX as 2)
  | 6 => f64_of_i32 (argW as 0)
  | 7 => f64_of_u32 (argW as 0)
  | 8 => f64_of_i64 (argX as 0)
  | 9 => f64_of_u64 (argX as 0)
  | 10 => f64_to_i64 (argX as 0)
  | 11 => f64_to_u64 (argX as 0)
  | _ => 0#64

def fopW (g : Nat) (as : List Val) : BitVec 32 :=
  match g with
  | 0 => f64_to_i32 (argX as 0)
  | 1 => f64_to_u32 (argX as 0)
  | 2 => fcmp64 (argX as 0) (argX as 1)
  | _ => 0#32

def fopT : (w : Width) → Nat → List Val → BitVec w.bits
  | .w, g, as => fopW (g - fbase) as
  | .x, g, as => fopX (g - fbase) as

def fopName : Width → Nat → String
  | .x, 0 => "fadd64"
  | .x, 1 => "fsub64"
  | .x, 2 => "fmul64"
  | .x, 3 => "fdiv64"
  | .x, 4 => "fnmul64"
  | .x, 5 => "fmadd64"
  | .x, 6 => "f64_of_i32"
  | .x, 7 => "f64_of_u32"
  | .x, 8 => "f64_of_i64"
  | .x, 9 => "f64_of_u64"
  | .x, 10 => "f64_to_i64"
  | .x, 11 => "f64_to_u64"
  | .w, 0 => "f64_to_i32"
  | .w, 1 => "f64_to_u32"
  | .w, 2 => "fcmp64"
  | _, _ => "BAD"

end A64Run
