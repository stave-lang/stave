import A64Run.Loop
import Ir.Step

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Stave

open A64 (Width)
open A64Run (fbase)
open Ir (Key)

abbrev kF : Key := .float .f64
abbrev kI : Key := .int true .w64

inductive FI where
  | add | sub | mul | div | neg | abs | fma
  | lt | le | eq | ne | gt | ge
  | exact | round
  | sat (signed : Bool) (w : Width)
  deriving DecidableEq, Repr

def FI.id : FI → Nat
  | .add => 0 | .sub => 1 | .mul => 2 | .div => 3 | .neg => 4 | .abs => 5 | .fma => 6
  | .lt => 7 | .le => 8 | .eq => 9 | .ne => 10 | .gt => 11 | .ge => 12 | .exact => 13 | .round => 14
  | .sat false .w => 15 | .sat false .x => 16 | .sat true .w => 17 | .sat true .x => 18

def intKey (s : Bool) : Width → Key
  | .w => .int s .w32
  | .x => .int s .w64

def FI.op : FI → Ir.Op
  | .add => .arith .add
  | .sub => .arith .sub
  | .mul => .arith .mul
  | .div => .arith .div
  | .neg => .arith .neg
  | .abs => .flt .abs
  | .fma => .flt .fma
  | .lt => .total .lt
  | .le => .total .le
  | .eq => .total .eq
  | .ne => .total .ne
  | .gt => .total .gt
  | .ge => .total .ge
  | .exact => .cast .exact
  | .round => .cast .round
  | .sat _ _ => .cast .sat

def FI.keys : FI → List Key
  | .add => [kF, kF, kF]
  | .sub => [kF, kF, kF]
  | .mul => [kF, kF, kF]
  | .div => [kF, kF, kF]
  | .neg => [kF, kF]
  | .abs => [kF, kF]
  | .fma => [kF, kF, kF, kF]
  | .exact => [kF, kI]
  | .round => [kF, kI]
  | .sat s w => [intKey s w, kF]
  | _ => [.bool, kF, kF]

def FI.ofId : Nat → FI
  | 0 => .add | 1 => .sub | 2 => .mul | 3 => .div | 4 => .neg | 5 => .abs | 6 => .fma
  | 7 => .lt | 8 => .le | 9 => .eq | 10 => .ne | 11 => .gt | 12 => .ge | 13 => .exact | 14 => .round
  | 15 => .sat false .w | 16 => .sat false .x | 17 => .sat true .w | _ => .sat true .x

def FI.out (i : FI) : Key := i.keys.headD .bool

def FI.arity : FI → Nat
  | .neg | .abs | .exact | .round | .sat _ _ => 1
  | .fma => 3
  | _ => 2

def isF64 : Key → Bool
  | .float .f64 => true
  | _ => false

inductive Cls where
  | bits | dbl
  deriving DecidableEq, Repr

def argCls : Width → Nat → List Cls
  | .x, 0 => [.dbl, .dbl]
  | .x, 1 => [.dbl, .dbl]
  | .x, 2 => [.dbl, .dbl]
  | .x, 3 => [.dbl, .dbl]
  | .x, 4 => [.dbl, .dbl]
  | .x, 5 => [.dbl, .dbl, .dbl]
  | .x, 10 => [.dbl]
  | .x, 11 => [.dbl]
  | .w, 0 => [.dbl]
  | .w, 1 => [.dbl]
  | .w, 2 => [.dbl, .dbl]
  | _, _ => [.bits]

def retCls : Width → Nat → Cls
  | .x, g => if g < 10 then .dbl else .bits
  | .w, _ => .bits

def opens : Width → Nat → Bool
  | .x, g => decide (g < 6)
  | .w, _ => false

def sigCls (g : A64Run.Sig) : List Cls :=
  (List.range g.args.length).map fun i => if 64 ≤ g.key i then Cls.dbl else Cls.bits

def resCls (g : A64Run.Sig) : Cls := if g.fret = true ∧ g.ret = .x then .dbl else .bits

end A64Stave
