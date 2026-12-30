import A64Safe.UbFind

set_option autoImplicit false

namespace A64Safe.Ub.Task

open A64 A64Run A64Safe.Ub

inductive Len where
  | lit (n : Nat)
  | arg (k : Nat)
  | zero
  deriving DecidableEq, Repr, Inhabited

inductive ArgT where
  | w | x | d | s
  | p (size align : Nat) (len : Len) (null : Bool)
  deriving DecidableEq, Repr, Inhabited

structure Callee where
  name : String
  gone : Bool := false
  back : Bool := false
  calm : Bool := false
  ptr : Bool := false
  deriving DecidableEq, Repr, Inhabited

structure Sym where
  k : Nat
  wr : Bool
  size : Nat
  al : Nat
  off : Nat
  bytes : Option (List (BitVec 8))
  deriving Repr, Inhabited

structure Req where
  name : String
  ret : String
  args : List ArgT
  callees : List Callee
  code : List Slot
  odd : List String
  syms : List Sym
  deriving Repr, Inhabited

def allocs : List String := ["malloc", "calloc", "realloc", "xmalloc"]

end A64Safe.Ub.Task
