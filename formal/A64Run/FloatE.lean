import A64Run.Flags

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

inductive FSrc where
  | atom (e : E)
  | rhs (r : Rhs)
  | call (w : Width) (g : Nat) (as : List (Width × E))
  deriving DecidableEq, Repr

inductive FDst where
  | d (r : Reg)
  | g (r : Reg)
  | fl
  | cc (c : Cnd) (k : BitVec 4)
  deriving DecidableEq, Repr

def condOf : Arm64.Cond → Cond
  | .eq => .eq
  | .ne => .ne
  | .cs => .hs
  | .cc => .lo
  | .mi => .mi
  | .pl => .pl
  | .vs => .vs
  | .vc => .vc
  | .hi => .hi
  | .ls => .ls
  | .ge => .ge
  | .lt => .lt
  | .gt => .gt
  | .le => .le
  | .al => .al
  | .nv => .nv

def scaleLit (k : Nat) : Nat := (1023 - k) * 2 ^ 52

def cmpFl (e : E) : Fl :=
  .cc (.cmp .ne .w e (.lit 0)) (.cc (.cmp .ne .w e (.lit 1)) (.cc (.cmp .ne .w e (.lit 2))
    (.cc .ff (.log .w (.lit 0)) 3#4) 2#4) 6#4) 8#4

def call2 (g : Nat) (a b : Option E) (rd : Reg) : Option (FSrc × FDst) :=
  a.bind fun a => b.map fun b => (.call .x (fbase + g) [(.x, a), (.x, b)], .d rd)

def floatV (rg : Reg → Width → Option E) (rd : Reg → Option E) (kn : Cond → Option Cnd) :
    Arm64.SimdFpInst → Option (FSrc × FDst)
  | .fadd .f64 d n m => call2 0 (rd n) (rd m) d
  | .fsub .f64 d n m => call2 1 (rd n) (rd m) d
  | .fmul .f64 d n m => call2 2 (rd n) (rd m) d
  | .fdiv .f64 d n m => call2 3 (rd n) (rd m) d
  | .fnmul .f64 d n m => call2 4 (rd n) (rd m) d
  | .fmadd .f64 d n m a =>
    (rd a).bind fun a => (rd n).bind fun n => (rd m).map fun m =>
      (.call .x (fbase + 5) [(.x, a), (.x, n), (.x, m)], .d d)
  | .scvtf false .f64 d n => (rg n .w).map fun a => (.call .x (fbase + 6) [(.w, a)], .d d)
  | .ucvtf false .f64 d n => (rg n .w).map fun a => (.call .x (fbase + 7) [(.w, a)], .d d)
  | .scvtf true .f64 d n => (rg n .x).map fun a => (.call .x (fbase + 8) [(.x, a)], .d d)
  | .ucvtf true .f64 d n => (rg n .x).map fun a => (.call .x (fbase + 9) [(.x, a)], .d d)
  | .fcvtzs true .f64 d n => (rd n).map fun a => (.call .x (fbase + 10) [(.x, a)], .g d)
  | .fcvtzu true .f64 d n => (rd n).map fun a => (.call .x (fbase + 11) [(.x, a)], .g d)
  | .fcvtzs false .f64 d n => (rd n).map fun a => (.call .w (fbase + 0) [(.x, a)], .g d)
  | .fcvtzu false .f64 d n => (rd n).map fun a => (.call .w (fbase + 1) [(.x, a)], .g d)
  | .fcmp .f64 n m isZero _ =>
    (rd n).bind fun a => (if isZero then some (.lit 0) else rd m).map fun b =>
      (.call .w (fbase + 2) [(.x, a), (.x, b)], .fl)
  | .fccmp .f64 n m k c _ =>
    (rd n).bind fun a => (rd m).bind fun b => (kn (condOf c)).map fun g =>
      (.call .w (fbase + 2) [(.x, a), (.x, b)], .cc g k)
  | .fcsel .f64 d n m c =>
    (rd n).bind fun a => (rd m).bind fun b => (kn (condOf c)).map fun g => (.rhs (.sel g a b), .d d)
  | .fneg .f64 d n => (rd n).map fun a => (.rhs (.val (.bin .xor a (.lit 0x8000000000000000))), .d d)
  | .fabs .f64 d n => (rd n).map fun a => (.rhs (.val (.bin .and a (.lit 0x7fffffffffffffff))), .d d)
  | .fmovReg .f64 d n => (rd n).map fun a => (.atom a, .d d)
  | .fmovImm .f64 d k => some (.atom (.lit (Arm64.fpExpandImm .f64 k).toNat), .d d)
  | .fmovGpr .dFromX d n => (rg n .x).map fun a => (.atom a, .d d)
  | .fmovGpr .xFromD d n => (rd n).map fun a => (.atom a, .g d)
  | _ => none

end A64Run
