/-!
# Stave Core: abstract syntax

A first-order fragment of Stave: fixed-width integers, `bool`, unit and fixed-length arrays;
`let`/`let mut`, assignment to locals and nested elements, `if`, `while`, `loop`,
`break`/`continue`, `return`, and calls with `requires` clauses.

Variables and fns are named by numbers. A surface spelling carries no meaning, and number
equality reduces in the kernel, so closed programs evaluate by `decide`.
-/

namespace StaveCore

abbrev VarId := Nat
abbrev FnId := Nat

inductive IntTy where
  | i8 | i16 | i32 | i64 | isize
  | u8 | u16 | u32 | u64 | usize
  deriving DecidableEq, Repr, Inhabited

/-- `isize` and `usize` are 64 bits wide, yet distinct from `i64` and `u64`. -/
def bits : IntTy → Nat
  | .i8 | .u8 => 8
  | .i16 | .u16 => 16
  | .i32 | .u32 => 32
  | .i64 | .u64 | .isize | .usize => 64

def signed : IntTy → Bool
  | .i8 | .i16 | .i32 | .i64 | .isize => true
  | .u8 | .u16 | .u32 | .u64 | .usize => false

inductive Ty where
  | int (t : IntTy)
  | bool
  | unit
  | arr (elem : Ty) (n : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Arithmetic mode: `+` traps on overflow, `+%` wraps, `+|` saturates. -/
inductive Mode where
  | chk | wrap | sat
  deriving DecidableEq, Repr

inductive ArOp where
  | add | sub | mul
  deriving DecidableEq, Repr

inductive BinOp where
  | arith (o : ArOp) (m : Mode)
  | div | rem
  | band | bor | bxor
  /-- `<<`: traps unless the amount is in `[0, bits)`; bits shifted out are dropped. -/
  | shl
  /-- `>>`: traps unless the amount is in `[0, bits)`; arithmetic on signed types. -/
  | shr
  /-- `<<%`: the amount is taken modulo the width; never traps. -/
  | shlw
  deriving DecidableEq, Repr

inductive CmpOp where
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq, Repr

/-- `-`, `~`, `!`. -/
inductive UnOp where
  | neg | bnot | lnot
  deriving DecidableEq, Repr

/-- `as` (lossless only), `as%` (wrap), `as|` (saturate). -/
inductive CastK where
  | exact | wrap | sat
  deriving DecidableEq, Repr

inductive Expr where
  /-- An integer literal carries its type, as the suffix does in the source. -/
  | lit (t : IntTy) (z : Int)
  | blit (b : Bool)
  | var (x : VarId)
  | un (op : UnOp) (e : Expr)
  | bin (op : BinOp) (e1 e2 : Expr)
  | cmp (op : CmpOp) (e1 e2 : Expr)
  /-- Short-circuit `&&`. -/
  | land (e1 e2 : Expr)
  /-- Short-circuit `||`. -/
  | lor (e1 e2 : Expr)
  | cast (k : CastK) (e : Expr) (t : IntTy)
  /-- Value `if c then e1 else e2`. -/
  | ifte (c e1 e2 : Expr)
  | call (f : FnId) (args : List Expr)
  /-- `[e1, .., en]`. The element type is not written, so it is not stored. -/
  | arrLit (es : List Expr)
  /-- `[e; n]`. -/
  | arrRep (e : Expr) (n : Nat)
  | index (a i : Expr)
  /-- `a.len()`. -/
  | len (a : Expr)

inductive Stmt where
  /-- `let [mut] x: τ = e;` scopes over the rest of its statement list. -/
  | letS (x : VarId) (isMut : Bool) (τ : Ty) (e : Expr)
  /-- `x[i1]..[ik] = e;`, indices outermost first. -/
  | assign (x : VarId) (idx : List Expr) (e : Expr)
  /-- `e;`. Only a call of a unit fn is well typed here. -/
  | expr (e : Expr)
  /-- `let _ = e;`. -/
  | discard (e : Expr)
  | ifte (c : Expr) (thn els : List Stmt)
  | whileS (c : Expr) (body : List Stmt)
  | loopS (body : List Stmt)
  | brk
  | cont
  /-- `return e;` or `return;`. -/
  | ret (e : Option Expr)
  /-- `{ .. }`. -/
  | block (ss : List Stmt)

structure Fn where
  name : FnId
  /-- The `rec` mark. The compiler demands it exactly on fns in a call cycle; it does not
  change what a program means, so typing and evaluation ignore it. -/
  isRec : Bool
  params : List (VarId × Ty)
  ret : Ty
  /-- `requires` clauses, checked in order at entry. -/
  req : List Expr
  body : List Stmt

structure Prog where
  fns : List Fn
  main : FnId

def findFn : List Fn → FnId → Option Fn
  | [], _ => none
  | fd :: fs, f => if fd.name = f then some fd else findFn fs f

/-- The first fn with that name. -/
def Prog.find? (P : Prog) (f : FnId) : Option Fn := findFn P.fns f

end StaveCore
