import StaveCore.Syntax

namespace StaveOwn

open StaveCore (IntTy BinOp CmpOp UnOp CastK)

abbrev VarId := Nat
abbrev FnId := Nat
abbrev TypeId := Nat

inductive Ty where
  | int (t : IntTy)
  | bool
  | unit
  | adt (d : TypeId)
  | opt (t : Ty)
  | arr (t : Ty) (n : Nat)
  | ref (isMut : Bool) (t : Ty)
  | slice (isMut : Bool) (t : Ty)
  deriving DecidableEq, Repr, Inhabited

inductive Head where
  | user (d : TypeId)
  | opt (t : Ty)
  deriving DecidableEq, Repr, Inhabited

inductive Pat where
  | wild
  | bind (moves : Bool) (x : VarId)
  | int (z : Int)
  | bool (b : Bool)
  | con (h : Head) (k : Nat) (ps : List Pat)
  deriving Repr, Inhabited

mutual

inductive Expr where
  | int (t : IntTy) (z : Int)
  | opaque (t : IntTy) (z : Int)
  | bool (b : Bool)
  | copy (p : Place)
  | move (x : VarId)
  | ref (isMut : Bool) (p : Place)
  | sub (isMut : Bool) (p : Place) (lo hi : Expr)
  | len (p : Place)
  | un (op : UnOp) (e : Expr)
  | bin (op : BinOp) (e1 e2 : Expr)
  | cmp (op : CmpOp) (e1 e2 : Expr)
  | land (e1 e2 : Expr)
  | lor (e1 e2 : Expr)
  | cast (k : CastK) (e : Expr) (t : IntTy)
  | ifte (c e1 e2 : Expr)
  | con (h : Head) (k : Nat) (es : List Expr)
  | arr (es : List Expr)
  | call (f : FnId) (es : List Expr)
  | replace (r e : Expr)
  | swap (r1 r2 : Expr)
  | drop (e : Expr)

inductive Place where
  | var (x : VarId)
  | tmp (e : Expr)
  | field (p : Place) (i : Nat)
  | index (p : Place) (e : Expr)
  | deref (p : Place)

end

deriving instance Repr for Expr, Place

instance : Inhabited Expr := ⟨.bool false⟩
instance : Inhabited Place := ⟨.var 0⟩

inductive Stmt where
  | at (line : Nat) (st : Stmt)
  | decl (x : VarId) (isMut : Bool) (τ : Ty) (e : Option Expr)
  | letP (q : Pat) (p : Place)
  | assign (p : Place) (e : Expr)
  | opAssign (op : BinOp) (p : Place) (e : Expr)
  | expr (e : Expr)
  | print (tag : Nat) (ps : List Place)
  | ifte (c : Expr) (thn els : List Stmt)
  | matchS (p : Place) (arms : List (Pat × List Stmt))
  | whileS (c : Expr) (body : List Stmt)
  | loopS (body : List Stmt)
  | forRange (x : VarId) (t : IntTy) (lo hi : Expr) (incl : Bool) (body : List Stmt)
  | forArr (q : Pat) (e : Expr) (body : List Stmt)
  | brk
  | cont
  | ret (e : Option Expr)
  | block (ss : List Stmt)
  deriving Repr, Inhabited

structure TypeDecl where
  isEnum : Bool
  isCopy : Bool
  hasDrop : Bool
  ctors : List (List Ty)
  deriving DecidableEq, Repr, Inhabited

structure Fn where
  params : List (VarId × Ty)
  ret : Ty
  body : List Stmt
  deriving Repr, Inhabited

structure Prog where
  types : List TypeDecl
  fns : List Fn
  main : FnId
  deriving Repr, Inhabited

end StaveOwn
