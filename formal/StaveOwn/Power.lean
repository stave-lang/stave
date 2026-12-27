import StaveOwn.Walk

namespace StaveOwn.Power

open StaveCore (IntTy BinOp CmpOp Mode ArOp)

structure Change where
  expr : Expr → Option Expr := fun _ => none
  stmt : Ty → Stmt → Option Stmt := fun _ _ => none

def visit {α : Type} (a : α) (b : Option α) : StateM Nat α := do
  match b with
  | none => return a
  | some b =>
    let k ← get
    set (k - 1)
    return if k = 1 then b else a

def whole (c : Change) (P : Prog) : StateM Nat Prog :=
  Walk.prog ⟨fun e => visit e (c.expr e), fun r st => visit st (c.stmt r st)⟩ P

def far : Nat := 1000000000

def sites (c : Change) (P : Prog) : Nat := far - ((whole c P).run far).2

def «at» (c : Change) (k : Nat) (P : Prog) : Prog := ((whole c P).run (k + 1)).1

def edge : Expr → Option Expr
  | .cmp .lt a b => some (.cmp .le a b)
  | .cmp .le a b => some (.cmp .lt a b)
  | .cmp .gt a b => some (.cmp .ge a b)
  | .cmp .ge a b => some (.cmp .gt a b)
  | _ => none

def kinds : List (String × Change) := [
  ("`<` as `<=`", { expr := edge }),
  ("branches of an `if` swapped", { stmt := fun _ st => match st with
    | .ifte c a b => some (.ifte c b a)
    | _ => none }),
  ("branches of a value `if` swapped", { expr := fun e => match e with
    | .ifte c a b => some (.ifte c b a)
    | _ => none }),
  ("`&&` as `||`", { expr := fun e => match e with
    | .land a b => some (.lor a b)
    | .lor a b => some (.land a b)
    | _ => none }),
  ("store left out", { stmt := fun _ st => match st with
    | .assign _ e => some (.expr (.drop e))
    | .opAssign _ _ e => some (.expr (.drop e))
    | _ => none }),
  ("returned number off by one", { stmt := fun r st => match r, st with
    | .int t, .ret (some e) => some (.ret (some (.bin (.arith .add .wrap) e (.int t 1))))
    | _, _ => none }),
  ("returned bool negated", { stmt := fun r st => match r, st with
    | .bool, .ret (some e) => some (.ret (some (.un .lnot e)))
    | _, _ => none }),
  ("wrapping as saturating", { expr := fun e => match e with
    | .bin (.arith o .wrap) a b => some (.bin (.arith o .sat) a b)
    | _ => none }),
  ("`&` as `|`", { expr := fun e => match e with
    | .bin .band a b => some (.bin .bor a b)
    | _ => none }),
  ("sub-slice shorter by one", { expr := fun e => match e with
    | .sub m p lo (.int t z) => some (.sub m p lo (.int t (z - 1)))
    | _ => none }),
  ("`mem.drop` left out, dropped at the end of the block", { stmt := fun _ st => match st with
    | .expr (.drop (.move _)) => some (.block [])
    | _ => none })]

end StaveOwn.Power
