import StaveOwn.Semantics

namespace StaveOwn.Walk

open StaveCore (IntTy BinOp CmpOp)

structure Act (σ : Type) where
  expr : Expr → StateM σ Expr := pure
  stmt : Ty → Stmt → StateM σ Stmt := fun _ st => pure st

mutual

def onE {σ : Type} (c : Act σ) : Expr → StateM σ Expr
  | .int t z => c.expr (.int t z)
  | .opaque t z => pure (.opaque t z)
  | .bool b => pure (.bool b)
  | .copy p => do return .copy (← onP c p)
  | .move x => pure (.move x)
  | .ref m p => do return .ref m (← onP c p)
  | .sub m p e1 e2 => do
    let e : Expr := .sub m (← onP c p) (← onE c e1) (← onE c e2)
    c.expr e
  | .len p => do return .len (← onP c p)
  | .un op e => do
    let e : Expr := .un op (← onE c e)
    c.expr e
  | .bin op e1 e2 => do
    let e : Expr := .bin op (← onE c e1) (← onE c e2)
    c.expr e
  | .cmp op e1 e2 => do
    let e : Expr := .cmp op (← onE c e1) (← onE c e2)
    c.expr e
  | .land e1 e2 => do
    let e : Expr := .land (← onE c e1) (← onE c e2)
    c.expr e
  | .lor e1 e2 => do
    let e : Expr := .lor (← onE c e1) (← onE c e2)
    c.expr e
  | .cast k e t => do
    let e : Expr := .cast k (← onE c e) t
    c.expr e
  | .ifte a e1 e2 => do
    let e : Expr := .ifte (← onE c a) (← onE c e1) (← onE c e2)
    c.expr e
  | .con h k es => do return .con h k (← onEs c es)
  | .arr es => do return .arr (← onEs c es)
  | .call f es => do return .call f (← onEs c es)
  | .replace r e => do return .replace (← onE c r) (← onE c e)
  | .swap r1 r2 => do return .swap (← onE c r1) (← onE c r2)
  | .drop e => do return .drop (← onE c e)
termination_by structural e => e

def onEs {σ : Type} (c : Act σ) : List Expr → StateM σ (List Expr)
  | [] => pure []
  | e :: es => do return (← onE c e) :: (← onEs c es)
termination_by structural es => es

def onP {σ : Type} (c : Act σ) : Place → StateM σ Place
  | .var x => pure (.var x)
  | .tmp e => do return .tmp (← onE c e)
  | .field p i => do return .field (← onP c p) i
  | .index p e => do return .index (← onP c p) (← onE c e)
  | .deref p => do return .deref (← onP c p)
termination_by structural p => p

end

mutual

def onS {σ : Type} (c : Act σ) (r : Ty) : Stmt → StateM σ Stmt
  | .at l st => do return .at l (← onS c r st)
  | .decl x m t none => pure (.decl x m t none)
  | .decl x m t (some e) => do return .decl x m t (some (← onE c e))
  | .letP q p => do return .letP q (← onP c p)
  | .assign p e => do
    let st : Stmt := .assign (← onP c p) (← onE c e)
    c.stmt r st
  | .opAssign op p e => do
    let st : Stmt := .opAssign op (← onP c p) (← onE c e)
    c.stmt r st
  | .expr e => do
    let st : Stmt := .expr (← onE c e)
    c.stmt r st
  | .print tag ps => pure (.print tag ps)
  | .ifte e a b => do
    let st : Stmt := .ifte (← onE c e) (← onL c r a) (← onL c r b)
    c.stmt r st
  | .matchS p arms => do return .matchS (← onP c p) (← onA c r arms)
  | .whileS e body => do return .whileS (← onE c e) (← onL c r body)
  | .loopS body => do return .loopS (← onL c r body)
  | .forRange x t lo hi incl body => do
    return .forRange x t (← onE c lo) (← onE c hi) incl (← onL c r body)
  | .forArr q e body => do return .forArr q (← onE c e) (← onL c r body)
  | .brk => pure .brk
  | .cont => pure .cont
  | .ret none => pure (.ret none)
  | .ret (some e) => do
    let st : Stmt := .ret (some (← onE c e))
    c.stmt r st
  | .block ss => do return .block (← onL c r ss)
termination_by structural st => st

def onL {σ : Type} (c : Act σ) (r : Ty) : List Stmt → StateM σ (List Stmt)
  | [] => pure []
  | st :: ss => do return (← onS c r st) :: (← onL c r ss)
termination_by structural ss => ss

def onA {σ : Type} (c : Act σ) (r : Ty) : List (Pat × List Stmt) → StateM σ (List (Pat × List Stmt))
  | [] => pure []
  | (q, ss) :: rest => do return (q, ← onL c r ss) :: (← onA c r rest)
termination_by structural arms => arms

end

def prog {σ : Type} (c : Act σ) (P : Prog) : StateM σ Prog := do
  let fns ← P.fns.mapM fun f => do return { f with body := ← onL c f.ret f.body }
  return { P with fns := fns }

end StaveOwn.Walk
