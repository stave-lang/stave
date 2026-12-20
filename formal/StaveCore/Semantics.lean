import StaveCore.Ops

/-!
# Stave Core: evaluation

A fuel-indexed big-step interpreter. Every recursive call spends one unit of fuel and fuel `0`
gives `timeout`, so the functions recurse structurally on the fuel, the kernel can run them,
and a closed program's result is checked by `decide`.

`Res` separates three ways of not producing a value: a `trap` is a defined abort the compiled
program also performs, `stuck` is a state with no meaning (a type error), and `timeout` only
says the fuel ran out. Operands are evaluated left to right and the first non-`ok` result
propagates.
-/

namespace StaveCore

inductive Val where
  | int (t : IntTy) (v : BitVec (bits t))
  | bool (b : Bool)
  | unit
  /-- Arrays are values: binding or passing one copies it. -/
  | arr (vs : List Val)

/-- How a statement list ended. -/
inductive Sig where
  | normal
  | brk
  | cont
  | ret (v : Val)

inductive Res (α : Type) where
  | ok (a : α)
  | trap (k : Trap)
  | stuck
  | timeout

def Res.bind {α β : Type} : Res α → (α → Res β) → Res β
  | .ok a, f => f a
  | .trap k, _ => .trap k
  | .stuck, _ => .stuck
  | .timeout, _ => .timeout

@[simp] theorem Res.bind_ok {α β : Type} (a : α) (f : α → Res β) :
    (Res.ok a).bind f = f a := rfl

@[simp] theorem Res.bind_trap {α β : Type} (k : Trap) (f : α → Res β) :
    (Res.trap k : Res α).bind f = .trap k := rfl

@[simp] theorem Res.bind_stuck {α β : Type} (f : α → Res β) :
    (Res.stuck : Res α).bind f = .stuck := rfl

@[simp] theorem Res.bind_timeout {α β : Type} (f : α → Res β) :
    (Res.timeout : Res α).bind f = .timeout := rfl

/-- Dynamic environment, newest binding first. -/
abbrev Env := List (VarId × Val)

def nth? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: xs, k + 1 => nth? xs k

def setNth {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: xs, 0, b => b :: xs
  | a :: xs, k + 1, b => a :: setNth xs k b

def envGet : Env → VarId → Option Val
  | [], _ => none
  | (y, v) :: E, x => if x = y then some v else envGet E x

/-- Overwrites the newest binding of `x`, the one `envGet` reads. -/
def envSet : Env → VarId → Val → Env
  | [], _, _ => []
  | (y, u) :: E, x, v => if x = y then (y, v) :: E else (y, u) :: envSet E x v

/-- Leaving a scope entered at `E` drops the bindings made inside it and keeps assignments to
the outer ones: those are the last `E.length` entries. -/
def restore (E E' : Env) : Env :=
  List.drop (List.length E' - List.length E) E'

def Val.asInt (t : IntTy) : Val → Option (BitVec (bits t))
  | .int s v =>
    if h : s = t then some (cast (congrArg (fun u => BitVec (bits u)) h) v) else none
  | _ => none

def Val.asIdx (v : Val) : Option Nat :=
  match Val.asInt .usize v with
  | some b => some b.toNat
  | none => none

/-- Case split on a boolean value. `macro_inline` keeps compiled code from evaluating the arm
not taken; the kernel reduces it lazily either way. -/
@[macro_inline] def branch {α : Type} (v : Val) (t f : Res α) : Res α :=
  match v with
  | .bool true => t
  | .bool false => f
  | .int _ _ => .stuck
  | .unit => .stuck
  | .arr _ => .stuck

@[simp] theorem branch_true {α : Type} (t f : Res α) : branch (.bool true) t f = t := rfl

@[simp] theorem branch_false {α : Type} (t f : Res α) : branch (.bool false) t f = f := rfl

/-- Statement sequencing: a non-`normal` signal skips the rest of the list. -/
def seqNext (r : Sig × Env) (k : Env → Res (Sig × Env)) : Res (Sig × Env) :=
  match r with
  | (.normal, E') => k E'
  | (.brk, E') => .ok (.brk, E')
  | (.cont, E') => .ok (.cont, E')
  | (.ret v, E') => .ok (.ret v, E')

/-- After one pass of a loop body entered at `E`: `normal` and `cont` run the loop again,
`brk` ends it normally, `ret` propagates. -/
def loopNext (E : Env) (r : Sig × Env) (again : Env → Res (Sig × Env)) : Res (Sig × Env) :=
  match r with
  | (.normal, E') => again (restore E E')
  | (.cont, E') => again (restore E E')
  | (.brk, E') => .ok (.normal, restore E E')
  | (.ret v, E') => .ok (.ret v, restore E E')

def inScope (E : Env) (r : Res (Sig × Env)) : Res (Sig × Env) :=
  r.bind fun p => .ok (p.1, restore E p.2)

def intRes (t : IntTy) : Except Trap (BitVec (bits t)) → Res Val
  | .ok r => .ok (.int t r)
  | .error k => .trap k

def evalUn : UnOp → Val → Res Val
  | .neg, .int t a => intRes t (negOp t a)
  | .bnot, .int t a => .ok (.int t (~~~a))
  | .lnot, .bool b => .ok (.bool (!b))
  | _, _ => .stuck

def evalBin (op : BinOp) : Val → Val → Res Val
  | .bool _, _ => .stuck
  | .unit, _ => .stuck
  | .arr _, _ => .stuck
  | .int t a, v2 =>
    match Val.asInt t v2 with
    | some b => intRes t (binOp op t a b)
    | none => .stuck

def boolCmp : CmpOp → Bool → Val → Res Val
  | .eq, a, .bool b => .ok (.bool (decide (a = b)))
  | .ne, a, .bool b => .ok (.bool (!decide (a = b)))
  | _, _, _ => .stuck

def evalCmp (op : CmpOp) : Val → Val → Res Val
  | .bool a, v2 => boolCmp op a v2
  | .unit, _ => .stuck
  | .arr _, _ => .stuck
  | .int t a, v2 =>
    match Val.asInt t v2 with
    | some b => .ok (.bool (cmpOp op t a b))
    | none => .stuck

/-- A `bool` source is `0` or `1`. -/
def evalCast (k : CastK) (t : IntTy) : Val → Res Val
  | .int s a => .ok (.int t (castInt k s t a))
  | .bool b => .ok (.int t (castZ k t (if b then 1 else 0)))
  | .unit => .stuck
  | .arr _ => .stuck

def indexVal : Val → Val → Res Val
  | .int _ _, _ => .stuck
  | .bool _, _ => .stuck
  | .unit, _ => .stuck
  | .arr vs, i =>
    match Val.asIdx i with
    | none => .stuck
    | some k =>
      match nth? vs k with
      | some v => .ok v
      | none => .trap .bounds

def lenVal : Val → Res Val
  | .arr vs => .ok (.int .usize (BitVec.ofNat (bits .usize) (List.length vs)))
  | .int _ _ => .stuck
  | .bool _ => .stuck
  | .unit => .stuck

/-- An index chain `b[i1]..[ik]` as its base `b`, which is not itself indexed, and the index
expressions, outermost first. -/
def idxChain : Expr → Expr × List Expr
  | .index a i => ((idxChain a).1, (idxChain a).2 ++ [i])
  | e => (e, [])

/-- Evaluates the indices of a place rooted at `v` with `ev`, outermost first, and returns their
values. Each index is checked against the length of the element it selects before the next one
is evaluated: the first index out of range traps `bounds`, and the indices after it never run. -/
def evalPath (ev : Expr → Res Val) : Val → List Expr → Res (List Val)
  | _, [] => .ok []
  | v, i :: is =>
    (ev i).bind fun k => (indexVal v k).bind fun w =>
      (evalPath ev w is).bind fun ks => .ok (k :: ks)

/-- Reads the element the index values `ks` reach, outermost first. A chain is read as a place,
after `evalPath` has checked every index. -/
def readAt : Val → List Val → Res Val
  | v, [] => .ok v
  | v, k :: ks => (indexVal v k).bind fun w => readAt w ks

/-- Writes `w` at the place reached by the index values `ks`, outermost first. An assignment
calls it after `evalPath` has checked every index and the right-hand side has been evaluated. -/
def writeAt : Val → List Val → Val → Res Val
  | _, [], w => .ok w
  | .int _ _, _ :: _, _ => .stuck
  | .bool _, _ :: _, _ => .stuck
  | .unit, _ :: _, _ => .stuck
  | .arr vs, i :: ks, w =>
    match Val.asIdx i with
    | none => .stuck
    | some k =>
      match nth? vs k with
      | none => .trap .bounds
      | some old => (writeAt old ks w).bind fun nw => .ok (.arr (setNth vs k nw))

/-- A body that ends without `return` yields unit; that is only meaningful in a unit fn. -/
def finishCall (ρ : Ty) : Sig → Res Val
  | .ret v => .ok v
  | .brk => .stuck
  | .cont => .stuck
  | .normal => if ρ = .unit then .ok .unit else .stuck

def bindParams : List (VarId × Ty) → List Val → Option Env
  | [], [] => some []
  | [], _ :: _ => none
  | _ :: _, [] => none
  | (x, _) :: ps, v :: vs =>
    match bindParams ps vs with
    | some E => some ((x, v) :: E)
    | none => none

def varVal (E : Env) (x : VarId) : Res Val :=
  match envGet E x with
  | some v => .ok v
  | none => .stuck

def assignVal (E : Env) (x : VarId) (ks : List Val) (v : Val) : Res (Sig × Env) :=
  match envGet E x with
  | none => .stuck
  | some old => (writeAt old ks v).bind fun nw => .ok (.normal, envSet E x nw)

def enterFn (P : Prog) (f : FnId) (vs : List Val) (k : Fn → Env → Res Val) : Res Val :=
  match P.find? f with
  | none => .stuck
  | some fd =>
    match bindParams fd.params vs with
    | none => .stuck
    | some E => k fd E

mutual

def eval (P : Prog) : Nat → Env → Expr → Res Val
  | 0, _, _ => .timeout
  | _ + 1, _, .lit t z => .ok (.int t (ofZ t z))
  | _ + 1, _, .blit b => .ok (.bool b)
  | _ + 1, E, .var x => varVal E x
  | n + 1, E, .un op e => (eval P n E e).bind fun v => evalUn op v
  | n + 1, E, .bin op e1 e2 =>
    (eval P n E e1).bind fun v1 => (eval P n E e2).bind fun v2 => evalBin op v1 v2
  | n + 1, E, .cmp op e1 e2 =>
    (eval P n E e1).bind fun v1 => (eval P n E e2).bind fun v2 => evalCmp op v1 v2
  | n + 1, E, .land e1 e2 =>
    (eval P n E e1).bind fun v => branch v (eval P n E e2) (.ok (.bool false))
  | n + 1, E, .lor e1 e2 =>
    (eval P n E e1).bind fun v => branch v (.ok (.bool true)) (eval P n E e2)
  | n + 1, E, .cast k e t => (eval P n E e).bind fun v => evalCast k t v
  | n + 1, E, .ifte c e1 e2 =>
    (eval P n E c).bind fun v => branch v (eval P n E e1) (eval P n E e2)
  | n + 1, E, .call f es => (evalArgs P n E es).bind fun vs => callFn P n f vs
  | n + 1, E, .arrLit es => (evalArgs P n E es).bind fun vs => .ok (.arr vs)
  | n + 1, E, .arrRep e k => (eval P n E e).bind fun v => .ok (.arr (List.replicate k v))
  | n + 1, E, .index a i =>
    (eval P n E (idxChain (.index a i)).1).bind fun vb =>
      (evalPath (eval P n E) vb (idxChain (.index a i)).2).bind fun ks => readAt vb ks
  | n + 1, E, .len a => (eval P n E a).bind fun va => lenVal va

def evalArgs (P : Prog) : Nat → Env → List Expr → Res (List Val)
  | 0, _, _ => .timeout
  | _ + 1, _, [] => .ok []
  | n + 1, E, e :: es =>
    (eval P n E e).bind fun v => (evalArgs P n E es).bind fun vs => .ok (v :: vs)

/-- `requires` clauses in order: a clause's own trap propagates, `false` traps `contract`. -/
def checkReqs (P : Prog) : Nat → Env → List Expr → Res Unit
  | 0, _, _ => .timeout
  | _ + 1, _, [] => .ok ()
  | n + 1, E, c :: cs =>
    (eval P n E c).bind fun v => branch v (checkReqs P n E cs) (.trap .contract)

/-- Clauses see only the parameters; the body starts in the same environment. -/
def callFn (P : Prog) : Nat → FnId → List Val → Res Val
  | 0, _, _ => .timeout
  | n + 1, f, vs =>
    enterFn P f vs fun fd E =>
      (checkReqs P n E fd.req).bind fun _ =>
        (exec P n E fd.body).bind fun r => finishCall fd.ret r.1

def execS (P : Prog) : Nat → Env → Stmt → Res (Sig × Env)
  | 0, _, _ => .timeout
  | n + 1, E, .letS x _ _ e => (eval P n E e).bind fun v => .ok (.normal, (x, v) :: E)
  | n + 1, E, .assign x idx e =>
    (varVal E x).bind fun old => (evalPath (eval P n E) old idx).bind fun ks =>
      (eval P n E e).bind fun v => assignVal E x ks v
  | n + 1, E, .expr e => (eval P n E e).bind fun _ => .ok (.normal, E)
  | n + 1, E, .discard e => (eval P n E e).bind fun _ => .ok (.normal, E)
  | n + 1, E, .ifte c s1 s2 =>
    (eval P n E c).bind fun v =>
      branch v (inScope E (exec P n E s1)) (inScope E (exec P n E s2))
  | n + 1, E, .whileS c body =>
    (eval P n E c).bind fun v =>
      branch v
        ((exec P n E body).bind fun r =>
          loopNext E r fun E' => execS P n E' (.whileS c body))
        (.ok (.normal, E))
  | n + 1, E, .loopS body =>
    (exec P n E body).bind fun r => loopNext E r fun E' => execS P n E' (.loopS body)
  | _ + 1, E, .brk => .ok (.brk, E)
  | _ + 1, E, .cont => .ok (.cont, E)
  | _ + 1, E, .ret none => .ok (.ret .unit, E)
  | n + 1, E, .ret (some e) => (eval P n E e).bind fun v => .ok (.ret v, E)
  | n + 1, E, .block ss => inScope E (exec P n E ss)

def exec (P : Prog) : Nat → Env → List Stmt → Res (Sig × Env)
  | 0, _, _ => .timeout
  | _ + 1, E, [] => .ok (.normal, E)
  | n + 1, E, s :: ss => (execS P n E s).bind fun r => seqNext r fun E' => exec P n E' ss

end

/-- What the compiled program shows: exit code, or a panic of one kind (exit 101 with
`panic: <kind>` on stderr). `stuck` has no compiled counterpart. -/
inductive Obs where
  | exit (code : Nat)
  | panic (k : Trap)
  | stuck
  | timeout
  deriving DecidableEq, Repr

/-- `main` returning an `i32` exits with its value modulo 256; a unit `main` exits with 0. -/
def run (fuel : Nat) (P : Prog) : Obs :=
  match callFn P fuel P.main [] with
  | .ok (.int .i32 v) => .exit (v.toNat % 256)
  | .ok .unit => .exit 0
  | .ok _ => .stuck
  | .trap k => .panic k
  | .stuck => .stuck
  | .timeout => .timeout

end StaveCore
