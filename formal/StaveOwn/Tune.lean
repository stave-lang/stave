import Oracle.Rng
import StaveOwn.Walk

namespace StaveOwn.Tune

open StaveCore (IntTy BinOp nth?)
open Oracle (Rng)

def free : Int := 2 ^ 70

def tagged : Nat := 100000

def depth : Nat := 600

structure Probes where
  first : Nat
  types : Array IntTy := #[]

def probe : Expr → StateM Probes Expr
  | .cmp op e (.int t z) =>
    if z < free then pure (.cmp op e (.int t z))
    else modifyGet fun s =>
      (.cmp op (.call (s.first + s.types.size) [e]) (.int t (z - free)),
        { s with types := s.types.push t })
  | e => pure e

def probed (P : Prog) : Prog × Nat :=
  let (Q, s) := (Walk.prog { expr := probe } P).run { first := P.fns.length }
  let fns := s.types.toList.zipIdx.map fun (t, k) =>
    (⟨[(0, .int t)], .int t, [.print (tagged + k) [.var 0], .ret (some (.copy (.var 0)))]⟩ : Fn)
  ({ Q with fns := Q.fns ++ fns }, s.types.size)

def seen (o : Outcome) (n : Nat) : Array (List Int) :=
  o.lines.foldl (init := Array.replicate n []) fun a l => match l with
    | .print tag [.int v] => if tag ≥ tagged then a.modify (tag - tagged) (v :: ·) else a
    | _ => a

structure Pick where
  rng : Rng
  at_ : Nat := 0
  values : Array (List Int)
  last : Bool

def settle : Expr → StateM Pick Expr
  | .cmp op e (.int t z) =>
    if z < free then pure (.cmp op e (.int t z))
    else modifyGet fun s =>
      let (a, r) := s.rng.next
      let (b, r) := r.next
      let vs := s.values.getD s.at_ []
      let v := vs.getD (b.toNat % max 1 vs.length) 0
      let s := { s with rng := r, at_ := s.at_ + 1 }
      let k := a.toNat % 100
      let z' := if vs.isEmpty then (if s.last then z - free else z)
        else if k < 60 then v
        else if !s.last then z
        else StaveCore.clamp t (if k < 80 then v + 1 else v - 1)
      (.cmp op e (.int t z'), s)
  | e => pure e

def rounds : Nat → Rng → Prog → Prog
  | 0, _, P => P
  | n + 1, rng, P =>
    let (Q, k) := probed P
    let o := run depth Q
    let (P, s) := (Walk.prog { expr := settle } P).run
      { rng := rng, values := seen o k, last := n = 0 }
    rounds n s.rng P

def guarded : Expr → StateM Unit Expr
  | .cmp op a (.int t z) =>
    let never := (op = .lt || op = .ge) && !StaveCore.signed t && z = 0
    pure (.cmp op a (.int t (if never then 1 else z)))
  | .cmp op (.int t z) b =>
    let never := (op = .gt || op = .le) && !StaveCore.signed t && z = 0
    pure (.cmp op (.int t (if never then 1 else z)) b)
  | .bin .rem a (.bin .band b (.int t z)) =>
    let d : Expr := .bin .band b (.int t z)
    pure (.bin .rem a (if StaveCore.signed t then d else .bin (.arith .add .chk) d (.int t 1)))
  | e => pure e

def keepProofs (P : Prog) : Prog := ((Walk.prog { expr := guarded } P).run ()).1

def constE : Expr → Option StaveCore.Val
  | .int t z => some (.int t (StaveCore.ofZ t z))
  | .un op e => (constE e).bind fun v => scalar (StaveCore.evalUn op v)
  | .bin op a b => (constE a).bind fun u => (constE b).bind fun v => scalar (StaveCore.evalBin op u v)
  | .cast k e t => (constE e).bind fun v => scalar (StaveCore.evalCast k t v)
  | _ => none
where
  scalar : StaveCore.Res StaveCore.Val → Option StaveCore.Val
    | .ok (.int t v) => some (.int t v)
    | _ => none

def traps : StaveCore.Res StaveCore.Val → Bool
  | .trap _ => true
  | _ => false

def byRight : BinOp → Bool
  | .div | .rem | .shl | .shr => true
  | _ => false

def alwaysTraps (op : BinOp) (a b : Expr) : Bool :=
  match constE b, constE a with
  | some v, some u => traps (StaveCore.evalBin op u v)
  | some (.int t v), none => byRight op && traps (StaveCore.evalBin op (.int t 0) (.int t v))
  | _, _ => false

def veil (e : Expr) : Expr :=
  match constE e with
  | some (.int t v) => .opaque t (StaveCore.toZ t v)
  | _ => e

def hidden : Expr → StateM Unit Expr
  | .bin op a b => pure (.bin op a (if alwaysTraps op a b then veil b else b))
  | .un op e => pure (.un op (if ((constE e).map (StaveCore.evalUn op)).any traps then veil e else e))
  | .cast k e t => pure (.cast k (if ((constE e).map (StaveCore.evalCast k t)).any traps then veil e else e) t)
  | e => pure e

def hiddenS (_ : Ty) : Stmt → StateM Unit Stmt
  | .opAssign op p e => pure (.opAssign op p (if alwaysTraps op (.copy p) e then veil e else e))
  | st => pure st

def hideTraps (P : Prog) : Prog := ((Walk.prog { expr := hidden, stmt := hiddenS } P).run ()).1

end StaveOwn.Tune
