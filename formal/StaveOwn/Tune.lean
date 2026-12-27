import Oracle.Rng
import StaveOwn.Walk

namespace StaveOwn.Tune

open StaveCore (IntTy nth?)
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

end StaveOwn.Tune
