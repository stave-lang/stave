import IrWf.Rule
set_option autoImplicit false

namespace Ir.Wf.Fault

structure Fault where
  kind : String
  op : String
  blk : Nat
  bs : Array Block

def change (bs : Array Block) (b p : Nat) (g : Inst → Inst) : Array Block :=
  bs.modify b fun k => { k with insts := k.insts.modify p g }

def close (bs : Array Block) (b : Nat) (t : Term) : Array Block := bs.modify b fun k => { k with term := t }

def label (o : Op) : String := (((repr o).pretty 200).splitOn " ").getD 0 "" |>.replace "Ir.Op." ""

def shorter (g : Target) : Target := { g with args := g.args.dropLast }

def all (T : Types) (bs : Array Block) : List Fault := Id.run do
  let N := Names.make bs
  let D := Dom.find bs
  let defs := (bs.toList.flatMap Block.defs).toArray
  let other := fun (v : Vid) (want : Ty → Bool) (seed : Nat) =>
    (List.range (min defs.size 40)).findSome? fun k =>
      let d := defs.getD ((seed + k) % defs.size) (0, 0)
      if d.1 != v && want d.2 then some d.1 else none
  let mut out : List Fault := []
  for (k, b) in bs.toList.zipIdx do
    let np := k.params.length
    let early := fun p (t : Ty) => (k.insts.toList.drop p).findSome? fun i =>
      match i.res with | some r => if i.ty == some t then some r else none | none => none
    for (i, p) in k.insts.toList.zipIdx do
      let add := fun (o : List Fault) kind g => ⟨kind, label i.op, b, change bs b p g⟩ :: o
      for (a, n) in i.args.zipIdx do
        if let .val v := a then
          let t := (N.ty v).getD 0
          if let some w := early p t then out := add out "read before its definition" fun i => { i with args := i.args.set n (.val w) }
          if let some w := other v (· == t) (v + 7) then
            if N.at_ w != b && !D.le (N.at_ w) b then
              out := add out "read where its block does not dominate" fun i => { i with args := i.args.set n (.val w) }
          if let some w := other v (fun u => u != t && T.key u != T.key t) v then
            if N.sees D b (np + p) w then
              out := add out "operand of another type" fun i => { i with args := i.args.set n (.val w) }
              out := add out "operand and its type of another type" fun i =>
                { i with args := i.args.set n (.val w), tys := i.tys.set n (N.ty w) }
      if !i.args.isEmpty then
        out := add out "missing operand" fun i => { i with args := i.args.dropLast, tys := i.tys.dropLast }
      if let some r := i.res then
        if let some w := other r (fun _ => true) (r + 3) then out := add out "second definition" fun i => { i with res := some w }
        if let some t := i.ty then
          if let some w := other r (fun u => T.key u != T.key t) r then out := add out "result of another type" fun i => { i with ty := N.ty w }
      if i.op == .checkBounds then
        if let some t := (List.range T.keys.size).find? fun t => T.key t == .int true .w64 then
          out := add out "signed bounds" fun i => { i with tys := i.tys.map fun _ => some t }
    let addT := fun (o : List Fault) kind t => ⟨kind, "end", b, close bs b t⟩ :: o
    match k.term with
    | .br g =>
      out := addT out "jump to the first block" (.br { g with blk := 0 })
      out := addT out "jump to a missing block" (.br { g with blk := bs.size })
      if !g.args.isEmpty then out := addT out "missing jump value" (.br (shorter g))
    | .cbr c g h =>
      out := addT out "jump to the first block" (.cbr c { g with blk := 0 } h)
      if !g.args.isEmpty then out := addT out "missing jump value" (.cbr c (shorter g) h)
      if !h.args.isEmpty then out := addT out "missing jump value" (.cbr c g (shorter h))
      if let .val v := c then
        if let some w := other v (fun u => T.key u != .bool) v then
          if N.sees D b (np + k.insts.size) w then out := addT out "branch on another type" (.cbr (.val w) g h)
    | .switch c cs d =>
      out := addT out "jump to the first block" (.switch c cs { d with blk := 0 })
      if let x :: _ := cs then out := addT out "value twice" (.switch c (x :: cs) d)
    | .ret (some (.val v)) =>
      out := addT out "missing result" (.ret none)
      if let some w := other v (fun u => some (T.key u) != (N.ty v).map T.key) v then
        if N.sees D b (np + k.insts.size) w then out := addT out "result of another type" (.ret (some (.val w)))
    | _ => pure ()
  return out

def refused (M : Module) (r : Array Nat) (x : Fn) (g : Fault) : Bool :=
  let y := { x with body := some g.bs }
  (y.flaw M).isSome || (fn M r y).toOption.isNone

def dead (x : Fn) (g : Fault) : Bool := !(Dom.find (x.body.getD #[])).reached g.blk

end Ir.Wf.Fault
