import IrCalls.Sound
import IrKit.Spoil
set_option autoImplicit false

namespace Ir.Calls

open Spoil (Mut)

def renamed (a b : Vid) (o : Opnd) : Opnd := match o with | .val v => if v = a then .val b else o | _ => o

def renameTarget (a b : Vid) (t : Target) : Target := { t with args := t.args.map (renamed a b) }

def renameTerm (a b : Vid) : Term → Term
  | .br t => .br (renameTarget a b t)
  | .cbr c t f => .cbr (renamed a b c) (renameTarget a b t) (renameTarget a b f)
  | .switch c cs d => .switch (renamed a b c) (cs.map fun x => (x.1, renameTarget a b x.2)) (renameTarget a b d)
  | .ret o => .ret (o.map (renamed a b))
  | .unreachable => .unreachable

def renameAll (a b : Vid) (bs : Array Block) : Array Block :=
  bs.map fun k => { k with insts := k.insts.map fun i => { i with args := i.args.map (renamed a b) }, term := renameTerm a b k.term }

def slotNames (b : Block) : List (Vid × Option Ty) :=
  b.insts.toList.filterMap fun i => if i.op = .slot then i.res.map (·, i.ty) else none

def sharedSlots (bs : Array Block) : List Mut :=
  let l := ((bs[0]?).map slotNames).getD []
  l.zipIdx.flatMap fun (s, k) =>
    match (l.take k).reverse.find? (·.2 == s.2) with
    | some t => [⟨"one slot for two", s!"0.{k}", renameAll s.1 t.1 bs⟩, ⟨"one slot for two", s!"0.{k}", renameAll t.1 s.1 bs⟩]
    | none => []

def isLoad (o : Op) : Bool := match o with | .load => true | .vecMem o => o.loads | _ => false

def loadAgain (bs : Array Block) : List Mut :=
  bs.toList.zipIdx.flatMap fun (b, k) =>
    let l := b.insts.toList.zipIdx
    l.flatMap fun (i, p) => match i.res with
      | some r => if isLoad i.op then
          match (l.drop (p + 1)).find? fun j => j.1.op == i.op && j.1.ty == i.ty with
          | some (j, q) => match j.res with
            | some r' => [⟨"load reused", s!"{k}.{q}", renameAll r' r (bs.modify k fun b => { b with insts := b.insts.eraseIdx! q })⟩]
            | none => []
          | none => []
        else []
      | none => []

def callTwice (A : Module) (f : FnId) (bs : Array Block) : List Mut :=
  (plan A f bs 0).1.copies.toList.drop 1 |>.filterMap fun c =>
    let k := ownSlots A c.fn
    if k = 0 then none else
      let l := ((bs[0]?).map slotNames).getD []
      match l[c.base]?, l.find? fun s => (l[c.base]?.map fun t => s.1 != t.1 && s.2 == t.2) == some true with
      | some s, some t => some ⟨"slot of another call", s!"0.{c.base}", renameAll s.1 t.1 bs⟩
      | _, _ => none

def slotFaults (A : Module) (f : FnId) (bs : Array Block) : List Mut :=
  (sharedSlots bs ++ loadAgain bs ++ callTwice A f bs).filter fun m => m.bs != bs

def faults (A : Module) (f : FnId) (T : Types) (bs : Array Block) : List Mut := Spoil.muts T bs ++ slotFaults A f bs

end Ir.Calls
