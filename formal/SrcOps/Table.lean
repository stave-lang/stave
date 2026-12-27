import Ir.Act
set_option autoImplicit false

namespace Ir.Src

structure Place where
  line : Nat
  col : Nat
  file : List UInt8
deriving DecidableEq, Repr

inductive Want
  | arith (o : Arith) (signed : Bool) (w : IntW)
  | index
  | range
deriving DecidableEq, Repr

structure Row where
  want : Want
  place : Place
deriving DecidableEq, Repr

def place? (B : Tables) (i : Inst) : Option Place :=
  i.site.bind fun n => (B.sites[n]?).map fun s => ⟨s.line, s.col, s.file⟩

def told (T : Types) (i : Inst) : Option Want :=
  match i.op with
  | .arith o => match i.ty.map T.key with
    | some (.int s w) => some (.arith o s w)
    | _ => none
  | .checkBounds => some .index
  | .panic .bounds => some .range
  | _ => none

def constant : Opnd → Bool | .int _ _ => true | _ => false

def picks (i : Inst) : Bool := i.op == .get || i.op == .set
def fixed (i : Inst) : Bool := constant (i.args.getD 1 (.val 0))

def meets (T : Types) (i : Inst) (w : Want) : Bool := told T i == some w || w == .index && picks i

def plain (T : Types) (i : Inst) : Bool :=
  !T.param i.op (i.ty.getD 0) (i.tys.map fun u => match u with | some u => T.key u | none => .int true .w64)

inductive Fault
  | missing (r : Row)
  | extra (w : Want) (p : Option Place)
  | stray (k : TrapKind) (p : Option Place)
  | pick (p : Option Place)
  | lanes (p : Option Place)
deriving DecidableEq, Repr

def faultAt (B : Tables) (rs : List Row) (i : Inst) : Option Fault :=
  let p := place? B i
  match told B.types i with
  | some w =>
    if !plain B.types i then some (.lanes p)
    else match p with
      | none => some (.extra w none)
      | some q => if rs.contains ⟨w, q⟩ then none else some (.extra w p)
  | none => match i.op with
    | .panic .overflow => some (.stray .overflow p)
    | .panic .divByZero => some (.stray .divByZero p)
    | .arith _ => if (B.types.key (i.ty.getD 0)).opaque then none else some (.lanes p)
    | .get | .set =>
      if fixed i then none else match p with
        | none => some (.pick none)
        | some q => if rs.contains ⟨.index, q⟩ then none else some (.pick p)
    | _ => none

def insts (bs : Array Block) : List Inst := bs.toList.flatMap fun b => b.insts.toList

def answers (B : Tables) (r : Row) (i : Inst) : Bool := place? B i == some r.place && meets B.types i r.want

def lacks (B : Tables) (is : List Inst) (rs : List Row) (r : Row) : Bool :=
  decide ((is.filter (answers B r)).length < rs.count r)

def faults (B : Tables) (bs : Array Block) (rs : List Row) : List Fault :=
  let is := insts bs
  (rs.filter (lacks B is rs)).map .missing ++ is.filterMap (faultAt B rs)

def accepts (M : Module) (f : FnId) (rs : List Row) : Bool :=
  match M.body? f with
  | some bs => (faults M.tab bs rs).isEmpty
  | none => false

end Ir.Src
