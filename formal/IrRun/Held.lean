import Ir
import Std.Data.HashMap
set_option autoImplicit false

namespace Ir

def Types.cellsIn (T : Types) (cell : Option Nat) : Nat → Ty → Nat → List (Nat × Nat)
  | 0, t, o => [(o, (T.lay t).size)]
  | n + 1, t, o =>
    let row := fun (us : List Ty) (k : Nat) =>
      (us.zip ((T.lay t).offs.getD k [])).flatMap fun p => T.cellsIn cell n p.1 (o + p.2)
    match T.key t with
    | .tuple us => row us 0
    | .array u m => match T.cellsIn cell n u 0 with
      | [] => []
      | l => (List.range m).flatMap fun i => l.map fun p => (o + i * (T.lay u).size + p.1, p.2)
    | .adt d _ =>
      if cell == some d then [(o, (T.lay t).size)]
      else match T.shape t with
        | .struct us => row us 0
        | .enum vs => vs.zipIdx.flatMap fun v => row v.1 v.2
    | _ => []

structure Holding.Behind where
  param : Nat
  size : Nat
  cells : List (Nat × Nat)

def Fn.behind (B : Tables) (f : Fn) : List Holding.Behind :=
  (((f.body.bind (·[0]?)).map (·.params)).getD []).zipIdx.filterMap fun p =>
    match B.types.key p.1.2 with
    | .ref false u =>
      if B.types.wide u then none
      else match B.types.key u with
        | .adt d _ => if B.cell == some d then none else some ⟨p.2, (B.types.lay u).size, B.types.cellsIn B.cell B.types.depth u 0⟩
        | _ => some ⟨p.2, (B.types.lay u).size, B.types.cellsIn B.cell B.types.depth u 0⟩
    | _ => none

structure Holding.Loan where
  depth : Nat
  start : Nat
  fn : FnId
  param : Nat
  base : Word
  size : Nat
  cells : List (Nat × Nat)

def Holding.Loan.covers (e : Holding.Loan) (a : Word) (n : Nat) : Bool :=
  let o := (a - e.base).toNat
  decide (o + n ≤ e.size) && e.cells.all fun c => decide (o + n ≤ c.1 || c.1 + c.2 ≤ o)

inductive Holding.Turn | stay | call | ret deriving DecidableEq

structure Holding.Seen where
  time : Nat
  value : Cells

structure Holding where
  behind : Array (List Holding.Behind)
  depth : Nat := 1
  turn : Holding.Turn := .stay
  time : Nat := 0
  open_ : List Holding.Loan := []
  reads : Std.HashMap (Nat × Nat) Holding.Seen := {}
  entries : Nat := 0
  through : Nat := 0
  again : Nat := 0
  found : List String := []

def Holding.new (M : Module) : Holding := { behind := M.fns.map fun f => (f.map (·.behind M.tab)).getD [] }

def Holding.shown (l : Cells) : String := " ".intercalate (l.map fun c => match c with | some b => toString b.toNat | none => "?")

def Holding.near : Nat := 32

def Holding.read (M : Module) (h : Holding) (fr : Frame) (a : Word) (n : Nat) (v : Cells) : Holding :=
  let key := (a.toNat, n)
  let was : Option Holding.Seen := h.reads[key]?
  let here := (h.open_.take Holding.near).filter (·.covers a n)
  let twice := was.any fun w => here.any fun e => decide (e.start ≤ w.time)
  let bad := match was with
    | some w => if w.value == v then none else (h.open_.find? fun (e : Holding.Loan) => decide (e.start ≤ w.time) && e.covers a n)
    | none => none
  let path := fun (f : FnId) => ((M.head? f).map (·.path)).getD "?"
  let found := match bad, was with
    | some e, some w =>
      let line := s!"{path e.fn} parameter {e.param} bytes {(a - e.base).toNat}..{(a - e.base).toNat + n}: {Holding.shown w.value} then {Holding.shown v}, read in b{fr.blk}.{fr.pos} of {path fr.fn}"
      if h.found.contains line || h.found.length ≥ 100 then h.found else h.found ++ [line]
    | _, _ => h.found
  { h with
    reads := h.reads.insert key ⟨h.time, v⟩, found
    through := h.through + (if here.isEmpty then 0 else 1)
    again := h.again + (if twice then 1 else 0) }

def Holding.enter (h : Holding) (fr : Frame) (M : Module) : Holding :=
  let depth := h.depth + 1
  match h.behind.getD fr.fn [] with
  | [] => { h with depth }
  | l =>
    let ps := (((M.block? fr.fn 0).map (·.params)).getD [])
    let es := l.map fun b => ⟨depth, h.time, fr.fn, b.param, (fr.env.val ((ps.getD b.param (0, 0)).1)).word, b.size, b.cells⟩
    { h with depth, open_ := es ++ h.open_, entries := h.entries + es.length }

def Holding.leave (h : Holding) : Holding :=
  let depth := h.depth - 1
  { h with depth, open_ := h.open_.dropWhile fun e => decide (depth < e.depth) }

def Holding.next (F : Fixed) (M : Module) (h : Holding) (s : State) : Holding :=
  match s.frames with
  | [] => h
  | fr :: _ =>
    let h := { h with time := h.time + 1 }
    let h := match h.turn with
      | .stay => h
      | .ret => h.leave
      | .call => if fr.blk == 0 && fr.pos == 0 then h.enter fr M else h
    match M.block? fr.fn fr.blk with
    | none => h
    | some b => match b.insts[fr.pos]? with
      | none => { h with turn := match b.term with | .ret _ => .ret | _ => .stay }
      | some i => match i.op, i.args with
        | .load, a :: _ => match i.ty.map M.tab.types.key with
          | some (.int _ w) =>
            let p := (opnd F M.tab fr.env a).word
            let n := w.bits / 8
            Holding.read M { h with turn := .stay } fr p n (s.mem.cells p n)
          | _ => { h with turn := .stay }
        | .call _, _ | .callInd, _ | .cpuInit, _ | .callOnStack, _ => { h with turn := .call }
        | _, _ => { h with turn := .stay }

end Ir
