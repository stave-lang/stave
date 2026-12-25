import IrElide.Watch
set_option autoImplicit false

namespace Ir.Elide

inductive Turning.Came | no | turned deriving DecidableEq

structure Turning where
  shuts : Array (Option Bool)
  came : Turning.Came := .no
  turned : Nat := 0
  found : List String := []

def Turning.new (M : Module) : Turning := { shuts := Array.replicate M.fns.size none }

def Turning.enter (M : Module) (h : Turning) (q : FnId) : Turning :=
  let b := match h.shuts.getD q none with | some b => b | none => shut M q
  let path := ((M.head? q).map (·.path)).getD "?"
  { h with
    turned := h.turned + 1, shuts := h.shuts.setIfInBounds q (some b)
    found := if b && !h.found.contains path && h.found.length < 100 then h.found ++ [path] else h.found }

def Turning.next (M : Module) (h : Turning) (s : State) : Turning :=
  match s.frames with
  | [] => h
  | fr :: _ =>
    let h := if h.came == .turned && fr.blk == 0 && fr.pos == 0 then h.enter M fr.fn else h
    { h with came := match (M.block? fr.fn fr.blk).bind (·.insts[fr.pos]?) with
      | some i => match i.op with
        | .callInd | .callOnStack | .cpuInit => .turned
        | _ => .no
      | none => .no }

end Ir.Elide
