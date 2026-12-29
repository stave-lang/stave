import IrArms
set_option autoImplicit false

namespace Ir.Loops

def alike (a b : Block) : Bool :=
  a.params.length == b.params.length && a.insts.size == b.insts.size && a.term.succs.length == b.term.succs.length &&
    (a.insts.toList.zip b.insts.toList).all fun p => decide (p.1.op = p.2.op)

def along (A B : Array Block) : Nat → List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | 0, _, seen => seen
  | _, [], seen => seen
  | n + 1, p :: l, seen =>
    if seen.contains p then along A B n l seen else
    match A[p.1]?, B[p.2]? with
    | some a, some b => if alike a b then along A B n (l ++ a.term.succs.zip b.term.succs) (p :: seen) else seen
    | _, _ => seen

structure Best where
  walk : List (Nat × Nat) := []
  near : Nat := 0

def Best.under (x y : Best) : Bool := x.walk.length < y.walk.length || (x.walk.length == y.walk.length && x.near < y.near)

def twins (A B : Array Block) (ja jb : Std.TreeMap Nat Unit) (low : Nat := A.size) : Std.TreeMap Nat Nat :=
  let D := Dom.find B
  jb.foldl (init := ∅) fun m b _ =>
    if b < low || m.contains b then m else
    let above := (List.range B.size).filter fun d => D.le d b
    let best := ja.foldl (init := ({} : Best)) fun p a _ =>
      let q : Best := ⟨along A B 48 [(a, b)] [], (above.filter (D.le · a)).length⟩
      if p.under q then q else p
    if best.walk.length < 2 then m else
      best.walk.foldl (init := m) fun m p => if p.2 < low || !jb.contains p.2 || !ja.contains p.1 then m else m.insertIfNew p.2 p.1

end Ir.Loops
