import A64Safe.HeapFind

set_option autoImplicit false
set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false

namespace A64Safe.HeapRow

open A64 A64Run A64Run.Plan A64Run.OutPlan A64Run.Emit A64Safe.Heap
open A64Safe.OutRow (R rnd below pick Mach writeAt anyVal natOf valOf widOf wise)

def edge (lits : Array Nat) (bits : Nat) : R Nat := do
  match ← below 8 with
  | 0 => return 2 ^ bits - 1
  | 1 => return 2 ^ (bits - 1) - 1
  | 2 => return 2 ^ (bits - 1)
  | 3 => return 0
  | 4 => return 1
  | 5 | 6 => return (← wise lits) % 2 ^ bits
  | _ => anyVal bits

def edged (w : Want) (c : Cx1) (L : Nat) (evs : Array Evt) (q : Mach) : R Mach := do
  let mut q := q
  for e in evs do
    let held := c.fixed.any (fun (mw, a, _) => overlaps1 e.a e.len a mw.bytes) || c.objs.any fun o => o.rk < L && !(hitCells w.shapes o e.a e.len).isEmpty
    if !e.st && !e.sp && !held && (← below 2) == 0 then
      q := writeAt q e.mw e.a (BitVec.ofNat 64 (← edge w.lits (8 * e.mw.bytes)))
  return q

def meet (w : Want) (vals : Array Val) : R (Array Val) := do
  let ps := (w.args.zipIdx.filterMap fun ((_, k), i) => match k with | .buf .. => some i | _ => none).toArray
  if ps.size < 2 || !w.shapes.isEmpty || (← below 5) != 0 then return vals
  let i ← pick ps
  let j ← pick ps
  if i == j || natOf (vals.getD i default) == 0 || natOf (vals.getD j default) == 0 then return vals
  return vals.set! i (.x (BitVec.ofNat 64 (natOf (vals.getD j default) + 48 - (← below 96))))

def bend (w : Want) (vals : Array Val) : R (Array Val) := do
  let cs := w.counts.toArray
  let mut vals := vals
  if cs.size > 1 && (← below 4) == 0 then
    for i in cs do
      if let some (wd, .word) := w.args[i]? then vals := vals.set! i (valOf wd (← below 3))
  if !w.args.any (·.2.isPtr) && (← below 3) == 0 then
    for i in cs do
      if let some (wd, .word) := w.args[i]? then vals := vals.set! i (valOf wd (← wise w.lits))
  for ((wd, k), i) in w.args.zipIdx do
    if k == .word && !cs.contains i && (← below 4) != 0 then
      let n ← if cs.isEmpty then pick #[9, 40, 300, 1100, 70000] else (do let j ← pick cs; pure (natOf (vals.getD j default)))
      let v ← match ← below 10 with
        | 8 | 9 => wise w.lits
        | 0 | 1 => pure (n - 1)
        | 2 => pure n
        | 3 => pure (n - 2)
        | 4 => pure (n + 1)
        | _ => below n
      vals := vals.set! i (valOf wd v)
  meet w vals

def lvls1 (w : Want) : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 16, 17, 20, 24, 31, 32, 33, 40, 63, 64, 65, 100, 129] ++
  if w.args.any (·.2.isPtr) then [1000, 20000] else [260, 300, 310, 350, 400, 500, 700, 1000, 2 ^ 29 + 5, 2 ^ 31 - 1, 2 ^ 32 - 1]

def fresh (w : Want) : R Samp := do
  let lvl ← pick (lvls1 w).toArray
  let c ← entry1 w lvl (if (← below 4) == 0 then pure else bend w)
  return ⟨c, c.as, c.top, c.top, c.blks⟩

end A64Safe.HeapRow
