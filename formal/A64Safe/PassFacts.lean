import A64Safe.OutInv

set_option autoImplicit false

namespace A64Safe.OutRow

open A64 A64Run A64Run.Plan A64Run.OutPlan A64Run.Emit A64Run.Print

def guards (args : List Arg) (ss : Array (Cx × Array Val)) : List Fact := Id.run do
  if ss.size < 8 then return []
  let ns := (args.zipIdx.filter fun (a, _) => a.size == 0 && !a.fl).map (·.2)
  let cnts := (ends args).eraseDups
  let one (j : Nat) : List (Nat × Atom) := [(1, .arg j)]
  let col (j : Nat) : Array Int := ss.map fun (c, as) => ((Atom.arg j).val c as : Int)
  let low (x : Array Int) : Int := x.foldl min (x[0]!)
  let high (x : Array Int) : Int := x.foldl max (x[0]!)
  let mut out : List Fact := []
  for n in ns do
    let x := col n
    if !cnts.contains n then
      let tied := cnts.any fun m => low ((x.zip (col m)).map fun (a, b) => b - a) ≥ 0
      if high x ≤ 1024 && !tied then out := out ++ [.le ⟨one n, 0⟩ ⟨[], (high x).toNat⟩]
      if low x ≥ 1 && low x ≤ 64 then out := out ++ [.le ⟨[], (low x).toNat⟩ ⟨one n, 0⟩]
    for m in ns do
      if n != m && !(cnts.contains n && cnts.contains m) then
        let y := col m
        let d := low ((x.zip y).map fun (a, b) => b - a)
        if d ≥ 0 && d ≤ 64 && high x != low x then out := out ++ [.le ⟨one n, d.toNat⟩ ⟨one m, 0⟩]
  return out

def setArg (c : Cx) (n v : Nat) : Cx :=
  { c with as := c.as.zipIdx.map fun (x, i) => if i == n then (match x with | .w _ => .w (BitVec.ofNat 32 v) | .x _ => .x (BitVec.ofNat 64 v)) else x }

def reaches (l : OLifted) (h : Nat) (c : Cx) : R Bool := do
  let bs := l.blocks.toArray
  let mut q := startMach c (← rnd)
  let mut at_ := 0
  let mut as := c.as
  let mut ps := c.provs
  for _ in [0:12] do
    let (x, q') ← goBlk false l.o.u.sig.ret bs[at_]! as { q with tr := #[] } ps
    q := q'
    match x with
    | .jump h' as' ps' =>
      if h' == h then return true
      at_ := h'
      as := as'
      ps := ps'
    | _ => return false
  return false

def anyReach (l : OLifted) (h : Nat) (starts : Array (Cx × Array Val)) (f : Cx → Option Cx) (tries : Nat := 24) : R Bool := do
  for _ in [0:tries] do
    let (c, _) := starts[← below starts.size]!
    if let some c := f c then
      if ← reaches l h c then return true
  return false

def loosen (l : OLifted) (args : List Arg) (heads : Array (Array (Cx × Array Val))) (h : Nat) (f : Fact) : R (List Fact) := do
  let starts := heads[0]!
  if starts.isEmpty then return []
  let cnts := ends args
  let num (c : Cx) (j : Nat) : Nat := natOf (c.as[j]?.getD default)
  match f with
  | .le ⟨[(1, .arg n)], 0⟩ ⟨[], hi⟩ =>
    let mut top := hi
    for k in [1:41] do
      if hi + k ≤ top + 8 then
        if ← anyReach l h starts (fun c => some (setArg c n (hi + k))) 160 then top := hi + k
    if top ≥ hi + 33 then return [] else return [.le ⟨[(1, .arg n)], 0⟩ ⟨[], top⟩]
  | .le ⟨[], lo⟩ ⟨[(1, .arg n)], 0⟩ =>
    let mut low := lo
    for k in [0:lo] do
      if low == lo then
        if ← anyReach l h starts fun c => some (setArg c n k) then low := k
    if low == 0 then return [] else return [.le ⟨[], low⟩ ⟨[(1, .arg n)], 0⟩]
  | .le ⟨[(1, .arg n)], d⟩ ⟨[(1, .arg m)], 0⟩ =>
    for e in List.range (d + 1) do
      let put (k : Nat) (c : Cx) : Option Cx := if cnts.contains n then (if num c n + e ≥ k then some (setArg c m (num c n + e - k)) else none)
        else if num c m + k ≥ e then some (setArg c n (num c m + k - e)) else none
      let mut hit := false
      for k in [1, 2, 3, 5] do
        if !hit then
          if ← anyReach l h starts (put k) then hit := true
      if hit then
        if e == 0 then return []
        return [.le ⟨[(1, .arg n)], e - 1⟩ ⟨[(1, .arg m)], 0⟩]
    return [f]
  | _ => return []

def guardsOf (l : OLifted) (args : List Arg) (heads : Array (Array (Cx × Array Val))) (h : Nat) : R (List Fact) := do
  if h == 0 then return []
  let mut out : List Fact := []
  for f in guards args heads[h]! do out := out ++ (← loosen l args heads h f)
  return out

end A64Safe.OutRow
