import A64Safe.HeapFact

set_option autoImplicit false
set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false

namespace A64Safe.HeapRow

open A64 A64Run A64Run.Plan A64Run.OutPlan A64Run.Emit A64Safe.Heap
open A64Safe.OutRow (R rnd below pick)

def follows (fs : List Fact1) : Fact1 → Bool
  | .eq l r => fs.contains (.eq r l)
  | .mod l m c => fs.any fun g => match g with
    | .mod l' m' c' => l' == l && m' > m && m > 0 && m' % m == 0 && c' % m == c
    | _ => false
  | .le ⟨[(1, x)], c⟩ ⟨[(k, a)], d⟩ => k > 1 &&
    let low := fs.foldl (fun n g => match g with | .le ⟨[], m⟩ ⟨[(1, b)], 0⟩ => if b == a then max n m else n | _ => n) 0
    fs.any fun g => match g with
      | .le ⟨[(1, y)], c'⟩ ⟨[(1, b)], d'⟩ => y == x && b == a && d' + c ≤ c' + d + (k - 1) * low
      | _ => false
  | _ => false

def thinned (st : Study1) : Study1 :=
  { st with facts := st.facts.map fun fs => fs.eraseDups.foldl (fun out f => if follows out f then out.filter (· != f) else out) fs.eraseDups }

def unfit (w : Want) (s : Samp) (f : Fact1) : R (Option (Samp × Nat)) := do
  let all (l : Lin1) (left : Bool) := l.ts.filterMap fun (k, a) => a.idx.map fun i => (k, a, i, left)
  let by_ := 1 + (← below 6)
  let opts := match f with
    | .le l r | .eq l r => all l true ++ all r false
    | .mod l _ _ => all l true
    | _ => []
  if opts.isEmpty then return none
  let (k, a, i, left) ← pick (α := Nat × Atom1 × Nat × Bool) opts.toArray
  let cur := a.val w s
  let v : Nat := match f with
    | .le l r =>
      let gap := r.val w s - l.val w s
      if left then cur + gap / max k 1 + by_ else cur - (gap / max k 1 + by_)
    | _ => cur + by_
  return some (setAtom1 w s a v, i)

def breaks (st : Study1) (h : Nat) (fs : List Fact1) (f : Fact1) : R (Option Samp) := do
  for _ in [0:10] do
    if let some s ← gen1 st h fs then
      if !f.holds st.w s then return some s
      if let some (s, i) ← unfit st.w s f then
        let mut s := s
        for _ in [0:3] do
          for g in fs do
            if !g.holds st.w s then s ← solve1 st.w s g [i]
        if !f.holds st.w s && fs.all (·.holds st.w s) then return some s
  return none

def withDrops (st : Study1) (drops : List (Nat × Nat)) : R (List (Nat × Nat)) := do
  if drops.isEmpty then return []
  let hs := List.range st.facts.size
  let at_ (h k : Nat) : Option Fact1 := (st.facts[h]!)[k]?
  let known := drops.filterMap fun (h, k) => (at_ h k).filter known1
  let mut out := (drops ++ hs.flatMap fun h => (st.facts[h]!).zipIdx.filterMap fun (f, k) => if known.contains f then some (h, k) else none).eraseDups
  let mut todo := out
  for _ in [0:12] do
    if todo.isEmpty then break
    let now := out
    let facts := (Array.range st.facts.size).map fun h => (st.facts[h]!).zipIdx.filterMap fun (f, k) => if now.contains (h, k) then none else some f
    let mut new : List (Nat × Nat) := []
    for (h, k) in todo do
      let some f := at_ h k | continue
      for _ in [0:120] do
        if let some s ← breaks st h facts[h]! f then
          if let some t ← trial1 st facts h facts[h]! (some s) then
            for (h', g, _) in t.lost do
              if let some j := (st.facts[h']!).findIdx? (· == g) then
                if !out.contains (h', j) && !new.contains (h', j) then new := (h', j) :: new
    out := out ++ new
    todo := new
  return out

end A64Safe.HeapRow
