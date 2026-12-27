import A64Run

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Stave

open A64Run (Prog)

def full (w : A64.Width) : Nat := 2 ^ w.bits - 1

def capAt (w : A64.Width) (n : Nat) : Nat := if n ≤ full w then n else full w

def span (w : A64.Width) (B : List (Nat × Nat)) : A64Run.E → Nat × Nat
  | .lit n => (n % 2 ^ w.bits, n % 2 ^ w.bits)
  | .var k i => match B[i]? with
    | some (a, b) => if b ≤ full k && b ≤ full w then (a, b) else (0, min (full k) (full w))
    | none => (0, full w)
  | .bin .add a b =>
    let (a, b) := (span w B a, span w B b)
    if a.2 + b.2 ≤ full w then (a.1 + b.1, a.2 + b.2) else (0, full w)
  | .bin .and a b => (0, min (span w B a).2 (span w B b).2)
  | .bin .or a b => (max (span w B a).1 (span w B b).1, 2 ^ ((max (span w B a).2 (span w B b).2).log2 + 1) - 1)
  | .bin .mul a b => (0, capAt w ((span w B a).2 * (span w B b).2))
  | .bin .udiv a _ => (0, (span w B a).2)
  | .shi .lsl a k =>
    let a := span w B a
    if a.2 * 2 ^ k ≤ full w then (a.1 * 2 ^ k, a.2 * 2 ^ k) else (0, full w)
  | .shi .lsr a k => ((span w B a).1 / 2 ^ k, (span w B a).2 / 2 ^ k)
  | .low a => span .w B a
  | _ => (0, full w)

def indexed : Prog → Bool
  | .bind _ _ k => indexed k
  | .ite _ a b => indexed a || indexed b
  | .callT _ _ _ k => indexed k
  | .callP _ _ _ k => indexed k
  | .load _ (.lit _) k => indexed k
  | .store _ _ (.lit _) _ k => indexed k
  | .load _ _ _ => true
  | .store _ _ _ _ _ => true
  | _ => false

structure Loose where
  all : Nat := 0
  out : Nat := 0
  raw : Nat := 0

def Loose.add (a b : Loose) : Loose := ⟨a.all + b.all, a.out + b.out, a.raw + b.raw⟩

def cover (size : Nat) (B : List (Nat × Nat)) (Z : List Nat) (w : A64.Width) (o : A64Run.E) : List Nat :=
  let (a, b) := span .x B o
  let n := w.bits / 8
  if a == b && b + n ≤ size then ((List.range n).map (a + ·)).filter (fun j => !Z.contains j) ++ Z else Z

def loose (size : Nat) (B : List (Nat × Nat)) (Z : List Nat) : Prog → Loose
  | .bind w r k =>
    let s := match r with
      | .val e => span w B e
      | .sel _ a b => (min (span w B a).1 (span w B b).1, max (span w B a).2 (span w B b).2)
    loose size (B ++ [s]) Z k
  | .callT w _ _ k => loose size (B ++ [(0, full w)]) Z k
  | .callP w _ _ k => loose size (B ++ [(0, full w)]) Z k
  | .ite _ a b => (loose size B Z a).add (loose size B Z b)
  | .load w o k =>
    let (a, b) := span .x B o
    let n := w.bits / 8
    let ok := b + n ≤ size && (List.range (b + n - a)).all fun j => Z.contains (a + j)
    Loose.add ⟨1, if b + n ≤ size then 0 else 1, if ok then 0 else 1⟩ (loose size (B ++ [(0, full w)]) Z k)
  | .store w _ o _ k =>
    let (a, b) := span .x B o
    let n := w.bits / 8
    Loose.add ⟨1, if b + n ≤ size then 0 else 1, 0⟩ (loose size B (cover size B Z w o) k)
  | _ => {}

def exits (size : Nat) (B : List (Nat × Nat)) (Z : List Nat) : Prog → List (Nat × List Nat)
  | .bind w r k =>
    let s := match r with
      | .val e => span w B e
      | .sel _ a b => (min (span w B a).1 (span w B b).1, max (span w B a).2 (span w B b).2)
    exits size (B ++ [s]) Z k
  | .callT w _ _ k => exits size (B ++ [(0, full w)]) Z k
  | .callP w _ _ k => exits size (B ++ [(0, full w)]) Z k
  | .ite _ a b => exits size B Z a ++ exits size B Z b
  | .load w _ k => exits size (B ++ [(0, full w)]) Z k
  | .store w _ o _ k => exits size B (cover size B Z w o) k
  | .jump h _ => [(h, Z)]
  | _ => []

def wrote (u : A64Run.Fn) (ps : List Prog) : List (List Nat) := Id.run do
  let hs := ps.zip (u.heads.map (·.params))
  let mut ins : Array (Option (List Nat)) := (ps.zipIdx.map fun (_, h) => if h == 0 then some [] else none).toArray
  let mut left := 4 * ps.length * (u.size + 1) + 4
  let mut again := true
  while again && left > 0 do
    left := left - 1
    again := false
    for ((p, ws), h) in hs.zipIdx do
      if let some Z := ins.getD h none then
        for (j, Y) in exits u.size (ws.map fun w => (0, full w)) Z p do
          let new := match ins.getD j none with
            | none => Y
            | some X => X.filter Y.contains
          if ((ins.getD j none).map (·.length)) != some new.length then
            ins := ins.setIfInBounds j (some new)
            again := true
  return if again then ps.map fun _ => [] else ins.toList.map (·.getD [])

def Loose.of (u : A64Run.Fn) (ps : List Prog) : Loose :=
  ((ps.zip (u.heads.map (·.params))).zip (wrote u ps)).foldl (fun l ((p, ws), Z) => l.add (loose u.size (ws.map fun w => (0, full w)) Z p)) {}

def Loose.text (l : Loose) : String := s!"accesses {l.all} not shown inside {l.out} reads not shown written {l.raw}"

end A64Stave
