import A64Safe.Go

set_option autoImplicit false

namespace A64Safe.Ties

open A64 A64Run A64Safe

structure Arc where
  src : Nat
  to : Nat
  av : List Arg

def trips (arcs : List Arc) (h : Nat) : Nat → Nat → List Nat → List (List Arc)
  | 0, _, _ => []
  | f + 1, at_, seen => (arcs.filter (·.src == at_)).flatMap fun a =>
    if a.to == h then [[a]] else if seen.contains a.to then [] else (trips arcs h f a.to (a.to :: seen)).map (a :: ·)

def back (k : Width) (L : Lin) : List Arc → Option Lin
  | [] => some L
  | a :: t => (back k L t).bind fun L => L.sub? k a.av

def moved (k : Width) (i : Nat) (p : List Arc) : Option Nat := (back k (.atom i) p).bind fun L =>
  let d := (L.sub (.atom i)).norm k
  if d.l.isEmpty then some d.c else none

def signed (k : Width) (n : Nat) : Int := if n < 2 ^ (k.bits - 1) then n else (n : Int) - 2 ^ k.bits

def lift (k : Width) (z : Int) : Nat := (z % 2 ^ k.bits).toNat

def pair (k : Width) (i j u v : Nat) (di dj : List Int) : List (Width × Lin) :=
  match (di.zip dj).find? fun p => p.1 != 0 || p.2 != 0 with
  | none => []
  | some (x, y) =>
    let g := Int.gcd x y
    let a := y / g
    let b := -(x / g)
    if x == 0 || y == 0 || (u == v && a == 1 && b == -1) || (u == v && a == -1 && b == 1) || !(di.zip dj).all fun p => a * p.1 + b * p.2 == 0 then [] else
    let L (a b : Int) : Width × Lin := (k, (((Lin.atom i).scale (u * lift k a)).add ((Lin.atom j).scale (v * lift k b))).norm k)
    if (0 < a) == (0 < b) then [L a.natAbs b.natAbs] else [L a b, L (-a) (-b)]

def sinks (arcs : List Arc) (h i : Nat) : Bool :=
  ((trips arcs h 4 h []).take 12).any (fun p => match moved .x i p with
    | some d => 2 ^ 63 ≤ d
    | none => false) ||
  arcs.any fun a => a.to == h && a.src != h && match a.av[i]? with
    | some ⟨_, ⟨some ⟨c, []⟩, _⟩, _⟩ => 2 ^ 63 ≤ c % 2 ^ 64
    | _ => false

def held (arcs : List Arc) (h : Nat) (os : List (Width × Lin)) : List (Width × Lin) :=
  if h == 0 then [] else
  (os.filterMap fun o => match o.2.l with
    | [(i, _)] => if o.1 == .x && o.2.c != 0 && sinks arcs h i then some o else none
    | _ => none).eraseDups.take 6

def at_ (ws : List Width) (arcs : List Arc) (h : Nat) (os : List Lin) : List (Width × Lin) :=
  let ps := (trips arcs h 4 h []).take 12
  if ps.isEmpty then [] else
  let ds (k : Width) : List (Nat × Nat × List Int) := (List.range ws.length).flatMap fun i => match ps.mapM (moved k i) with
    | none => []
    | some l =>
      let at_ (u : Nat) := (i, u, l.map fun n => signed k (u * n % 2 ^ k.bits))
      let small (t : Nat × Nat × List Int) := t.2.2.all fun z => z.natAbs < 2 ^ 31
      let one := at_ 1
      if one.2.2.all (· == 0) then [] else
      if small one then [one] else
        ((os.flatMap fun o => o.l.filterMap fun p => if p.1 == i && 1 < p.2 && p.2 < 2 ^ 20 then some p.2 else none).eraseDups.map at_).filter small
  let go (k : Width) (l : List (Nat × Nat × List Int)) (ok : Width → Width → Bool) : List (Width × Lin) :=
    l.flatMap fun (i, u, di) => l.flatMap fun (j, v, dj) =>
      if i < j && ok (ws.getD i .x) (ws.getD j .x) then pair k i j u v di dj else []
  let far (n : Nat) : Nat := if n < 2 ^ 31 then n else n + 2 ^ 64 - 2 ^ 32
  let dw := ds .w
  let mix : List (Width × Lin) := (go .w dw (fun a b => a != b)).map fun (t : Width × Lin) =>
    (Width.x, (⟨0, t.2.l.map fun (p : Nat × Nat) => (p.1, far p.2)⟩ : Lin))
  (go .x (ds .x) (fun a b => a == Width.x || b == Width.x) ++ go .w dw (fun a b => a == Width.w || b == Width.w) ++ mix).eraseDups.take 12

def all (ws : List (List Width)) (arcs : List Arc) (os : List (List Lin)) : List (List (Width × Lin)) :=
  ws.zipIdx.map fun (w, h) => if h == 0 then [] else at_ w arcs h (os.getD h [])

def through (F : List (Option Lin)) (L : Lin) : Option Lin :=
  L.l.foldlM (fun (t : Lin) (p : Nat × Nat) => ((F[p.1]?).join).map fun l => t.add (l.scale p.2)) (Lin.num L.c)

def forms (g : Nat) (ws : List (List Width)) (arcs : List Arc) : List (List (Option Lin)) :=
  let start : List (List (Option Lin)) := ws.zipIdx.map fun (w, h) =>
    if h == 0 then (List.range w.length).map fun i => some (Lin.atom (if i < g then i else i - g)) else []
  (List.range ws.length).foldl (fun F _ => arcs.foldl (fun F a =>
    if a.to == 0 || !(F.getD a.to []).isEmpty || (F.getD a.src []).isEmpty then F else
    F.set a.to (a.av.map fun v => v.2.l.bind (through (F.getD a.src [])))) F) start

def origins (g : Nat) (ws : List (List Width)) (arcs : List Arc) (more : List (List (Width × Lin))) : List (List (Width × Lin)) :=
  let F := forms g ws arcs
  ws.zipIdx.map fun (w, h) => if h == 0 then [] else
    let f := F.getD h []
    let from_ (k : Width) (L : Lin) : List (Width × Lin) := match through f L with
      | none => []
      | some I =>
        let one := (L.sub I).norm k
        let two := (I.sub L).norm k
        if one.l.isEmpty then [] else [(k, one), (k, two)]
    let own := w.zipIdx.flatMap fun (k, i) => if i < g then [] else from_ k (.atom i) ++ if k == .w then from_ .x (.atom i) else []
    let left := (List.range (min g w.length)).filter fun j => w[j]? == some Width.w
    let rest := w.zipIdx.filterMap fun (k, i) => if g ≤ i && k == .w then some i else none
    let gaps := left.flatMap fun j => rest.map fun i => (Width.x, ((Lin.atom j).sub (.atom i)).norm .x)
    (own ++ gaps ++ (more.getD h []).flatMap fun p => from_ p.1 p.2).eraseDups.take 48

end A64Safe.Ties
