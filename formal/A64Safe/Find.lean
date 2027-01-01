import A64Safe.Final
import A64Safe.Hunt
import A64Safe.Ties

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Find

open A64 A64Run A64Safe

structure Leap where
  src : Nat
  to : Nat
  as : List (Width × E)
  av : List Arg
  A : Abs
  deriving Repr

structure Quick where
  M : List Nat
  at_ : Array Rng
  fw : List Fact
  fx : List Fact

def Quick.of (M : List Nat) (A : Abs) : Quick :=
  ⟨M, ((List.range (A.vs.foldl (fun n v => max n (v.1 + 1)) 0)).map (spanV M A)).toArray, A.fs.filter (·.w == .w), A.fs.filter (·.w == .x)⟩

def pow2 : Width → Nat
  | .w => 4294967296
  | .x => 18446744073709551616

def half2 : Width → Nat
  | .w => 2147483648
  | .x => 9223372036854775808

def mixed (h : Nat) : List (Nat × Nat) → List (Nat × Nat) → Bool
  | (i, k) :: s, (j, q) :: t => if i < j then mixed h s ((j, q) :: t) else if j < i then mixed h ((i, k) :: s) t else decide (k < h) != decide (q < h) || mixed h s t
  | _, _ => false
  termination_by a b => a.length + b.length

def Quick.parts (q : Quick) (w : Width) : List (Nat × Nat) → Rng × Rng
  | [] => ((0, 0), (0, 0))
  | (i, k) :: t =>
    let (p, n) := q.parts w t
    let r := q.at_.getD i (0, 2 ^ 64 - 1)
    if k < half2 w then ((p.1 + k * r.1, p.2 + k * r.2), n)
    else if k ≤ pow2 w then (p, (n.1 + (pow2 w - k) * r.1, n.2 + (pow2 w - k) * r.2))
    else ((p.1 + k * r.1, p.2 + k * r.2), n)

def Quick.wide0 (q : Quick) (w : Width) (L : Lin) : Rng :=
  let (P, N) := q.parts w L.l
  let c := L.c % pow2 w
  meet (flat w (P.1 + c, P.2 + c) N) (flat w P (N.1 + (pow2 w - c), N.2 + (pow2 w - c)))

def Quick.wide (q : Quick) (w : Width) (L : Lin) : Rng :=
  let fs := match w with | .w => q.fw | .x => q.fx
  let r := q.wide0 w ⟨L.c, L.l.filter fun p => !still w fs p⟩
  match L.l with
  | [_] => fs.foldl (fun r f => if twin L f then
      let k := q.wide0 w ((f.l.sub L).norm w)
      let r := if r.2 + k.2 < pow2 w then meet r (f.lo - k.2, f.hi - k.1) else r
      let k := q.wide0 w ((L.sub f.l).norm w)
      if k.2 + f.hi < pow2 w then meet r (k.1 + f.lo, k.2 + f.hi) else r
    else r) r
  | _ => r

def Quick.bnd0 (q : Quick) (w : Width) (L : Lin) : Rng :=
  let fs := match w with
    | .w => q.fw
    | .x => q.fx
  let times : Thunk (List (Nat × List (Nat × Nat))) := Thunk.mk fun _ => q.M.map fun v => (v, ((L.scale v).norm w).l)
  let use (r : Rng) (f : Fact) : Rng :=
    if f.l.l = L.l then
      let d := (L.c + (pow2 w - f.l.c % pow2 w)) % pow2 w
      let r := meet r (slide w (f.lo, f.hi) d)
      if 1 ≤ f.lo ∧ r.1 = d then (d + 1, r.2) else r
    else if 1 ≤ f.lo ∨ f.hi = 0 then match times.get.find? fun p => p.2 == f.l.l with
      | some (v, _) => if 1 ≤ f.lo then edge w v (shift0 w v L f) r else grid w v (shift0 w v L f) r
      | none => r
    else r
  let near (r : Rng) (f : Fact) : Rng :=
    if r.2 + f.hi < pow2 w && mixed (half2 w) f.l.l L.l then
      let k := q.wide w ((f.l.add L).norm w)
      meet r (k.1 - f.hi, k.2 - f.lo)
    else r
  let one (L : Lin) (f : Fact) (r : Rng) (c : Bool × Nat) : Rng :=
    if c.1 then
      if c.2 * f.hi < pow2 w then
        let z := q.wide w ((L.add (f.l.scale c.2)).norm w)
        if r.2 + c.2 * f.hi < pow2 w ∨ c.2 * f.hi ≤ z.1 then meet r (z.1 - c.2 * f.hi, z.2 - c.2 * f.lo) else r
      else r
    else if c.2 * f.hi < pow2 w then
      let z := q.wide w ((L.sub (f.l.scale c.2)).norm w)
      let r := if z.2 + c.2 * f.hi < pow2 w then meet r (z.1 + c.2 * f.lo, z.2 + c.2 * f.hi) else r
      let z := q.wide w (((f.l.scale c.2).sub L).norm w)
      if r.2 + z.2 < pow2 w ∨ z.2 ≤ c.2 * f.lo then meet r (c.2 * f.lo - z.2, c.2 * f.hi - z.1) else r
    else r
  let over (r : Rng) (f : Fact) : Rng :=
    (mults w f.l.l L.l).foldl (fun r c =>
      if c.1 = 1 then one L f r c.2
      else if 0 < c.1 ∧ c.1 * r.2 < pow2 w then
        let q := one (L.scale c.1) f (c.1 * r.1, c.1 * r.2) c.2
        meet r ((q.1 + (c.1 - 1)) / c.1, q.2 / c.1)
      else r) r
  fs.foldl (fun r f => over (near r f) f) (fs.foldl use (fs.foldl use (q.wide w L)))

def Quick.bnd (q : Quick) (w : Width) (L : Lin) : Rng :=
  let fs := match w with
    | .w => q.fw
    | .x => q.fx
  ((fs.flatMap (swapped w L)).eraseDups).foldl (fun r N => meet r (q.bnd0 w N)) (q.bnd0 w L)

def flow (c : Cfg) (from_ : Nat) : Abs → Nat → Q → List Leap
  | _, _, .ret _ => []
  | A, n, .bind w r k => flow c from_ (A.bind c.M n w r) (n + 1) k
  | A, n, .ite g t f =>
    (match twice c.M A g true with | some A => flow c from_ A n t | none => []) ++
      (match twice c.M A g false with | some A => flow c from_ A n f | none => [])
  | A, _, .jump h as => [⟨from_, h, as, as.map (argOf c.M A), A⟩]
  | A, n, .callT w g as k => flow c from_ (A.push n w (callE c.M A w g as)) (n + 1) k
  | A, n, .callP _ w _ _ k => flow c from_ (A.push n w ⟨none, full w⟩) (n + 1) k
  | A, n, .load _ w _ _ k => flow c from_ (A.push n w ⟨none, full w⟩) (n + 1) k
  | A, n, .store _ w size o _ k =>
    flow c from_ (A.write c.M w size o) n k
  | A, n, .loadN _ h _ _ k => flow c from_ (A.push n .w (smallE h)) (n + 1) k
  | A, n, .storeN _ h size o _ k => flow c from_ (A.writeB c.M (nBytes h) size o) n k
  | A, n, .note _ _ k => flow c from_ A n k

def gaps (c : Cfg) : Abs → Nat → Q → List Nat
  | _, _, .ret _ => []
  | A, n, .bind w r k => gaps c (A.bind c.M n w r) (n + 1) k
  | A, n, .ite g t f =>
    (match grasp c.M A g true with | some A => gaps c A n t | none => []) ++
      (match grasp c.M A g false with | some A => gaps c A n f | none => [])
  | _, _, .jump _ _ => []
  | A, n, .callT w g as k => gaps c (A.push n w (callE c.M A w g as)) (n + 1) k
  | A, n, .callP pc w g as k =>
    (if c.cs[g]? = some (some (as.map Prod.fst, w)) then [] else [code .callee pc]) ++ gaps c (A.push n w ⟨none, full w⟩) (n + 1) k
  | A, n, .load pc w size o k =>
    let r := landing c.M A o w size
    let n' := widthBytes w
    (if r.2 + n' ≤ size then [] else [code .wild pc]) ++
      (if size < r.1 + n' || (decide (size < 2 ^ 20) && filled c.M A (r.1, min r.2 (size - n')) n') || reach c.M A o r n' then [] else [code .raw pc]) ++
      gaps c (A.push n w ⟨none, full w⟩) (n + 1) k
  | A, n, .store pc w size o _ k =>
    let r := landing c.M A o w size
    (if r.2 + widthBytes w ≤ size then [] else [code .wild pc]) ++
      gaps c (A.write c.M w size o) n k
  | A, n, .loadN pc h size o k =>
    let r := landingN c.M A o h size
    let n' := nBytes h
    (if r.2 + n' ≤ size then [] else [code .wild pc]) ++
      (if size < r.1 + n' || (decide (size < 2 ^ 20) && filled c.M A (r.1, min r.2 (size - n')) n') || reach c.M A o r n' then [] else [code .raw pc]) ++
      gaps c (A.push n .w (smallE h)) (n + 1) k
  | A, n, .storeN pc h size o _ k =>
    let r := landingN c.M A o h size
    (if r.2 + nBytes h ≤ size then [] else [code .wild pc]) ++
      gaps c (A.writeB c.M (nBytes h) size o) n k
  | A, n, .note pc t k => (if noteOk c.M A t then [] else [code t.why pc]) ++ gaps c A n k

def grainOf (p : Nat × Nat) (w : Width) : Nat :=
  if p.2 == 0 then 0 else if p.2 % 2 == 1 then 0 else min (w.bits - 1) (Nat.log2 (p.2 ^^^ (p.2 - 1)))

def sent (c : Cfg) (far : List Nat) : Abs → Nat → Q → List (Nat × List (Rng × Width × Nat))
  | _, _, .ret _ => []
  | A, n, .bind w r k => sent c far (A.bind c.M n w r) (n + 1) k
  | A, n, .ite g t f =>
    (match twice c.M A g true with | some A => sent c far A n t | none => []) ++
      (match twice c.M A g false with | some A => sent c far A n f | none => [])
  | _, _, .jump _ _ => []
  | A, n, .callT w g as k =>
    (if far.contains g then [(g, as.map fun p => (rangeOf c.M A (argOf c.M A p), p.1, grainOf (kb A 5 p.2 p.1) p.1))] else []) ++ sent c far (A.push n w (callE c.M A w g as)) (n + 1) k
  | A, n, .callP _ w g as k =>
    (if far.contains g then [(g, as.map fun p => (rangeOf c.M A (argOf c.M A p), p.1, grainOf (kb A 5 p.2 p.1) p.1))] else []) ++ sent c far (A.push n w ⟨none, full w⟩) (n + 1) k
  | A, n, .load _ w _ _ k => sent c far (A.push n w ⟨none, full w⟩) (n + 1) k
  | A, n, .store _ w size o _ k => sent c far (A.write c.M w size o) n k
  | A, n, .loadN _ h _ _ k => sent c far (A.push n .w (smallE h)) (n + 1) k
  | A, n, .storeN _ h size o _ k => sent c far (A.writeB c.M (nBytes h) size o) n k
  | A, n, .note _ _ k => sent c far A n k
where
  rangeOf (M : List Nat) (A : Abs) (a : Arg) : Rng := match a.e.l with
    | some L => meet a.e.r (bnd M A a.w L)
    | none => a.e.r

def litsE : E → List Nat
  | .lit n => [n]
  | .var _ _ => []
  | .bin _ a b => litsE a ++ litsE b
  | .shi _ a _ => litsE a
  | .not a => litsE a
  | .low a => litsE a
  | .sx a => litsE a
  | .mulh _ a b => litsE a ++ litsE b
  | .bit _ a => litsE a

def litsC : Cnd → List Nat
  | .cmp _ _ a b => litsE a ++ litsE b
  | .bit _ a _ => litsE a
  | .carry _ a b => litsE a ++ litsE b
  | .addOv _ a b => litsE a ++ litsE b
  | .subOv _ a b => litsE a ++ litsE b
  | .not c => litsC c
  | .and a b => litsC a ++ litsC b
  | .or a b => litsC a ++ litsC b
  | _ => []

def lits : Prog → List Nat
  | .ret e => litsE e
  | .bind _ (.val e) k => litsE e ++ lits k
  | .bind _ (.sel c a b) k => litsC c ++ litsE a ++ litsE b ++ lits k
  | .ite c t f => litsC c ++ lits t ++ lits f
  | .jump _ as => as.flatMap fun p => litsE p.2
  | .callT _ _ as k => as.flatMap (fun p => litsE p.2) ++ lits k
  | .callP _ _ as k => as.flatMap (fun p => litsE p.2) ++ lits k
  | .load _ o k => litsE o ++ lits k
  | .store _ _ o v k => litsE o ++ litsE v ++ lits k
  | .loadN _ o k => litsE o ++ lits k
  | .storeN _ _ o v k => litsE o ++ litsE v ++ lits k

def tests : Prog → List Nat
  | .ret _ | .jump _ _ => []
  | .bind _ (.sel c _ _) k => litsC c ++ tests k
  | .bind _ _ k | .callT _ _ _ k | .callP _ _ _ k | .load _ _ k | .store _ _ _ _ k | .loadN _ _ k | .storeN _ _ _ _ k => tests k
  | .ite c t f => litsC c ++ tests t ++ tests f

def top (w : Width) : Nat := 2 ^ w.bits - 1

def stepsUp (cs : List Nat) (w : Width) (n : Nat) : Nat :=
  (cs.filter fun c => n ≤ c && c ≤ top w).foldl min (top w)

structure Track where
  w : Width
  l : Lin
  deriving Repr, BEq

structure Head where
  bs : List Rng
  ts : List (Track × Rng)
  z : Nat
  up : List (Nat × Lin) := []
  deriving Repr, BEq, Inhabited

def Head.inv (h : Head) : Inv :=
  ⟨h.bs, h.ts.filterMap fun (t, r) => if r == full t.w then none else some ⟨t.w, t.l, r.1, r.2⟩, h.z, [], h.up⟩

def tracks (ws : List Width) : List Track :=
  let ix := ws.zipIdx
  ix.flatMap fun (v, i) => ix.filterMap fun (w, j) =>
    if i == j then none
    else
      let k := if v == .w || w == .w then (if v == w then Width.w else .x) else .x
      some ⟨k, ((Lin.atom j).sub (.atom i)).norm k⟩

def thin (ws : List Width) : List Track :=
  let ix := ws.zipIdx
  ix.flatMap fun (v, i) => ix.filterMap fun (w, j) => if v != w then some ⟨.w, ((Lin.atom j).sub (.atom i)).norm .w⟩ else none

def inverse (w : Width) (a : Nat) : Nat :=
  (List.range 7).foldl (fun x _ => x * (2 ^ 64 + 2 - a * x % 2 ^ 64) % 2 ^ 64) 1 % 2 ^ w.bits

def paces (M : List Nat) : List Nat := M.takeWhile (· != 2 ^ 64 - 1)

def sided (ws : List Width) (k : Nat) : List Track :=
  let ix := ws.zipIdx
  ix.flatMap fun (v, i) => ix.filterMap fun (w, j) => if i != j && v == .x && w == .x then some ⟨.x, ((Lin.atom j).sub ((Lin.atom i).scale k)).norm .x⟩ else none

def sidedW (ws : List Width) (k : Nat) : List Track :=
  let ix := ws.zipIdx
  ix.flatMap fun (v, i) => ix.flatMap fun (w, j) =>
    if v == .w && w == .x then [⟨.x, ((Lin.atom j).sub ((Lin.atom i).scale k)).norm .x⟩, ⟨.x, (((Lin.atom i).scale k).sub (.atom j)).norm .x⟩]
    else if v == .w && k == 1 && i != j then [⟨.x, ((Lin.atom j).sub (.atom i)).norm .x⟩] else []

def paced (us : List Nat) (ws : List Width) : List Track :=
  us.flatMap fun u =>
    if u == 2 ^ 66 then ws.zipIdx.map fun (w, i) => ⟨w, ⟨2 ^ (w.bits - 1), [(i, 1)]⟩⟩
    else if 2 ^ 65 ≤ u then sidedW ws (u - 2 ^ 65)
    else if 2 ^ 64 < u then sided ws (u - 2 ^ 64) ++ ws.zipIdx.filterMap fun (w, i) => if w == .x then some ⟨.x, ((Lin.atom i).scale (u - 2 ^ 64)).norm .x⟩ else none
    else if u % 2 == 1 then (tracks ws ++ thin ws).map fun t => ⟨t.w, (t.l.scale (inverse t.w u)).norm t.w⟩
    else ((ws.zipIdx.map fun (w, i) => (⟨w, Lin.atom i⟩ : Track)) ++ if 9 < ws.length && 2 ^ 32 ≤ u then [] else tracks ws ++ thin ws).filterMap fun (t : Track) =>
      if (t.w == Width.x) == decide (2 ^ 32 ≤ u) then some ⟨t.w, (t.l.scale u).norm t.w⟩ else none

def joinR (cs : List Nat) (wide : Bool) (w : Width) (a b : Rng) : Rng :=
  let lo := if b.1 < a.1 then (if wide then (if 1 ≤ b.1 then 1 else 0) else b.1) else a.1
  let hi := if a.2 < b.2 then (if wide then stepsUp cs w b.2 else b.2) else a.2
  (lo, hi)

def argR (q : Quick) (a : Arg) : Rng := match a.e.l with
  | some L => meet a.e.r (q.bnd a.w L)
  | none => a.e.r

def below (z : Nat) : Nat → Nat → Nat
  | 0, b => b
  | _, 0 => 0
  | f + 1, b + 1 => if z.testBit b then below z f b else b + 1

def arrive (c : Cfg) (cs : List Nat) (wide : Bool) (ts : List Track) (os : List Lin) (old : Option Head) (j : Leap) : Head :=
  let q := Quick.of c.M j.A
  let val (t : Track) : Rng := match t.l.sub? t.w j.av with
    | some L => q.bnd t.w L
    | none => full t.w
  match old with
  | none => ⟨j.av.map (argR q), (ts ++ paced (paces c.M) (j.av.map (·.w))).map fun t => (t, val t), j.A.sure c.M, (os.flatMap fun o => match o.sub? .x j.av with
      | none => []
      | some L =>
        let r := q.bnd .x L
        if 2 ^ 20 ≤ r.1 then [] else
        ([r.1, below j.A.z 256 r.1].eraseDups.map (fun b => (b, (o.sub (.num b)).norm .x)) ++
          [4, 8].map fun n => (2 ^ 64 + r.1 + n, (o.add (.num n)).norm .x)).filter (upOk c.M j.A j.av)).eraseDups⟩
  | some h => ⟨List.zipWith (fun b a => joinR cs wide a.w b (argR q a)) h.bs j.av,
      h.ts.filterMap fun (t, r) => let r' := joinR cs wide t.w r (val t); if r' == full t.w then none else some (t, r'), h.z &&& j.A.sure c.M, h.up.filter (upOk c.M j.A j.av)⟩

def offs (M : List Nat) (n0 : Nat) : Abs → Nat → Q → List Lin
  | _, _, .ret _ => []
  | A, n, .bind w r k => offs M n0 (A.bind M n w r) (n + 1) k
  | A, n, .ite _ t f => offs M n0 A n t ++ offs M n0 A n f
  | _, _, .jump _ _ => []
  | A, n, .callT w g as k => offs M n0 (A.push n w (callE M A w g as)) (n + 1) k
  | A, n, .callP _ w _ _ k => offs M n0 (A.push n w ⟨none, full w⟩) (n + 1) k
  | A, n, .load _ w _ o k => pickO A n o ++ offs M n0 (A.push n w ⟨none, full w⟩) (n + 1) k
  | A, n, .store _ _ _ o _ k => pickO A n o ++ offs M n0 A n k
  | A, n, .loadN _ h _ o k => pickO A n o ++ offs M n0 (A.push n .w (smallE h)) (n + 1) k
  | A, n, .storeN _ _ _ o _ k => pickO A n o ++ offs M n0 A n k
  | A, n, .note _ _ k => offs M n0 A n k
where
  pickO (A : Abs) (_ : Nat) (o : E) : List Lin := match (ae M A o .x).l with
    | some L => if !L.l.isEmpty && L.l.all (·.1 < n0) then [L.norm .x] else []
    | none => []

def ends (M : List Nat) (n0 : Nat) : Abs → Nat → Q → List (Width × Lin)
  | _, _, .ret _ | _, _, .jump _ _ => []
  | A, n, .bind w r k => ends M n0 (A.bind M n w r) (n + 1) k
  | A, n, .ite c t f => (match c with
      | .cmp _ w a b => match (ae M A a w).l, (ae M A b w).l with
        | some a, some b => let L := (a.sub b).norm w; if !L.l.isEmpty && L.l.all (·.1 < n0) then [(w, L)] else []
        | _, _ => []
      | _ => []) ++ ends M n0 A n t ++ ends M n0 A n f
  | A, n, .callT w g as k => ends M n0 (A.push n w (callE M A w g as)) (n + 1) k
  | A, n, .callP _ w _ _ k | A, n, .load _ w _ _ k => ends M n0 (A.push n w ⟨none, full w⟩) (n + 1) k
  | A, n, .loadN _ h _ _ k => ends M n0 (A.push n .w (smallE h)) (n + 1) k
  | A, n, .store _ _ _ _ _ k | A, n, .storeN _ _ _ _ _ k | A, n, .note _ _ k => ends M n0 A n k

def turn (t : Width × Lin) : List Nat := match t.2.l with
  | [(_, k)] =>
    let h := 2 ^ (t.1.bits - 1)
    let z := 2 ^ t.1.bits
    let c := t.2.c % z
    let (k, c) := if k < h then (k, (z - c) % z) else (z - k, c)
    if 0 < k && c % k == 0 && c / k < 2 ^ 31 then [c / k] else []
  | _ => []

def cfgOf (M : List Nat) (cs : List (Option (List Width × Width))) (ps : List (List Width)) (hs : List (Option Head)) : Cfg :=
  { M := M, sk := [], term := false, ps := ps, invs := hs.map fun h => (h.getD default).inv, cs := cs }

def leapsOf (c : Cfg) (qs : List Q) (hs : List (Option Head)) : List Leap :=
  (hs.zipIdx).flatMap fun (h, i) => match h with
    | none => []
    | some h => let ws := c.ps.getD i []; flow c i (open_ ws h.inv) ws.length (body qs i)

def settle (os : List (List Lin)) (M : List Nat) (cs : List (Option (List Width × Width))) (ps : List (List Width)) (qs : List Q) (ks : List Nat)
    (f n : Nat) (hs : List (Option Head)) (own : Bool := false) (more : List (List (Width × Lin)) := []) : List (Option Head) :=
  let run (f n : Nat) (hs : List (Option Head)) := go f n hs (hs.map fun _ => []) (hs.map fun _ => true) (hs.map fun _ => n)
  let hs := run f n hs
  run f 4 (again hs)
where
  again (hs : List (Option Head)) : List (Option Head) :=
    let c := cfgOf M cs ps hs
    let ls := leapsOf c qs hs
    hs.zipIdx.map fun (h, i) =>
      if i == 0 || h.isNone then h
      else match (ls.filter (·.to == i)).foldl (fun h j => some (arrive c [] false (tracks (ps.getD i []) ++ thin (ps.getD i []) ++ (more.getD i []).map fun t => ⟨t.1, t.2⟩) (os.getD i []) h j)) none with
        | none => h
        | h => h
  go : Nat → Nat → List (Option Head) → List (List Leap) → List Bool → List Nat → List (Option Head)
  | 0, _, hs, _, _, _ => hs
  | f + 1, n, hs, old, moved, turns =>
    let c := cfgOf M cs ps hs
    let ls := (hs.zip (old.zip moved)).zipIdx.map fun ((h, l, b), i) => if !b then l else match h with
      | none => []
      | some h => let ws := ps.getD i []; flow c i (open_ ws h.inv) ws.length (body qs i)
    let all := ls.flatten
    let at_ (i : Nat) := if own then turns.getD i 0 else n
    let new := hs.zipIdx.map fun (h, i) =>
      if i == 0 then h
      else
        let js := all.filter fun j => j.to == i && moved.getD j.src true
        if js.isEmpty then h
        else js.foldl (fun h j => some (arrive c (if at_ i < 30 then ks else []) (decide (3 ≤ at_ i)) (tracks (ps.getD i []) ++ thin (ps.getD i []) ++ (more.getD i []).map fun t => ⟨t.1, t.2⟩) (os.getD i []) h j)) h
    let moved := List.zipWith (fun a b => a != b) new hs
    if !moved.contains true then hs else go f (n + 1) new ls moved (List.zipWith (fun k b => if b then k + 1 else k) turns moved)

abbrev Form := Width × Lin

def flat0 (n : Nat) : Form := (.x, .num n)

def reaches (es : List (Nat × Nat)) (n : Nat) (a : Nat) : List Nat :=
  let rec run : Nat → List Nat → List Nat
    | 0, l => l
    | f + 1, l =>
      let l' := es.foldl (fun l e => if l.contains e.1 && !l.contains e.2 then e.2 :: l else l) l
      if l'.length == l.length then l else run f l'
  run (n + 1) (es.filterMap fun e => if e.1 == a then some e.2 else none).eraseDups

def forms (ws : List Width) (units : List Nat) : List Form :=
  let one := ws.zipIdx.flatMap fun (w, i) => (if w == .x then [(Width.w, Lin.atom i)] else []) ++ [(w, Lin.atom i), (w, ((Lin.num (top w)).sub (.atom i)).norm w), (w, ((Lin.num 0).sub (.atom i)).norm w)]
  let two := (tracks ws ++ thin ws).map fun t => (t.w, t.l)
  let far (k : Nat) (l : List Form) := l ++ l.map fun (w, l) => (w, (l.add (.num (2 ^ w.bits - k))).norm w)
  let less := two.map fun (w, l) => (w, (l.add (.num (top w))).norm w)
  let more := units.flatMap fun u =>
    if 2 ^ 64 < u then far (u - 2 ^ 64) ((sided ws (u - 2 ^ 64)).map fun t => (t.w, t.l))
    else if u % 2 == 1 then far 1 (two.map fun (w, l) => (w, (l.scale (inverse w u)).norm w))
    else two.filterMap fun (w, l) => if (w == .x) == decide (2 ^ 32 ≤ u) then some (w, (l.add (.num (2 ^ w.bits - 2 ^ w.bits / u))).norm w) else none
  one ++ two ++ less ++ more

structure Edge where
  src : Nat
  to : Nat
  lt : List (Width × Lin × Lin)
  s : Array (Width × Lin × Rng)
  d : Array (Option (Width × Lin × Lin × Rng))

def edgeOf (M : List Nat) (fs : Array (Array Form)) (j : Leap) : Edge :=
  let q := Quick.of M j.A
  ⟨j.src, j.to, j.A.lt, (fs.getD j.src #[]).map fun (w, l) => let s := l.norm w; (w, s, q.bnd w s),
    (fs.getD j.to #[]).map fun (w, l) => (l.sub? w j.av).map fun D => (w, D, D.norm w, q.bnd w D)⟩

def Edge.rel (e : Edge) (s d : Nat) : Option Bool := match e.s[s]?, e.d[d]? with
  | some (w, s, a), some (some (w', D, D', b)) =>
    if w = w' then
      let c := (s.c + (2 ^ w.bits - D.c % 2 ^ w.bits)) % 2 ^ w.bits
      if e.lt.any (fun p => p.1 == w && p.2.1 == D' && p.2.2 == s.norm w) then some (decide (1 ≤ a.1))
      else if 1 ≤ a.1 && e.lt.any (fun p => p.1 == w && p.2.2 == s.norm w && ((s.sub p.2.1).add (.num (2 ^ w.bits - 1))).norm w == D') then some true
      else if D.l = s.l ∧ c = 0 then some false
      else if D.l = s.l ∧ c ≤ a.1 then some true
      else if b.2 < a.1 then some true else if b.2 ≤ a.1 then some false else none
    else none
  | _, _ => none

abbrev Way := Nat × Nat × Thunk Edge

def pick (ls : List Way) (size : Nat → Nat) : List Nat → List (Nat × Nat) → Option (List (Nat × Nat))
  | [], done => if ls.any (fun (a, b, e) => match done.lookup a, done.lookup b with
      | some s, some d => e.get.rel s d == some true
      | _, _ => false) then some done else none
  | h :: rest, done =>
    let near := ls.filter fun (a, b, _) => (a == h || b == h) && (a == h || (done.lookup a).isSome) && (b == h || (done.lookup b).isSome)
    let ends := near.map fun (a, b, e) => (if a == h then none else done.lookup a, if b == h then none else done.lookup b, e.get)
    (List.range (size h)).findSome? fun f =>
      if ends.all fun (a, b, e) => (e.rel (a.getD f) (b.getD f)).isSome then pick ls size rest ((h, f) :: done) else none

def rankIn (fs : Array (Array Form)) : Nat → List Nat → List Way → Option (List (Nat × List Form))
  | 0, _, _ => none
  | f + 1, hs, ls =>
    let es := ls.map fun (a, b, _) => (a, b)
    let n := hs.length
    let rs := hs.map fun h => (h, reaches es n h)
    let get (h : Nat) := (rs.lookup h).getD []
    let level (h : Nat) := ((get h).filter fun k => !(get k).contains h).eraseDups.length
    let ring (h : Nat) := hs.filter fun k => (get h).contains k && (get k).contains h
    let rings := (hs.map ring).eraseDups.filter (!·.isEmpty)
    (rings.foldl (fun (acc : Option (List (Nat × List Form))) r => acc.bind fun acc =>
      let mine := ls.filter fun (a, b, _) => r.contains a && r.contains b
      (pick mine (fun h => (fs.getD h #[]).size) r []).bind fun got =>
        let left := mine.filter fun (a, b, e) => match got.lookup a, got.lookup b with
          | some s, some d => e.get.rel s d != some true
          | _, _ => true
        (rankIn fs f r left).map fun sub => got.map (fun (h, x) => (h, ((fs.getD h #[])[x]?).toList ++ ((sub.lookup h).getD []))) ++ acc) (some [])).map
      fun got => hs.map fun h => (h, flat0 (level h) :: ((got.lookup h).getD []))

def rankOf (M : List Nat) (ps : List (List Width)) (units : List Nat) (f : Nat) (hs : List Nat) (ls : List Leap) : Option (List (Nat × List Form)) :=
  let fs := (ps.map fun ws => (forms ws units).toArray).toArray
  rankIn fs f hs (ls.map fun j => (j.src, j.to, Thunk.mk fun _ => edgeOf M fs j))

def padTo (n : Nat) (l : Rank) : Rank := l ++ List.replicate (n - l.length) (flat0 0)

structure Found where
  cfg : Cfg
  left : List Nat
  asm : Asm := {}
  deriving Repr

def strides (ls : List Nat) : List Nat := ((ls.filter fun n => n % 2 == 1 && 3 ≤ n && n < 65536)).eraseDups.take 6

def shiftsC : Cnd → List Nat
  | .cmp _ .x a b => shiftsE a ++ shiftsE b
  | .not c => shiftsC c
  | .and a b | .or a b => shiftsC a ++ shiftsC b
  | _ => []
where shiftsE : E → List Nat
  | .shi .lsl (.var _ _) k => [k]
  | .bin _ a b => shiftsE a ++ shiftsE b
  | _ => []

def shifts : Prog → List Nat
  | .ret _ | .jump _ _ => []
  | .bind _ _ k | .callT _ _ _ k | .callP _ _ _ k | .load _ _ k | .store _ _ _ _ k | .loadN _ _ k | .storeN _ _ _ _ k => shifts k
  | .ite c t f => shiftsC c ++ shifts t ++ shifts f

def oddC : Cnd → Bool
  | .bit _ _ 0 => true
  | .not c => oddC c
  | .and a b | .or a b => oddC a || oddC b
  | _ => false

def odds : Prog → Bool
  | .ret _ | .jump _ _ => false
  | .bind _ _ k | .callT _ _ _ k | .callP _ _ _ k | .load _ _ k | .store _ _ _ _ k | .loadN _ _ k | .storeN _ _ _ _ k => odds k
  | .ite c t f => oddC c || odds t || odds f

def powers (w : Width) (k : Nat) : List Nat := if 1 ≤ k && k < 32 then [2 ^ (w.bits - k)] else []

def twos (n : Nat) : Nat := ((List.range 32).find? fun k => n / 2 ^ k % 2 == 1).getD 32

def stepsOf (ls : List Leap) : List Nat :=
  let all := ls.flatMap fun j => j.av.filterMap fun a => match a.e.l with
    | some ⟨c, [(_, 1)]⟩ => let c := min (c % 2 ^ a.w.bits) (2 ^ a.w.bits - c % 2 ^ a.w.bits); if c < 2 then none else some (a.w, c)
    | _ => none
  (all.eraseDups.flatMap fun (w, c) => if c % 2 == 1 then [c] else powers w (twos c)).eraseDups.take 4

def over {α : Type} (ws : List (List Width)) (hs : List (Option Head)) (qs : List Q) (g : Abs → Nat → Q → List α) : List α :=
  hs.zipIdx.flatMap fun (h, i) => match h with
    | none => []
    | some h => g (open_ (ws.getD i []) h.inv) (ws.getD i []).length (body qs i)

def sels : Q → Nat
  | .ret _ | .jump _ _ => 0
  | .bind _ (.sel _ _ _) k => sels k + 1
  | .bind _ _ k | .callT _ _ _ k | .callP _ _ _ _ k | .load _ _ _ _ k | .store _ _ _ _ _ k | .loadN _ _ _ _ k | .storeN _ _ _ _ _ k | .note _ _ k => sels k
  | .ite _ t f => max (sels t) (sels f)

def leaves : Q → Nat
  | .ret _ | .jump _ _ => 1
  | .bind _ _ k | .callT _ _ _ k | .callP _ _ _ _ k | .load _ _ _ _ k | .store _ _ _ _ _ k | .loadN _ _ _ _ k | .storeN _ _ _ _ _ k | .note _ _ k => leaves k
  | .ite _ t f => leaves t + leaves f

abbrev Cell := Nat × Width

structure Plan where
  cells : List (List Cell) := []
  room : List (Nat × Nat × Nat) := []
  deriving Repr, BEq

def noteVars : Note → List Nat
  | .div _ b | .shift _ b => Hunt.varsE b
  | .sdiv _ a b => Hunt.varsE a ++ Hunt.varsE b
  | .cross o _ _ | .near o _ _ => Hunt.varsE o
  | .wrap _ _ _ _ => []
  | .args as _ => as.flatMap fun a => Hunt.varsE a.2

def critical (need : Array (List Cell)) (vs : List (Nat × List Cell)) (st : List (Cell × List Cell)) : Nat → Q → List Cell
  | _, .ret _ => []
  | n, .bind _ r k => critical need ((n, of_ (Hunt.varsR r)) :: vs) st (n + 1) k
  | n, .ite c t f => of_ (Hunt.varsC c) ++ critical need vs st n t ++ critical need vs st n f
  | _, .jump h as => of_ (as.flatMap fun a => Hunt.varsE a.2) ++ (need.getD h []).flatMap fun x => (st.lookup x).getD [x]
  | n, .callT _ _ as k => critical need ((n, of_ (as.flatMap fun a => Hunt.varsE a.2)) :: vs) st (n + 1) k
  | n, .callP _ _ _ as k => of_ (as.flatMap fun a => Hunt.varsE a.2) ++ critical need ((n, []) :: vs) st (n + 1) k
  | n, .load _ w _ o k => match litOf o with
    | some x => critical need ((n, (st.lookup (x, w)).getD [(x, w)]) :: vs) st (n + 1) k
    | none => of_ (Hunt.varsE o) ++ critical need ((n, []) :: vs) st (n + 1) k
  | n, .store _ w _ o v k => match litOf o with
    | some x => critical need vs (((x, w), of_ (Hunt.varsE v)) :: st) n k
    | none => of_ (Hunt.varsE o) ++ critical need vs st n k
  | n, .loadN _ _ _ o k => of_ (Hunt.varsE o) ++ critical need ((n, []) :: vs) st (n + 1) k
  | n, .storeN _ _ _ o _ k => of_ (Hunt.varsE o) ++ critical need vs st n k
  | n, .note _ c k => of_ (noteVars c) ++ critical need vs st n k
where of_ (is : List Nat) : List Cell := (is.flatMap fun i => (vs.lookup i).getD []).eraseDups

def absent (cells : Array (List Cell)) (room : List (Nat × Nat × Nat)) : List Cell → Q → List (Nat × Cell)
  | _, .ret _ => []
  | l, .jump h _ => ((cells.getD h []).filter (!l.contains ·)).map (h, ·)
  | l, .ite _ t f => absent cells room l t ++ absent cells room l f
  | l, .bind _ _ k | l, .callT _ _ _ k | l, .callP _ _ _ _ k | l, .load _ _ _ _ k | l, .loadN _ _ _ _ k | l, .note _ _ k => absent cells room l k
  | l, .store pc w _ o _ k =>
    let but (lo hi : Nat) := l.filter fun x => aside lo hi (x.1, x.2, .lit 0)
    match litOf o with
    | some x => absent cells room ((x, w) :: but x (x + widthBytes w)) k
    | none => match room.lookup pc with
      | some r => absent cells room (but r.1 (r.2 + widthBytes w)) k
      | none => absent cells room [] k
  | l, .storeN pc h _ o _ k =>
    let but (lo hi : Nat) := l.filter fun x => aside lo hi (x.1, x.2, .lit 0)
    match litOf o with
    | some x => absent cells room (but x (x + nBytes h)) k
    | none => match room.lookup pc with
      | some r => absent cells room (but r.1 (r.2 + nBytes h)) k
      | none => absent cells room [] k

def loose : Q → List (Nat × Nat × Nat × Nat)
  | .ret _ | .jump _ _ => []
  | .bind _ _ k | .callT _ _ _ k | .callP _ _ _ _ k | .load _ _ _ _ k | .loadN _ _ _ _ k | .note _ _ k => loose k
  | .ite _ t f => loose t ++ loose f
  | .store pc w size o _ k => match o with
    | .lit _ => loose k
    | .bin .add (.lit b) _ | .bin .add _ (.lit b) => (pc, b, widthBytes w, size) :: loose k
    | _ => (pc, 0, widthBytes w, size) :: loose k
  | .storeN pc h size o _ k => match o with
    | .lit _ => loose k
    | .bin .add (.lit b) _ | .bin .add _ (.lit b) => (pc, b, nBytes h, size) :: loose k
    | _ => (pc, 0, nBytes h, size) :: loose k

def steady (qs : List Q) (ns : List Nat) : Nat → Array (List Cell) → Array (List Cell)
  | 0, need => need
  | f + 1, need =>
    let new := ((qs.zip ns).zipIdx.map fun ((q, n), i) => if i == 0 then [] else (need.getD i [] ++ critical need [] [] n q).eraseDups).toArray
    if new.map List.length == need.map List.length then need else steady qs ns f new

def present (qs : List Q) (room : List (Nat × Nat × Nat)) : Nat → Array (List Cell) → Array (List Cell)
  | 0, cells => cells.map fun _ => []
  | f + 1, cells =>
    let gone := (qs.zipIdx.flatMap fun (q, i) => absent cells room (cells.getD i []) q).eraseDups
    if gone.isEmpty then cells else present qs room f (cells.mapIdx fun i l => l.filter fun x => !gone.contains (i, x))

def planOf (qs : List Q) (ns : List Nat) (blind : List Nat) : Plan :=
  let need := (steady qs ns 40 (qs.map fun _ => []).toArray).map (·.take 12)
  let all := (need.toList.flatten).eraseDups
  let room := (qs.flatMap loose).eraseDups.filterMap fun (pc, b, n, size) => if blind.contains pc then none else
    let lo := (all.filter (·.1 ≤ b)).foldl (fun a x => max a (x.1 + widthBytes x.2)) 0
    let hi := (all.filter (b < ·.1)).foldl (fun a x => min a x.1) size
    if hi < lo + n then none else some (pc, lo, hi - n)
  ⟨(present qs room 200 need).toList, room⟩

def findAt (cut : Nat) (u : Fn) (ps : List Prog) (cs : List (Option (List Width × Width))) (pre : Ask) (far : List Nat) (plan : Plan := {}) : Found :=
  let lay : Cfg := { M := [], sk := [], term := false, ps := widths u { M := [], sk := [], term := false, ps := [], invs := [], cs := [], cells := plan.cells }, invs := [], cs := cs, cells := plan.cells, room := plan.room }
  let seen (a : Asm) := ((raised lay (quests u ps a)).getD []).map (fork cut)
  let qs := seen {}
  let ws := lay.ps
  let own := !plan.cells.isEmpty
  let ks := ((ps.flatMap (if own then tests else lits)).flatMap fun n => [n - 1, n, n + 1]).eraseDups ++ [2 ^ 31 - 1, 2 ^ 32 - 2, 2 ^ 32 - 1, 2 ^ 63 - 1, 2 ^ 64 - 2]
  let whole := ws.map fun w => some (⟨w.map full, [], 0, []⟩ : Head)
  let wide := (ps.flatMap shifts).eraseDups.filter fun k => 1 ≤ k && k ≤ 6
  let arcs := leapsOf (cfgOf [] cs ws whole) qs whole
  let arcs' := arcs.map fun j => (⟨j.src, j.to, j.av⟩ : Ties.Arc)
  let pace := stepsOf arcs ++ wide.flatMap (fun k => (2 ^ 64 + 2 ^ k) :: powers .x k) ++ (if ps.any odds then [2 ^ 31, 2 ^ 63] else [])
  let units := pace.eraseDups ++ strides (ps.flatMap lits)
  let M := pace.eraseDups ++ (2 ^ 64 - 1) :: (2 ^ 32 - 1) :: strides (ps.flatMap lits)
  let first : Head := ⟨(ws.headD []).zipIdx.map fun (w, i) => meet (full w) (pre.rs.getD i (full w)), pre.fs.map (fun f => (⟨f.w, f.l⟩, f.lo, f.hi)), 0, []⟩
  let start := ws.zipIdx.map fun (_, i) => if i == 0 then some first else none
  let os := ws.zipIdx.map fun (ps, i) =>
    let from_ (r : Width → Rng) := offs M ps.length (open_ ps ⟨ps.map r, [], 0, [], []⟩) ps.length (body qs i)
    (from_ full ++ from_ fun w => if w == .w then (2 ^ 20, 2 ^ 31) else full w).eraseDups.take 8
  let stops := ws.zipIdx.map fun (ps, i) => (ends M ps.length (open_ ps ⟨ps.map full, [], 0, [], []⟩) ps.length (body qs i)).eraseDups
  let more := (Ties.all ws arcs' os).zipIdx.map fun (t, i) => t ++ Ties.held arcs' i ((os.getD i []).map (Width.x, ·) ++ stops.getD i [])
  let ks := ks ++ ((stops.flatten.flatMap turn).eraseDups.take 12 |>.flatMap fun n => [n - 1, n, n + 1])
  let hs := settle os M cs ws qs ks (if own then 60 + 40 * ws.length else 90) 0 start own more
  let c := cfgOf M cs ws hs
  let ls := leapsOf c qs hs
  let left := (over ws hs qs (gaps c)).eraseDups
  let calls := if far.isEmpty then [] else over ws hs qs (sent c far)
  let needs := far.filterMap fun g => match (calls.filter (·.1 == g)).map (·.2) with
    | [] => some (g, ⟨[(1, 0)], []⟩)
    | r :: rs =>
      let all := rs.foldl (fun a b => List.zipWith (fun x y => ((min x.1.1 y.1.1, max x.1.2 y.1.2), x.2.1, min x.2.2 y.2.2)) a b) r
      let grains := all.zipIdx.filterMap fun ((_, w, k), i) => if k == 0 then none else some (⟨w, ⟨0, [(i, 2 ^ (w.bits - k))]⟩, 0, 0⟩ : Fact)
      let rs := all.map (·.1)
      if grains.isEmpty && rs.all fun x => x.1 == 0 && (x.2 == 2 ^ 32 - 1 || x.2 == 2 ^ 64 - 1) then none else some (g, ⟨rs, grains⟩)
  let asm : Asm := { needs := needs }
  let sk := if needs.isEmpty then left else (over ws hs (seen asm) (gaps c)).eraseDups
  let rank := rankOf M ws units 5 (List.range ws.length) ls
  let deep := ((rank.getD []).map fun p => p.2.length).foldl max 0
  let invs := c.invs.zipIdx.map fun (I, i) => { I with rank := match rank with
    | none => []
    | some r => padTo deep ((r.lookup i).getD []) }
  let dead := hs.zipIdx.filterMap fun (h, i) => if h.isNone then some i else none
  let invs := invs.zipIdx.map fun (I, i) => if dead.contains i then { I with fs := [absurd_], bs := (ws.getD i []).map full } else I
  ⟨{ c with sk := sk, term := rank.isSome, invs := invs, cut := cut, cells := plan.cells, room := plan.room }, sk, asm⟩

def whole (f : Found) : Bool := f.cfg.term && f.cfg.sk.isEmpty

def better (one two : Found) : Found :=
  if two.cfg.sk.all one.cfg.sk.contains && (two.cfg.term || !one.cfg.term) && (two.cfg.sk.length < one.cfg.sk.length || two.cfg.term != one.cfg.term) then two else one

def lifted (u : Fn) (ps : List Prog) (cs : List (Option (List Width × Width))) (pre : Ask) (far : List Nat) (qs : List Q) (ns : List Nat) : Nat → List Nat → Option Found
  | 0, _ => none
  | f + 1, blind =>
    let plan := planOf qs ns blind
    let got := findAt 0 u ps cs pre far plan
    let lost := plan.room.filterMap fun r => if got.cfg.sk.contains (code .args r.1) then some r.1 else none
    if lost.isEmpty then some got else lifted u ps cs pre far qs ns f (if f ≤ 1 then plan.room.map Prod.fst else lost ++ blind)

def fixedLoad : Q → Bool
  | .ret _ | .jump _ _ => false
  | .bind _ _ k | .callT _ _ _ k | .callP _ _ _ _ k | .store _ _ _ _ _ k | .loadN _ _ _ _ k | .storeN _ _ _ _ _ k | .note _ _ k => fixedLoad k
  | .ite _ t f => fixedLoad t || fixedLoad f
  | .load _ _ _ o k => (litOf o).isSome || fixedLoad k

def find (u : Fn) (ps : List Prog) (cs : List (Option (List Width × Width))) (pre : Ask := {}) (far : List Nat := []) : Found :=
  let one := findAt 0 u ps cs pre far
  let qs := quests u ps
  if whole one then one else
  let ns := u.heads.map fun h => h.params.length
  let one := if 1 < ns.length || qs.any fixedLoad then ((lifted u ps cs pre far qs ns 4 []).map (better one)).getD one else one
  let plan : Plan := ⟨one.cfg.cells, one.cfg.room⟩
  let n := min 5 ((qs.map sels).foldl max 0)
  if n == 0 || whole one then one else
  match (List.range (n + 1)).reverse.find? fun k => 1 ≤ k && qs.all fun q => leaves (fork k q) ≤ 64 with
  | none => one
  | some k =>
    better one (findAt k u ps cs pre far plan)

end A64Safe.Find
