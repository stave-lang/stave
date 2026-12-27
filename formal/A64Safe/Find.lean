import A64Safe.Final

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

def flow (c : Cfg) (from_ : Nat) : Abs → Nat → Q → List Leap
  | _, _, .ret _ => []
  | A, n, .bind w r k => flow c from_ (A.bind c.M n w r) (n + 1) k
  | A, n, .ite g t f =>
    (match assume c.M A g true with | some A => flow c from_ A n t | none => []) ++
      (match assume c.M A g false with | some A => flow c from_ A n f | none => [])
  | A, _, .jump h as => [⟨from_, h, as, as.map (argOf c.M A), A⟩]
  | A, n, .callT w _ _ k => flow c from_ (A.push n w ⟨none, full w⟩) (n + 1) k
  | A, n, .callP _ w _ _ k => flow c from_ (A.push n w ⟨none, full w⟩) (n + 1) k
  | A, n, .load _ w _ _ k => flow c from_ (A.push n w ⟨none, full w⟩) (n + 1) k
  | A, n, .store _ w size o _ k =>
    flow c from_ (A.write c.M w size o) n k
  | A, n, .note _ _ k => flow c from_ A n k

def gaps (c : Cfg) : Abs → Nat → Q → List Nat
  | _, _, .ret _ => []
  | A, n, .bind w r k => gaps c (A.bind c.M n w r) (n + 1) k
  | A, n, .ite g t f =>
    (match assume c.M A g true with | some A => gaps c A n t | none => []) ++
      (match assume c.M A g false with | some A => gaps c A n f | none => [])
  | _, _, .jump _ _ => []
  | A, n, .callT w _ _ k => gaps c (A.push n w ⟨none, full w⟩) (n + 1) k
  | A, n, .callP pc w g as k =>
    (if c.cs[g]? = some (some (as.map Prod.fst, w)) then [] else [code .callee pc]) ++ gaps c (A.push n w ⟨none, full w⟩) (n + 1) k
  | A, n, .load pc w size o k =>
    let r := (ae c.M A o .x).r
    let n' := widthBytes w
    (if r.2 + n' ≤ size then [] else [code .wild pc]) ++
      (if size < r.1 + n' || (decide (size < 2 ^ 20) && filled c.M A (r.1, min r.2 (size - n')) n') then [] else [code .raw pc]) ++
      gaps c (A.push n w ⟨none, full w⟩) (n + 1) k
  | A, n, .store pc w size o _ k =>
    let r := (ae c.M A o .x).r
    (if r.2 + widthBytes w ≤ size then [] else [code .wild pc]) ++
      gaps c (A.write c.M w size o) n k
  | A, n, .note pc t k => (if noteOk c.M A t then [] else [code t.why pc]) ++ gaps c A n k

def litsE : E → List Nat
  | .lit n => [n]
  | .var _ _ => []
  | .bin _ a b => litsE a ++ litsE b
  | .shi _ a _ => litsE a
  | .not a => litsE a
  | .low a => litsE a
  | .sx a => litsE a
  | .mulh _ a b => litsE a ++ litsE b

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
  ix.flatMap fun (v, i) => ix.filterMap fun (w, j) => if v != w && i < j then some ⟨.w, ((Lin.atom j).sub (.atom i)).norm .w⟩ else none

def joinR (cs : List Nat) (wide : Bool) (w : Width) (a b : Rng) : Rng :=
  let lo := if b.1 < a.1 then (if wide then (if 1 ≤ b.1 then 1 else 0) else b.1) else a.1
  let hi := if a.2 < b.2 then (if wide then stepsUp cs w b.2 else b.2) else a.2
  (lo, hi)

def argR (M : List Nat) (A : Abs) (a : Arg) : Rng := match a.e.l with
  | some L => meet a.e.r (bnd M A a.w L)
  | none => a.e.r

def arrive (c : Cfg) (cs : List Nat) (wide : Bool) (ts : List Track) (os : List Lin) (old : Option Head) (j : Leap) : Head :=
  let val (t : Track) : Rng := match t.l.sub? t.w j.av with
    | some L => bnd c.M j.A t.w L
    | none => full t.w
  match old with
  | none => ⟨j.av.map (argR c.M j.A), ts.map fun t => (t, val t), j.A.sure c.M, os.filterMap fun o => (o.sub? .x j.av).bind fun L =>
      let r := bnd c.M j.A .x L
      let p := (r.1, ((o.sub (.num r.1)).norm .x))
      if r.1 < 2 ^ 20 && upOk c.M j.A j.av p then some p else none⟩
  | some h => ⟨List.zipWith (fun b a => joinR cs wide a.w b (argR c.M j.A a)) h.bs j.av,
      h.ts.filterMap fun (t, r) => let r' := joinR cs wide t.w r (val t); if r' == full t.w then none else some (t, r'), h.z &&& j.A.sure c.M, h.up.filter (upOk c.M j.A j.av)⟩

def offs (M : List Nat) (n0 : Nat) : Abs → Nat → Q → List Lin
  | _, _, .ret _ => []
  | A, n, .bind w r k => offs M n0 (A.bind M n w r) (n + 1) k
  | A, n, .ite _ t f => offs M n0 A n t ++ offs M n0 A n f
  | _, _, .jump _ _ => []
  | A, n, .callT w _ _ k => offs M n0 (A.push n w ⟨none, full w⟩) (n + 1) k
  | A, n, .callP _ w _ _ k => offs M n0 (A.push n w ⟨none, full w⟩) (n + 1) k
  | A, n, .load _ w _ o k => pickO A n o ++ offs M n0 (A.push n w ⟨none, full w⟩) (n + 1) k
  | A, n, .store _ _ _ o _ k => pickO A n o ++ offs M n0 A n k
  | A, n, .note _ _ k => offs M n0 A n k
where
  pickO (A : Abs) (_ : Nat) (o : E) : List Lin := match (ae M A o .x).l with
    | some L => if !L.l.isEmpty && L.l.all (·.1 < n0) then [L.norm .x] else []
    | none => []

def cfgOf (M : List Nat) (cs : List (Option (List Width × Width))) (ps : List (List Width)) (hs : List (Option Head)) : Cfg :=
  ⟨M, [], false, ps, hs.map fun h => (h.getD default).inv, cs⟩

def leapsOf (c : Cfg) (qs : List Q) (hs : List (Option Head)) : List Leap :=
  (hs.zipIdx).flatMap fun (h, i) => match h with
    | none => []
    | some h => let ws := c.ps.getD i []; flow c i (open_ ws h.inv) ws.length (body qs i)

def settle (os : List (List Lin)) (M : List Nat) (cs : List (Option (List Width × Width))) (ps : List (List Width)) (qs : List Q) (ks : List Nat) :
    Nat → Nat → List (Option Head) → List (Option Head)
  | 0, _, hs => hs
  | f + 1, n, hs =>
    let c := cfgOf M cs ps hs
    let ls := leapsOf c qs hs
    let new := hs.zipIdx.map fun (h, i) =>
      if i == 0 then h
      else (ls.filter (·.to == i)).foldl (fun h j => some (arrive c (if n < 30 then ks else []) (decide (3 ≤ n)) (tracks (ps.getD i []) ++ thin (ps.getD i [])) (os.getD i []) h j)) h
    if new == hs then hs else settle os M cs ps qs ks f (n + 1) new

abbrev Form := Width × Lin

def flat0 (n : Nat) : Form := (.x, .num n)

def reaches (es : List (Nat × Nat)) (n : Nat) (a : Nat) : List Nat :=
  let rec run : Nat → List Nat → List Nat
    | 0, l => l
    | f + 1, l =>
      let l' := es.foldl (fun l e => if l.contains e.1 && !l.contains e.2 then e.2 :: l else l) l
      if l'.length == l.length then l else run f l'
  run (n + 1) (es.filterMap fun e => if e.1 == a then some e.2 else none).eraseDups

def inverse (w : Width) (a : Nat) : Nat :=
  (List.range 7).foldl (fun x _ => x * (2 ^ 64 + 2 - a * x % 2 ^ 64) % 2 ^ 64) 1 % 2 ^ w.bits

def forms (ws : List Width) (units : List Nat) : List Form :=
  let one := ws.zipIdx.flatMap fun (w, i) => [(w, Lin.atom i), (w, ((Lin.num (top w)).sub (.atom i)).norm w), (w, ((Lin.num 0).sub (.atom i)).norm w)]
  let two := (tracks ws ++ thin ws).map fun t => (t.w, t.l)
  let more := units.flatMap fun u => two.map fun (w, l) => (w, (l.scale (inverse w u)).norm w)
  let less := two.map fun (w, l) => (w, (l.add (.num (top w))).norm w)
  one ++ two ++ less ++ more

def edge (M : List Nat) (j : Leap) (s d : Form) : Option Bool :=
  if s.1 = d.1 then match d.2.sub? s.1 j.av with
    | none => none
    | some D => rel M j.A s.1 (s.2.norm s.1) D
  else none

def pick (M : List Nat) (ls : List Leap) (cand : List (Nat × List Form)) : List (Nat × Form) → Option (List (Nat × Form))
  | done => match cand with
    | [] => if ls.any (fun j => match done.lookup j.src, done.lookup j.to with
        | some s, some d => edge M j s d == some true
        | _, _ => false) then some done else none
    | (h, fs) :: rest => fs.findSome? fun f =>
      let done := (h, f) :: done
      let ok := ls.all fun j => match done.lookup j.src, done.lookup j.to with
        | some s, some d => if j.src == h || j.to == h then (edge M j s d).isSome else true
        | _, _ => true
      if ok then pick M ls rest done else none
termination_by cand.length

def rankOf (M : List Nat) (ps : List (List Width)) (units : List Nat) : Nat → List Nat → List Leap → Option (List (Nat × List Form))
  | 0, _, _ => none
  | f + 1, hs, ls =>
    let es := ls.map fun j => (j.src, j.to)
    let n := hs.length
    let rs := hs.map fun h => (h, reaches es n h)
    let get (h : Nat) := (rs.lookup h).getD []
    let level (h : Nat) := ((get h).filter fun k => !(get k).contains h).eraseDups.length
    let ring (h : Nat) := hs.filter fun k => (get h).contains k && (get k).contains h
    let rings := (hs.map ring).eraseDups.filter (!·.isEmpty)
    (rings.foldl (fun (acc : Option (List (Nat × List Form))) r => acc.bind fun acc =>
      let mine := ls.filter fun j => r.contains j.src && r.contains j.to
      (pick M mine (r.map fun h => (h, forms (ps.getD h []) units)) []).bind fun got =>
        let left := mine.filter fun j => match got.lookup j.src, got.lookup j.to with
          | some s, some d => edge M j s d != some true
          | _, _ => true
        (rankOf M ps units f r left).map fun sub => got.map (fun (h, x) => (h, x :: ((sub.lookup h).getD []))) ++ acc) (some [])).map
      fun got => hs.map fun h => (h, flat0 (level h) :: ((got.lookup h).getD []))

def padTo (n : Nat) (l : Rank) : Rank := l ++ List.replicate (n - l.length) (flat0 0)

structure Found where
  cfg : Cfg
  left : List Nat
  deriving Repr

def strides (ls : List Nat) : List Nat := ((ls.filter fun n => n % 2 == 1 && 3 ≤ n && n < 65536)).eraseDups.take 6

def find (u : Fn) (ps : List Prog) (cs : List (Option (List Width × Width))) : Found :=
  let qs := quests u ps
  let ws := u.heads.map Head.params
  let ks := ((ps.flatMap lits).flatMap fun n => [n - 1, n, n + 1]).eraseDups ++ [2 ^ 31 - 1, 2 ^ 32 - 1, 2 ^ 63 - 1]
  let units := strides (ps.flatMap lits)
  let M := (2 ^ 64 - 1) :: (2 ^ 32 - 1) :: units
  let first : Head := ⟨((ws.headD []).map full), [], 0, []⟩
  let start := ws.zipIdx.map fun (_, i) => if i == 0 then some first else none
  let os := ws.zipIdx.map fun (ps, i) => (offs M ps.length (open_ ps ⟨ps.map full, [], 0, [], []⟩) ps.length (body qs i)).eraseDups.take 8
  let hs := settle os M cs ws qs ks 90 0 start
  let c := cfgOf M cs ws hs
  let ls := leapsOf c qs hs
  let sk := (hs.zipIdx.flatMap fun (h, i) => match h with
    | none => []
    | some h => gaps c (open_ (ws.getD i []) h.inv) (ws.getD i []).length (body qs i)).eraseDups
  let rank := rankOf M ws units 5 (List.range ws.length) ls
  let deep := ((rank.getD []).map fun p => p.2.length).foldl max 0
  let invs := c.invs.zipIdx.map fun (I, i) => { I with rank := match rank with
    | none => []
    | some r => padTo deep ((r.lookup i).getD []) }
  let dead := hs.zipIdx.filterMap fun (h, i) => if h.isNone then some i else none
  let invs := invs.zipIdx.map fun (I, i) => if dead.contains i then { I with fs := [absurd_], bs := (ws.getD i []).map full } else I
  ⟨{ c with sk := sk, term := rank.isSome, invs := invs }, sk⟩
where Head.params := A64Run.Head.params

end A64Safe.Find
