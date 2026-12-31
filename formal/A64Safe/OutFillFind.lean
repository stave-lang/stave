import A64Safe.OutSure
import A64Safe.OutAllFind
import A64Safe.PassText
import A64Safe.Trim

set_option autoImplicit false

namespace A64Safe.Fill

open A64 A64Run A64Run.OutPlan A64Run.Emit A64Safe.OutRow

def grown (c : Cfg) (qs : List Q) : Cfg :=
  let first := c.invs.zipIdx.map fun (I, i) =>
    let ws := c.ps.getD i []
    if i == 0 then [] else (((Find.offs c.M ws.length (open_ ws I) ws.length (body qs i)).eraseDups.take 8).map fun o => (0, o.norm .x)).filter (!I.up.contains ·)
  let put (ups : List (List (Nat × Lin))) : Cfg := { c with invs := (c.invs.zip ups).map fun (I, u) => { I with up := u ++ I.up } }
  put (run put 12 first)
where
  run (put : List (List (Nat × Lin)) → Cfg) : Nat → List (List (Nat × Lin)) → List (List (Nat × Lin))
    | 0, ups => ups.map fun _ => []
    | f + 1, ups =>
      let d := put ups
      let js := d.invs.zipIdx.flatMap fun (I, i) => let ws := d.ps.getD i []; Find.flow d i (open_ ws I) ws.length (body qs i)
      let next := ups.zipIdx.map fun (u, i) => u.filter fun p => js.all fun j => j.to != i || upOk d.M j.A j.av p
      if next == ups then ups else run put f next

def fixed : Size → Bool
  | .lit _ => true
  | _ => false

def fixedE : E → Bool
  | .lit _ => true
  | _ => false

def linE (A : Abs) (w : Width) (L : Lin) : Option E :=
  let all := 2 ^ w.bits
  let big (k : Nat) : Bool := all / 2 ≤ k
  let c := L.c % all
  let part (neg : Bool) : Option (List E) := (L.l.filter fun p => big (p.2 % all) == neg).mapM fun p => (A.vs.lookup p.1).map fun v =>
    let k := if neg then all - p.2 % all else p.2 % all
    if k == 1 then E.var v.w p.1 else .bin .mul (.var v.w p.1) (.lit k)
  match part false, part true with
  | some (a :: t), some down =>
    let t := t ++ if 0 < c && !big c then [E.lit c] else []
    let down := down ++ if big c then [E.lit (all - c)] else []
    some (down.foldl (.bin .sub) (t.foldl (.bin .add) a))
  | _, _ => none

def leaps (c : Cfg) (from_ : Nat) : Abs → Nat → Q → List Find.Leap
  | _, _, .ret _ => []
  | A, n, .bind w r k => leaps c from_ (A.bind c.M n w r) (n + 1) k
  | A, n, .ite g t f =>
    (match grasp c.M A g true with | some A => leaps c from_ A n t | none => []) ++
      (match grasp c.M A g false with | some A => leaps c from_ A n f | none => [])
  | A, _, .jump h as => [⟨from_, h, as, as.map (argOf c.M A), A⟩]
  | A, n, .callT w g as k => leaps c from_ (A.push n w (callE c.M A w g as)) (n + 1) k
  | A, n, .callP _ w _ _ k | A, n, .load _ w _ _ k => leaps c from_ (A.push n w ⟨none, full w⟩) (n + 1) k
  | A, n, .loadN _ h _ _ k => leaps c from_ (A.push n .w (smallE h)) (n + 1) k
  | A, n, .store _ w z o _ k => leaps c from_ (A.write c.M w z o) n k
  | A, n, .storeN _ h z o _ k => leaps c from_ (A.writeB c.M (nBytes h) z o) n k
  | A, n, .note _ _ k => leaps c from_ A n k

def leapsAll (c : Cfg) (qs : List Q) : List Find.Leap :=
  c.invs.zipIdx.flatMap fun (I, i) => let ws := c.ps.getD i []; leaps c i (open_ ws I) ws.length (body qs i)

def bridges (c : Cfg) (qs : List Q) : List Aid :=
  let js := leapsAll c qs
  c.invs.zipIdx.map fun (_, i) =>
    { via := ((js.filter (·.src == i)).flatMap fun j => j.A.lt.filterMap fun (w, a, b) => if w == .w then (linE j.A w a).bind fun a => (linE j.A w b).map fun b => (a, b) else none).eraseDups.take 2 }

def wideL (L : Lin) : Lin :=
  let up (k : Nat) : Nat := let k := k % 2 ^ 32; if 2 ^ 31 ≤ k then 2 ^ 64 - 2 ^ 32 + k else k
  ({ c := up L.c, l := L.l.map fun q => (q.1, up q.2) } : Lin).norm .x

def ordered (c : Cfg) (qs : List Q) : Cfg :=
  let first := c.invs.zipIdx.map fun (I, i) => if i == 0 then [] else
    ((I.fs.filterMap fun f => if f.w == .w && f.l.l.length == 2 then
      (if 1 ≤ f.lo then some ({ w := .x, l := wideL f.l, lo := 1, hi := 2 ^ 32 - 1 } : Fact) else if f.hi == 0 then some ⟨.x, wideL f.l, 0, 0⟩ else none) else none).eraseDups.take 24).filter (!I.fs.contains ·)
  let put (fss : List (List Fact)) : Cfg := { c with invs := (c.invs.zip fss).map fun (I, l) => { I with fs := l ++ I.fs } }
  put (run put 12 first)
where
  run (put : List (List Fact) → Cfg) : Nat → List (List Fact) → List (List Fact)
    | 0, fss => fss.map fun _ => []
    | f + 1, fss =>
      let d := put fss
      let js := leapsAll d qs
      let next := fss.zipIdx.map fun (l, i) => l.filter fun p => js.all fun j => j.to != i || factOk d.M j.A j.av p
      if next == fss then fss else run put f next

def putsAt (p : Plan) (b : Blk) : List (Nat × E) := b.moves.filterMap fun m => match m with
  | .store pc _ a _ _ => if p.to.contains pc then some (pc, offQ p a) else none
  | _ => none

def aliases (p : Plan) (bs : List Blk) (c : Cfg) : List (Nat × E) :=
  let js := leapsAll c (quests p bs c)
  let g := p.ws.length
  (List.range bs.length).flatMap fun h =>
    let n := (c.ps.getD h []).length
    match js.find? (·.src == h) with
    | none => []
    | some j =>
      let used := (j.av.flatMap fun a => match a.z with | some L => (L.l.map Prod.fst).filter fun v => g ≤ v && v < n | none => []).eraseDups
      (putsAt p (blockAt bs h)).filterMap fun (pc, e) => (ae c.M j.A e .x).l.bind fun L =>
        let L := L.norm .x
        let swap (N : Lin) (q : Nat × Nat) : Lin :=
          if q.1 < g || used.contains q.1 then N.add ⟨0, [q]⟩ else
            match used.findSome? fun u => let r := bnd c.M j.A .x (((Lin.atom u).sub (.atom q.1)).norm .x); if r.1 == r.2 then some (u, r.1) else none with
            | some (u, d) => N.add (((Lin.atom u).sub (.num d)).scale q.2)
            | none => N.add ⟨0, [q]⟩
        let N := (L.l.foldl swap (.num L.c)).norm .x
        if N == L then none else (linE j.A .x N).map fun e' => (pc, e')

def slim (c : Cfg) : Cfg :=
  { c with invs := c.invs.map fun I => { I with fs := I.fs.eraseDups.foldl (fun l f => if f.lo == 0 && f.hi == 0 && l.any (fun g => g.w == f.w && g.lo == 0 && g.hi == 0 && g.l == ((Lin.num 0).sub f.l).norm f.w) then l else l ++ [f]) [] } }

def carried (c : Cfg) (g : Nat) (j : Find.Leap) : List (Nat × Lin) :=
  let spots (v : Nat) : List (Nat × Nat) := (j.av.zipIdx.filterMap fun (a, t) => if t < g then none else a.z.bind fun T =>
    let r := bnd c.M j.A .x ((T.sub ⟨0, [(v, 1)]⟩).norm .x)
    if r.1 == r.2 then some (t, r.1) else none).take 2
  (j.A.up.filter (·.1 == 0)).flatMap fun (_, L) =>
    let L := L.norm .x
    (((L.l.filter (·.1 ≥ g)).foldl (fun (acc : List Lin) (v, k) => acc.flatMap fun N => (spots v).map fun (t, d) =>
      N.add (((⟨0, [(t, 1)]⟩ : Lin).sub (.num d)).scale k)) [⟨L.c, L.l.filter (·.1 < g)⟩]).take 4).map fun N => (0, N.norm .x)

def risen (c : Cfg) (qs : List Q) (g : Nat) : Cfg :=
  let first := c.invs.zipIdx.map fun (I, i) =>
    let ws := c.ps.getD i []
    if i == 0 then [] else ((Find.offs c.M ws.length (open_ ws I) ws.length (body qs i)).eraseDups.take 8).map fun o => (0, o.norm .x)
  let put (ups : List (List (Nat × Lin))) : Cfg := { c with invs := (c.invs.zip ups).map fun (I, u) => { I with up := (u ++ I.up).eraseDups } }
  let more (ups : List (List (Nat × Lin))) : List (List (Nat × Lin)) :=
    let d := put ups
    let js := leapsAll d qs
    ups.zipIdx.map fun (u, i) => if i == 0 then u else ((u ++ (js.filter (·.to == i)).flatMap (carried d g)).eraseDups.take 12)
  put (run put 12 (more (more first)))
where
  run (put : List (List (Nat × Lin)) → Cfg) : Nat → List (List (Nat × Lin)) → List (List (Nat × Lin))
    | 0, ups => ups.map fun _ => []
    | f + 1, ups =>
      let d := put ups
      let js := leapsAll d qs
      let next := ups.zipIdx.map fun (u, i) => u.filter fun p => js.all fun j => j.to != i || upOk d.M j.A j.av p
      if next == ups then ups else run put f next

def searchP (p : Plan) (bs : List Blk) (ps : List (List Width)) (size : Size) : Cfg :=
  let lay : Cfg := { M := [], sk := [], term := false, ps := ps, invs := [], cs := [] }
  let qs := quests p bs lay
  let flat := qs.map All.flatQ
  let f := All.findIn 0 qs flat ps ((flat.flatMap Find.lits).filter (· < 2 ^ 32)).eraseDups (pairs p.ws (roomOf p.ws size)) {} false p.ws.length
  grown { f.cfg with cut := 0, term := false, cells := [], room := [] } qs

def search (ws : List Width) (bs : List Blk) (ps : List (List Width)) (at_ : Nat) (size : Size) (to : List Nat) : Option Cfg :=
  (lenE ws size).map fun len => searchP ⟨ws, at_, len, to, [], [], []⟩ bs ps size

def puts (bs : List Blk) : List Nat :=
  (bs.flatMap fun b => b.moves.filterMap fun m => match m with
    | .store pc _ _ _ _ => some pc
    | .deal pc _ D _ _ => if D.spans.any (·.wr) then some pc else none
    | _ => none).eraseDups

def lessTo (to : List Nat) (c : Cfg) : List Nat := to.filter fun pc => !(c.sk.contains (code .wild pc) || c.sk.contains (code .raw pc))

def atEnd (M : List Nat) (e : Nat → Q) : Abs → Nat → Q → List (Abs × Nat)
  | _, _, .ret _ | _, _, .jump _ _ => []
  | A, n, .bind w r k => atEnd M e (A.bind M n w r) (n + 1) k
  | A, n, .ite g t f =>
    (match grasp M A g true with | some A => atEnd M e A n t | none => []) ++
      (match grasp M A g false with | some A => atEnd M e A n f | none => [])
  | A, n, .callT w g as k => if Q.callT w g as k == e n then [(A, n)] else atEnd M e (A.push n w (callE M A w g as)) (n + 1) k
  | A, n, .callP _ w _ _ k | A, n, .load _ w _ _ k => atEnd M e (A.push n w ⟨none, full w⟩) (n + 1) k
  | A, n, .loadN _ h _ _ k => atEnd M e (A.push n .w (smallE h)) (n + 1) k
  | A, n, .store _ w z o _ k => atEnd M e (A.write M w z o) n k
  | A, n, .storeN _ h z o _ k => atEnd M e (A.writeB M (nBytes h) z o) n k
  | A, n, .note _ _ k => atEnd M e A n k

def tailsAt (A : Abs) : List Tail :=
  (A.up.filterMap fun q => if q.1 == 0 then (linE A .x (q.2.norm .x)).map Tail.room else none) ++
    A.le.filterMap fun (w, a, b) => (linE A w a).bind fun a => (linE A w b).map fun b => .times w a b

def tailsOf (p : Plan) (bs : List Blk) (c : Cfg) (l : List Aid) : List Aid :=
  let qs := quests p bs c l
  (List.range bs.length).map fun h =>
    let a := l.getD h {}
    match c.ps[h]?, c.invs[h]? with
    | some ws, some I =>
      let at_ := atEnd c.M (endQ p none) (open_ ws I) ws.length (body qs h)
      let good (t : Option Tail) : Bool := at_.all fun (A, n) => (Find.gaps c A n (endQ p t n)).isEmpty
      if good none then a else { a with to := ((at_.flatMap fun (A, _) => tailsAt A).eraseDups.take 24).find? fun t => good (some t) }
    | _, _ => a

def known : Size → Bool
  | .lit _ => true
  | .mul (.lit s) (.arg _) => 0 < s && s % 4 == 0
  | _ => false

def Plan.ok (p : Plan) (bs : List Blk) (size : Size) (c : Cfg) (ap : List (Nat × Size)) (tos : List Aid) : Bool :=
  Fill.ok p.ws bs p.at_ size p.to c ap p.hint tos p.near

def settled (p : Plan) (bs : List Blk) (size : Size) (c : Cfg) (ap : List (Nat × Size) := []) : Option (Cfg × List Aid) :=
  let c := { c with sk := [] }
  if p.ok bs size c ap [] then some (c, []) else
  if fixed size && p.ap.all (fixedE ·.2) then none else
    let l := tailsOf p bs c []
    if p.ok bs size c ap l then some (c, l) else none

def lateOnly (p : Plan) (bs : List Blk) (c : Cfg) : Bool :=
  let qs := quests p bs c
  1 < bs.length && c.invs.zipIdx.all fun (I, h) => let ws := c.ps.getD h []; (Find.gaps { c with sk := [] } (open_ ws I) ws.length (body qs h)).all (· == code .raw 0)

def widened (p : Plan) (bs : List Blk) (size : Size) (c : Cfg) : Plan × Cfg × List Aid :=
  if fixed size && p.ap.all (fixedE ·.2) && !lateOnly p bs c then (p, c, []) else
    let c := slim c
    let c := ordered c (quests p bs c)
    let p := { p with near := aliases { p with near := [] } bs c }
    let l := bridges c (quests p bs c)
    let qs := quests p bs c l
    (p, risen (ordered c qs) qs p.ws.length, l)

def settledW (p : Plan) (bs : List Blk) (size : Size) (c : Cfg × List Aid) (ap : List (Nat × Size) := []) : Option (Cfg × List Aid) :=
  if c.2.isEmpty then none else
    let l := tailsOf p bs { c.1 with sk := [] } c.2
    if p.ok bs size { c.1 with sk := [] } ap l then some ({ c.1 with sk := [] }, l) else none

def fewerUps (good : Cfg → Bool) (c : Cfg) : Cfg :=
  ((c.invs.zipIdx.flatMap fun (I, h) => (List.range I.up.length).reverse.map (h, ·)).foldl (fun c (h, k) =>
    let d := { c with invs := c.invs.modify h fun I => { I with up := I.up.eraseIdx k } }
    if good d then d else c) c)

def trimmed (p : Plan) (bs : List Blk) (size : Size) (c : Cfg) (ap : List (Nat × Size) := []) (tos : List Aid := []) : Cfg :=
  let good (c : Cfg) : Bool := p.ok bs size c ap tos
  let c := if tos.isEmpty then c else fewerUps good c
  let t := Trim.fewer c (quests p bs c tos)
  if good t then t else c

def tries (ws : List Width) (bs : List Blk) (ps : List (List Width)) (at_ : Nat) (size : Size) : Nat → List Nat → Option (Plan × Cfg × List Aid)
  | 0, _ => none
  | f + 1, to => do
    let c ← search ws bs ps at_ size to
    let len ← lenE ws size
    let p : Plan := ⟨ws, at_, len, to, [], [], []⟩
    if let some (d, tos) := settled p bs size c then return (p, trimmed p bs size d [] tos, tos)
    let (q, c', l) := widened p bs size c
    if let some (d, tos) := settledW q bs size (c', l) then return (q, trimmed q bs size d [] tos, tos)
    let less := lessTo to c
    if less.isEmpty || less == to then none else tries ws bs ps at_ size f less

def asked : Prog → List Nat
  | .ret _ | .jump _ _ => []
  | .callP _ _ as k => askedPc as :: asked k
  | .ite _ t f => asked t ++ asked f
  | .bind _ _ k | .callT _ _ _ k | .load _ _ k | .store _ _ _ _ k | .loadN _ _ k | .storeN _ _ _ _ k => asked k

def gets (bs : List Blk) : List Nat :=
  (bs.flatMap fun b => (b.moves.filterMap fun m => match m with
    | .load pc _ _ => some pc
    | .deal pc _ D _ _ => if D.spans.any (!·.wr) then some pc else none
    | _ => none) ++ asked b.body).eraseDups

def beside (ws : List Width) (bs : List Blk) (ps : List (List Width)) (size : Size) (ap : List (Nat × Size)) : Nat → Plan → Option (Plan × Cfg × List Aid)
  | 0, _ => none
  | f + 1, p =>
    let c := searchP p bs ps size
    if let some (d, tos) := settled p bs size c ap then some (p, trimmed p bs size d ap tos, tos) else
    let (p, c, l) := widened p bs size c
    if let some (d, tos) := settledW p bs size (c, l) ap then some (p, trimmed p bs size d ap tos, tos) else
    let qs := quests p bs c l
    let near := (List.range bs.length).flatMap fun h => match c.ps[h]?, c.invs[h]? with
      | some ws, some I => Lent.picks c.M p.ap (open_ ws I) ws.length (body qs h)
      | _, _ => []
    let hint := p.hint.map fun (pc, j) => (pc, ((Lent.hints near).lookup pc).getD j)
    let less := lessTo p.to c
    let next := { p with hint := hint, to := if less.isEmpty then p.to else less }
    if next == p then none else beside ws bs ps size ap f next

def sizeOf (D : Deal) (k : Nat) : Option Size := (D.spans.find? fun p => p.wr && p.at_ == k).map (·.size)

structure Sure where
  at_ : Nat
  size : Size
  to : List Nat
  cfg : Cfg
  ap : List (Nat × Size) := []
  hint : List (Nat × Nat) := []
  pairs : List (Nat × Nat) := []
  tos : List Aid := []
  near : List (Nat × E) := []

def wsOf (l : OLifted) : List Width := l.o.u.sig.args

def psOf (l : OLifted) : List (List Width) := (wsOf l :: (l.o.u.heads.drop 1).map A64Run.Head.params).map (wsOf l ++ ·)

def usesE : E → List Nat
  | .lit _ => []
  | .var _ i => [i]
  | .bin _ a b | .mulh _ a b => usesE a ++ usesE b
  | .shi _ a _ | .not a | .low a | .sx a | .bit _ a => usesE a

def fromOf (env : List (List Nat)) (e : E) : List Nat := ((usesE e).flatMap fun i => env.getD i []).eraseDups

def fromR (env : List (List Nat)) : Rhs → List Nat
  | .val e => fromOf env e
  | .sel _ a b => (fromOf env a ++ fromOf env b).eraseDups

def aimsM : List Move → List (List Nat) → List Nat → List (List Nat) × List Nat
  | [], env, out => (env, out)
  | .bind _ r :: t, env, out => aimsM t (env ++ [fromR env r]) out
  | .store _ _ a _ _ :: t, env, out => aimsM t env (fromOf env a ++ out)
  | .deal _ _ D _ as :: t, env, out => aimsM t (env ++ [as.flatMap (given env), []]) ((D.spans.flatMap fun p => if p.wr then (as[p.at_]?).elim [] (given env) else []) ++ out)
  | .live .. :: t, env, out | .ask .. :: t, env, out => aimsM t env out
  | _ :: t, env, out => aimsM t (env ++ [[]]) out
where
  given (env : List (List Nat)) : Given → List Nat
    | .val _ a => fromOf env a
    | _ => []

def aimsB (env : List (List Nat)) : Prog → List (Nat × List (List Nat))
  | .ret _ => []
  | .jump h as => [(h, as.map fun q => fromOf env q.2)]
  | .ite _ t f => aimsB env t ++ aimsB env f
  | .bind _ r k => aimsB (env ++ [fromR env r]) k
  | .callT _ _ _ k | .callP _ _ _ k | .load _ _ k | .loadN _ _ k => aimsB (env ++ [[]]) k
  | .store _ _ _ _ k | .storeN _ _ _ _ k => aimsB env k

def aims (n : Nat) (ps : List Nat) (bs : List Blk) : List Nat :=
  let first := ps.zipIdx.map fun (m, h) => if h == 0 then (List.range n).map ([·]) else List.replicate m []
  let turn (envs : List (List (List Nat))) : List (List (List Nat)) :=
    let js := (bs.zip envs).flatMap fun (b, env) => aimsB (aimsM b.moves env []).1 b.body
    js.foldl (fun envs (h, l) => envs.modify h fun old => (old.zip l).map fun (a, b) => (a ++ b).eraseDups) envs
  let rec go : Nat → List (List (List Nat)) → List (List (List Nat))
    | 0, envs => envs
    | f + 1, envs => let next := turn envs; if next == envs then envs else go f next
  (((bs.zip (go (n * bs.length + 1) first)).flatMap fun (b, env) => (aimsM b.moves env []).2)).eraseDups

def aimed (l : OLifted) : List Nat := let n := (wsOf l).length; aims n ((psOf l).map fun ps => ps.length - n) l.blocks

def fillsOf (l : OLifted) (D : Deal) : List Sure :=
  let ws := wsOf l
  let to := puts l.blocks
  if to.isEmpty then [] else
  (aimed l).mergeSort.filterMap fun k => do
    let size ← sizeOf D k
    if !known size || !surely k size D || !fixed size && D.spans.any (fun p => !p.wr && p.at_ != k) then none else
    let (p, c, tos) ← tries ws l.blocks (psOf l) k size 3 to
    return ⟨k, size, p.to, c, [], [], [], tos, p.near⟩

def best (D : Deal) (l : List Sure) : Deal := l.foldl (fun D s => sure s.at_ D s.pairs) D

def closeOf (l : OLifted) (D : Deal) (have_ : List Nat) : Option Sure :=
  let ws := wsOf l
  let to := puts l.blocks
  if to.isEmpty then none else
  (aimed l).mergeSort.findSome? fun k => do
    let size ← sizeOf D k
    if have_.contains k || !known size || !surely k size D then none else
    let ap := (D.spans.filter fun p => !p.wr && p.at_ != k && plainAt p.at_ p.size p).map fun p => (p.at_, p.size)
    if ap.isEmpty then none else
    let D' := sure k D
    let m ← D'.spans.findIdx? (plainAt k size)
    let pairs ← ap.mapM fun q => (D'.spans.findIdx? (plainAt q.1 q.2)).map (·, m)
    let len ← lenE ws size
    let aps ← apE ws ap
    let (p, c, tos) ← beside ws l.blocks (psOf l) size ap 5 ⟨ws, k, len, to, aps, (gets l.blocks).map (·, 0), []⟩
    if parted k size (sure k D pairs) ap then return ⟨k, size, p.to, c, ap, p.hint, pairs, tos, p.near⟩ else none

def sizeS : Size → String
  | .lit n => s!"(.lit {n})"
  | .arg i => s!"(.arg {i})"
  | .mul a b => s!"(.mul {sizeS a} {sizeS b})"
  | _ => "(.lit 0)"

def text (f : String) (rw : Width) (ws : List Width) (D : Deal) (l : List Sure) : String := Id.run do
  let mut D := D
  let mut out := ""
  let pairS (p : Nat × Nat) : String := s!"({p.1}, {p.2})"
  let tailS (t : Option Tail) : String := match t with
    | some (.room e) => s!"some (.room {eS e})"
    | some (.times w a b) => s!"some (.times {wS w} {eS a} {eS b})"
    | none => "none"
  let toS (a : Aid) : String := s!"⟨{tailS a.to}, {ls (fun (q : E × E) => s!"({eS q.1}, {eS q.2})") a.via}⟩"
  for s in l do
    D := sure s.at_ D s.pairs
    let ap := ls (fun (p : Nat × Size) => s!"({p.1}, {sizeS p.2})") s.ap
    out := out ++ s!"def {f}.fill{s.at_} : A64Safe.Cfg :=\n  {All.cfgSrc s.cfg}\n\n" ++
      s!"theorem {f}.fills{s.at_} : A64Safe.Fill.Fills {wS rw} {ls wS ws} {f}.blocks {s.at_} {sizeS s.size} {ap} :=\n" ++
      s!"  A64Safe.Fill.fills (to := {ls toString s.to}) (c := {f}.fill{s.at_}) (hint := {ls pairS s.hint}) (tos := {ls toS s.tos}) (near := {ls (fun (q : Nat × E) => s!"({q.1}, {eS q.2})") s.near}) (by kernel_rfl)\n\n#print axioms {f}.fills{s.at_}\n\n" ++
      s!"def {f}.sure{s.at_} : A64Run.Deal := {D.record}\n\n"
  return out

def spanSrc (f : String) (p : Span) : String :=
  if counts p then s!".inr ⟨_, by kernel_rfl, {f}.fills{p.at_}⟩" else ".inl (by kernel_rfl)"

def swornText (f : String) (u : A64Run.Fn) (D : Deal) (l : List Sure) (ts : List A64Safe.Pass.Tie) : String :=
  match l.getLast? with
  | none => ""
  | some last =>
    let far := A64Safe.Pass.farSrc (A64Safe.Pass.farOf u ts)
    let steps := l.foldl (fun h s => s!"(A64Safe.Fill.obeys_sure (D' := {f}.sure{s.at_}) {s.at_} {sizeS s.size} (by kernel_rfl) {h})") "h"
    let near := if ts.isEmpty then "trivial" else s!"⟨{String.join (ts.map fun t => A64Safe.Pass.vouchSrc u t ++ ", ")}trivial⟩"
    s!"theorem {f}.vouched{last.at_} \{img : Mem} \{entry : BitVec 64} (hk : {f}.linked img entry) : A64Safe.Fill.Vouched img {far} entry {f}.sure{last.at_} := by\n" ++
    s!"  obtain ⟨callee, data, ha, hl, hd, hg, {String.join (ts.map fun t => s!"k{t.g}, ")}_⟩ := hk\n" ++
    s!"  exact A64Safe.Fill.Vouched.runs (D := {f}.sure{last.at_}) {f}.fn {f}.blocks ha hl hd hg (ocheck_ok {f}.checked).2.2 (by kernel_rfl) ⟨{String.join ((best D l).spans.map fun p => spanSrc f p ++ ", ")}trivial⟩\n" ++
    s!"    (A64Safe.Fill.rests (l := {ls (fun t => toString t.g) ts}) (by kernel_rfl) {near})\n\n#print axioms {f}.vouched{last.at_}\n\n" ++
    s!"theorem {f}.sworn{last.at_} \{img : Mem} \{entry : BitVec 64} (hk : {f}.linked img entry) \{room : Nat} \{s0 : State} \{K : Shelf} (h : Obeys img entry room s0 K {f}.deal) :\n" ++
    s!"    A64Safe.Fill.Sworn img {far} entry room s0 K {f}.sure{last.at_} :=\n  ⟨{steps}, {f}.vouched{last.at_} hk⟩\n\n"

end A64Safe.Fill
