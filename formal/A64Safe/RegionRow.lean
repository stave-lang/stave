import A64Safe.OutRow
import A64Safe.LentFind
import A64Safe.Veil

set_option autoImplicit false

namespace A64Safe.RegionRow

open A64 A64Run A64Run.Plan A64Run.OutPlan A64Run.Emit A64Safe.OutRow

inductive Span where
  | lit (n : Nat)
  | times (k : Nat)
  | upto (k : Nat)
  | cases (k : Nat) (l : List (Nat × Nat × Nat))
  deriving Repr

structure Reg where
  j : Nat
  z : Nat
  s : Span
  deriving Repr

structure Wish where
  r : Req
  regs : List Reg
  veiled : List Nat

def partOf (s : String) : Option (Nat × Nat × Nat) :=
  match s.splitOn "*" with
  | [r, n] => match r.splitOn "-" with
    | [a, b] => do return (← a.toNat?, ← b.toNat?, ← n.toNat?)
    | _ => none
  | _ => none

def spanOf (s : String) : Option (Nat × Span) :=
  if s.startsWith "e" then
    match (s.drop 1).toString.splitOn "@" with
    | [z, k] => do return (← z.toNat?, .upto (← k.toNat?))
    | _ => none
  else if s.startsWith "c" then
    match (s.drop 1).toString.splitOn ":" with
    | [h, t] => match h.splitOn "@" with
      | [z, k] => do return (← z.toNat?, .cases (← k.toNat?) (← (t.splitOn ",").mapM partOf))
      | _ => none
    | _ => none
  else match OutRow.ptrParts s with
    | some (z, .lit n) => some (z, .lit n)
    | some (z, .arg k) => some (z, .times k)
    | _ => none

def isPlain (s : String) : Bool := s == "w" || s == "x" || s == "d"

def tiles (top : Nat) : Nat → List (Nat × Nat × Nat) → Bool
  | at_, [] => at_ == top
  | at_, (lo, hi, _) :: t => lo == at_ && decide (lo ≤ hi) && tiles top (hi + 1) t

def wishOf (l : String) : Option Wish :=
  match (l.splitOn " ").filter (· ≠ "") with
  | "fn" :: name :: ret :: argc :: rest => do
    let n ← argc.toNat?
    let ts := rest.take n
    let regs ← (ts.zipIdx.filter fun (s, _) => !isPlain s && s != "o").mapM fun (s, j) => (spanOf s).map fun (z, p) => (⟨j, z, p⟩ : Reg)
    let r ← OutRow.reqOf (" ".intercalate ("fn" :: name :: ret :: argc :: (ts.map fun s => if isPlain s then s else "x") ++ rest.drop n))
    let wide (k : Nat) : Option Width := if (ts[k]?.map isPlain).getD false then (r.args[k]?).map (·.wd) else none
    let fine := regs.all fun g => [1, 2, 4, 8].contains g.z && match g.s with
      | .lit _ => true
      | .times k => (wide k).isSome
      | .upto k => wide k == some .x
      | .cases k l => wide k == some .w && tiles (2 ^ 32) 0 l
    let picks := regs.filter fun g => match g.s with | .cases .. => true | _ => false
    if !fine || picks.length > 1 || ts.length != n then none
    return ⟨r, regs, (ts.zipIdx.filter fun (s, _) => s == "o").map (·.2)⟩
  | _ => none

structure Piece where
  pick : Option (Nat × Nat × Nat × Nat)
  rs : List Rng
  fs : List Fact
  B : Lent.Lens
  z : List Nat
  brim : Option (Nat × Nat × Nat × Nat)
  regs : List Reg

def stepOf (g : Reg) : Nat := match g.s with
  | .times _ => if g.z == 1 then 1 else 0
  | _ => Nat.log2 g.z + 1

def evenly (regs : List Reg) : List (Nat × Nat) := regs.filterMap fun g => match g.s with
  | .upto _ => if g.z == 1 then none else some (g.j, Nat.log2 g.z)
  | _ => none

def strides (regs : List Reg) : List Nat := regs.map fun g => match g.s with
  | .upto _ => if g.z == 1 then 0 else stepOf g
  | _ => 0

def piecesOf (w : Wish) (ws : List Width) : List Piece :=
  let one (pick : Option (Nat × Nat × Nat × Nat)) : Piece :=
    let bound (j : Nat) (d : Width) : Rng := w.regs.foldl (fun r g => match g.s with
      | .lit n => if g.j == j then (r.1, min r.2 (2 ^ 64 - 1 - g.z * n)) else r
      | .times k => if k == j then (r.1, min r.2 ((2 ^ 64 - 1) / g.z)) else r
      | .upto _ => r
      | .cases k _ => match pick with
        | some (_, lo, hi, n) => if k == j then (max r.1 lo, min r.2 hi) else if g.j == j then (r.1, min r.2 (2 ^ 64 - 1 - g.z * n)) else r
        | none => r) (0, All.ceil d)
    let globs := w.r.globs.zipIdx.map fun (n, m) => (w.r.args.length + m, n)
    let rs := ws.zipIdx.map fun (d, j) => match globs.find? (·.1 == j) with
      | some (_, n) => (0, 2 ^ 64 - 1 - n)
      | none => bound j d
    let lens := w.regs.map fun g => (E.var .x g.j, match g.s with
      | .lit n => E.lit (g.z * n)
      | .times k => .bin .mul (.var (ws.getD k .x) k) (.lit g.z)
      | .upto k => .bin .sub (.var .x k) (.var .x g.j)
      | .cases _ _ => .lit (g.z * ((pick.map fun p => p.2.2.2).getD 0)))
    let fs := w.regs.flatMap fun g => match g.s with
      | .upto k => Region.gapF g.j k :: if g.z == 1 then [] else [Region.stepF g.j k (Nat.log2 g.z)]
      | _ => []
    ⟨pick, rs, fs, lens ++ globs.map fun (j, n) => (E.var .x j, E.lit n), strides w.regs, none, w.regs⟩
  match w.regs.findSome? fun g => match g.s with | .cases k l => some (k, l) | _ => none with
  | some (k, l) => l.map fun (lo, hi, n) => one (some (k, lo, hi, n))
  | none => [one none]

def brims (w : Wish) (ws : List Width) : List (List Piece) :=
  let taken := w.regs.flatMap fun g => match g.s with
    | .upto e => [g.j, e]
    | _ => [g.j]
  let free := (w.r.args.zipIdx.filter fun (a, k) => a.size == 0 && !a.fl && !taken.contains k && !w.veiled.contains k).map (·.2)
  match piecesOf w ws with
  | [q] => if q.pick.isSome then [] else w.regs.zipIdx.flatMap fun (g, at_) => match g.s with
    | .upto e => if g.z != 1 then [] else free.map fun k =>
      let near := w.regs.set at_ { g with s := .times k }
      let within (b : Rng) : List Rng := q.rs.zipIdx.map fun (r, i) => if i == k then meet r b else r
      [{ q with
          rs := within (0, Region.half)
          fs := q.fs ++ [Region.runF g.j e, Region.brimF g.j e k]
          B := q.B.set at_ (.var .x g.j, .bin .mul (.var (ws.getD k .x) k) (.lit 1))
          z := strides near
          brim := some (g.j, e, k, 0)
          regs := near },
        { q with rs := within (1, Region.half), fs := q.fs ++ [Region.runF g.j e, Region.pastF g.j e k], brim := some (g.j, e, k, 1) }] ++
        if ws[k]? == some .w then [] else [{ q with rs := within (Region.half + 1, 2 ^ 64 - 1), fs := q.fs ++ [Region.runF g.j e], brim := some (g.j, e, k, 2) }]
    | _ => []
  | _ => []

def paces (p : Lent.Plan) (z : List Nat) (ws : List Width) : List (Width × Lin) :=
  let g := p.ws.length
  let steps := (p.B.zip z).filterMap fun (b, e) => match b.1 with
    | .var _ j => if 2 ≤ e then some (j, e - 1) else none
    | _ => none
  steps.flatMap fun (j, k) => ws.zipIdx.filterMap fun (w, i) => if g ≤ i && w == .x then some (.x, ⟨0, [(j, 2 ^ 64 - 2 ^ (64 - k)), (i, 2 ^ (64 - k))]⟩) else none

def brinks (regs : List Reg) (g : Nat) (F : List (Option Lin)) (ws : List Width) : List (Width × Lin) :=
  let own := ws.zipIdx.drop g
  let lines := regs.flatMap fun r => match r.s with
    | .upto e =>
      let from_ (i : Nat) (ok : Nat × Nat → Bool) : Option Bool := ((F[i]?).join).map fun L => L.l.any ok
      let on := own.filter fun (w, i) => w == .x && from_ i (fun q => (q.1 == r.j || q.1 == e) && q.2 == 1) == some true
      let off := own.filter fun (_, i) => from_ i (fun q => q.1 == r.j || q.1 == e) != some true
      on.flatMap fun (_, i) =>
        let up := (Lin.atom e).sub (.atom i)
        let down := (Lin.atom i).sub (.atom r.j)
        up :: down :: off.flatMap fun (w, j) => up.sub ((Lin.atom j).scale r.z) :: if w == .w then [down.sub (.atom j)] else []
    | _ => []
  ((lines.take 14).flatMap fun L => [(Width.x, L.norm .x), (Width.x, (L.scale minus1).norm .x)]).eraseDups

def hops (c : Cfg) : Abs → Nat → Q → List Nat
  | _, _, .ret _ => []
  | A, n, .bind w r k => hops c (A.bind c.M n w r) (n + 1) k
  | A, n, .ite g t f =>
    (match grasp c.M A g true with | some A => hops c A n t | none => []) ++
      (match grasp c.M A g false with | some A => hops c A n f | none => [])
  | _, _, .jump h _ => [h]
  | A, n, .callT w g as k => hops c (A.push n w (callE c.M A w g as)) (n + 1) k
  | A, n, .callP _ w _ _ k => hops c (A.push n w ⟨none, full w⟩) (n + 1) k
  | A, n, .load _ w _ _ k => hops c (A.push n w ⟨none, full w⟩) (n + 1) k
  | A, n, .store _ w size o _ k => hops c (A.write c.M w size o) n k
  | A, n, .loadN _ h _ _ k => hops c (A.push n .w (smallE h)) (n + 1) k
  | A, n, .storeN _ h size o _ k => hops c (A.writeB c.M (nBytes h) size o) n k
  | A, n, .note _ _ k => hops c A n k

def reached (c : Cfg) (qs : List Q) : List Nat :=
  let next := (c.ps.zip c.invs).zipIdx.map fun ((ws, I), h) => hops c (open_ ws I) ws.length (body qs h)
  c.ps.foldl (fun on _ => (on ++ on.flatMap fun h => next.getD h []).eraseDups) [0]

def hunt (qs : List Q) (ps : List Prog) (ws : List (List Width)) (lits : List Nat) (pre : Ask) (g : Nat) (extra : List (List (Width × Lin))) (regs : List Reg) : Cfg :=
  let ks := (lits.flatMap fun n => [n - 1, n, n + 1]).eraseDups ++ [2 ^ 31 - 1, 2 ^ 32 - 2, 2 ^ 32 - 1, 2 ^ 63 - 1, 2 ^ 64 - 2]
  let whole := ws.map fun w => some (⟨w.map full, [], 0, []⟩ : Find.Head)
  let wide := (ps.flatMap Find.shifts).eraseDups.filter fun k => 1 ≤ k && k ≤ 6
  let arcs := Find.leapsOf (Find.cfgOf [] [] ws whole) qs whole
  let arcs' := arcs.map fun j => (⟨j.src, j.to, j.av⟩ : Ties.Arc)
  let pace := Find.stepsOf arcs ++ wide.flatMap (fun k => (2 ^ 64 + 2 ^ k) :: Find.powers .x k) ++ (if ps.any Find.odds then [2 ^ 31, 2 ^ 63] else [])
  let odd := Find.strides (ps.flatMap Find.lits)
  let M := pace.eraseDups ++ (2 ^ 64 - 1) :: (2 ^ 32 - 1) :: odd
  let first : Find.Head := ⟨(ws.headD []).zipIdx.map fun (w, i) => meet (full w) (pre.rs.getD i (full w)), pre.fs.map (fun f => (⟨f.w, f.l⟩, f.lo, f.hi)), 0, []⟩
  let start := ws.zipIdx.map fun (_, i) => if i == 0 then some first else none
  let os := ws.zipIdx.map fun (ps, i) =>
    let from_ (r : Width → Rng) := Find.offs M ps.length (open_ ps ⟨ps.map r, [], 0, [], []⟩) ps.length (body qs i)
    (from_ full ++ from_ fun w => if w == .w then (2 ^ 20, 2 ^ 31) else full w).eraseDups.take 8
  let stops := ws.zipIdx.map fun (ps, i) => (Find.ends M ps.length (open_ ps ⟨ps.map full, [], 0, [], []⟩) ps.length (body qs i)).eraseDups
  let more := (Ties.all ws arcs' os).zipIdx.map fun (t, i) => t ++ Ties.held arcs' i ((os.getD i []).map (Width.x, ·) ++ stops.getD i [])
  let more := (more.zip (Ties.origins g ws arcs' more)).map fun (a, b) => (a ++ b).eraseDups
  let F := if regs.isEmpty then [] else Ties.forms g ws arcs'
  let more := more.zipIdx.map fun (t, i) => t ++ extra.getD i [] ++ if i == 0 || regs.isEmpty then [] else brinks regs g (F.getD i []) (ws.getD i [])
  let ks := ks ++ ((stops.flatten.flatMap Find.turn).eraseDups.take 12 |>.flatMap fun n => [n - 1, n, n + 1])
  let hs := Find.settle os M [] ws qs ks 90 0 start false more
  let c := Find.cfgOf M [] ws hs
  let on := reached c qs
  let invs := (c.invs.zip (hs.zip ws)).zipIdx.map fun ((I, h, w), i) => if h.isNone || !on.contains i then { I with fs := [absurd_], bs := w.map full } else I
  { c with sk := [], term := false, invs := invs, cut := 0, cells := [], room := [] }

def search (p : Lent.Plan) (z : List Nat) (ps : List (List Width)) (a : Ask) (regs : List Reg) (qs : List Q) : Cfg :=
  let flat := qs.map All.flatQ
  hunt qs flat ps ((flat.flatMap Find.lits).filter (· < 2 ^ 32)).eraseDups a p.ws.length (ps.map (paces p z)) regs

def thin (p : Lent.Plan) (z : List Nat) (bs : List Blk) (c : Cfg) (a : Ask) : Cfg :=
  let all : List (Nat × Fact) := c.invs.zipIdx.flatMap fun (I, h) => if h == 0 then [] else I.fs.eraseDups.map fun f => (h, f)
  let first : List (Nat × Fact) := ((c.invs.headD ⟨[], [], 0, [], []⟩).fs.eraseDups).map fun f => (0, f)
  let good (l : List (Nat × Fact)) : Bool := Region.ok p z bs (Lent.withFacts c (first ++ l)) a
  if !good all then c else
  let slim := all.filter fun q => q.2.hi - q.2.lo < 2 ^ 62
  let all := if good slim then slim else all
  let fuel := max 24 (min 160 (6000 / (all.length * bs.length + 1)))
  let l := Lent.thinner good 12 ((all.length + 1) / 2) all fuel
  let c := Lent.withFacts c (first ++ l)
  { c with M := Lent.thinner (fun M => Region.ok p z bs { c with M := M } a) 8 ((c.M.length + 1) / 2) c.M (fuel / 4) }

def rounds (p : Lent.Plan) (z : List Nat) (bs : List Blk) (ps : List (List Width)) (a : Ask) (regs : List Reg) : Nat → Option (Lent.Plan × Cfg)
  | 0 => none
  | n + 1 =>
    let lay : Cfg := { M := [], sk := [], term := false, ps := ps, invs := [], cs := [] }
    let qs := Lent.Stride.quests p z bs lay
    let c := search p z ps a regs qs
    if Region.ok p z bs c a then some (p, thin p z bs c a) else
    let p' := { p with hint := Lent.hints (Lent.walk p bs c (Lent.quests p bs lay)) }
    if p'.hint == p.hint then none else rounds p' z bs ps a regs n

def seek (l : OLifted) (ws : List Width) (bs : List Blk) (rims : Bool) (q : Piece) : Option (List Nat × Lent.Plan × Cfg) :=
  let ps := (ws :: (l.o.u.heads.drop 1).map A64Run.Head.params).map (ws ++ ·)
  let a := Region.pre ws q.rs q.fs (evenly q.regs)
  let lay : Cfg := { M := [], sk := [], term := false, ps := ps, invs := [], cs := [] }
  let rim := if rims then q.regs.filter fun g => match g.s with | .upto _ => true | _ => false else []
  let one (z : List Nat) (cut : Nat) : Option (List Nat × Lent.Plan × Cfg) :=
    let p : Lent.Plan := { ws := ws, B := q.B, cut := cut }
    let c := search p z ps a rim ((Lent.quests p bs lay).map Lent.plain)
    (rounds { p with hint := Lent.hints (Lent.walk p bs c (Lent.quests p bs lay)) } z bs ps a rim 3).map fun (p, c) => (z, p, c)
  let n := min 4 (((Lent.quests { ws := ws, B := q.B } bs lay).map A64Safe.Find.sels).foldl max 0)
  let close := q.regs.map stepOf
  let ways := [(q.z, 0), (close, 0)] ++ if n == 0 then [] else [(q.z, n), (close, n)]
  if rims && rim.isEmpty then none else ways.eraseDups.findSome? fun (z, k) => one z k

def certify (o : OFn) (bs : List Blk) (ws : List Width) (edges : List Border.Edge) (q : Piece) : Except String All.Cert :=
  match (List.range bs.length).mapM fun h => sblock o h (blockAt bs h) with
  | none => .error "the places of divisions and shifts were not found again in the blocks"
  | some ms =>
    if !marksOk o ms || ms.map SBlk.strip != bs then .error "the marked blocks are not the blocks of the model" else
    let t : All.Task := ⟨ms, ws :: (o.u.heads.drop 1).map A64Run.Head.params, ⟨q.rs, q.fs⟩⟩
    let f := All.find t
    if !Find.whole f then .ok { bs := ms, cfg := f.cfg, pre := t.pre, left := f.left, term := f.cfg.term, size := o.u.size } else
    let c := All.certWith o t edges f
    if All.certAll (ms.map (All.fenced c.asm)) f.cfg t.pre && (f.cfg.cellsAt 0).isEmpty then .ok c else .error "the certificate that the search found is not accepted"

structure Words where
  f : String
  w : Wish
  l : OLifted
  ws : List Width

namespace Words

variable (x : Words)

def argc : Nat := x.w.r.args.length

def name (j : Nat) : String := if j < x.argc then s!"a{j}" else s!"g{j - x.argc}"

def binds : String := String.join (x.ws.zipIdx.map fun (d, j) => s!" ({x.name j} : {A64Run.Print.tyOf d})")

def apps : String := String.join (x.ws.zipIdx.map fun (_, j) => " " ++ x.name j)

def vals : String := "[" ++ ", ".intercalate (x.ws.zipIdx.map fun (d, j) => s!"{wS d} {x.name j}") ++ "]"

def bytes (g : Reg) (pick : Option Nat) : String :=
  match g.s with
  | .lit n => toString (g.z * n)
  | .times k => s!"{g.z} * {x.name k}.toNat"
  | .upto k => s!"({x.name k}.toNat - {x.name g.j}.toNat)"
  | .cases k _ => match pick with
    | some n => toString (g.z * n)
    | none => s!"{x.f}.bytes{g.j} {x.name k}"

def room (pick : Option Nat) : List (String × String) :=
  (x.w.regs.flatMap fun g => match g.s with
    | .upto k =>
      [(s!"hu{g.j}", s!"{x.name g.j}.toNat ≤ {x.name k}.toNat"), (s!"hv{g.j}", s!"{x.name k}.toNat - {x.name g.j}.toNat < 2 ^ 63")] ++
        if g.z == 1 then [] else [(s!"hz{g.j}", s!"({x.name k}.toNat - {x.name g.j}.toNat) % {g.z} = 0")]
    | _ => [(s!"hb{g.j}", s!"{x.name g.j}.toNat + {x.bytes g pick} < 2 ^ 64")]) ++
  x.w.r.globs.zipIdx.map fun (n, m) => (s!"hbg{m}", s!"g{m}.toNat + {n} < 2 ^ 64")

def roomB (pick : Option Nat) : String := String.join ((x.room pick).map fun (n, t) => s!" ({n} : {t})")

def roomA (pick : Option Nat) : String := String.join ((x.room pick).map fun (n, _) => " " ++ n)

def bufs (pick : Option Nat) : String :=
  s!"({ls (fun (p : String × String) => s!"({p.1}, {p.2})") ((x.w.regs.map fun g => (x.name g.j, x.bytes g pick)) ++ x.w.r.globs.zipIdx.map fun (n, m) => (s!"g{m}", toString n))} : A64Safe.Bufs)"

def pickOf (q : Piece) : Option Nat := q.pick.map fun p => p.2.2.2

def pickB (q : Piece) : String := match q.pick with
  | some (k, lo, hi, _) => s!" (hc : {lo} ≤ {x.name k}.toNat ∧ {x.name k}.toNat ≤ {hi})"
  | none => ""

def lens : String :=
  let one (g : Reg) : String := match g.s with
    | .times k => s!"(A64Safe.Lent.len_{if x.ws.getD k .x == .w then "w" else "x"} (by omega))"
    | .upto _ => s!"(A64Safe.Region.len_gap hu{g.j})"
    | _ => "(A64Safe.Lent.len_lit (by omega))"
  (x.w.regs.map one ++ x.w.r.globs.map fun _ => "(A64Safe.Lent.len_lit (by omega))").foldr (fun a t => s!"(A64Safe.Lent.bufs_cons rfl {a} {t})") "rfl"

def evens (z : List Nat) : String :=
  ((x.w.regs.zip z).map fun (g, e) => if e == 0 then "A64Safe.Lent.Stride.even_skip" else if e == 1 then "A64Safe.Lent.Stride.even_byte" else match g.s with
    | .upto _ => s!"A64Safe.Lent.Stride.even_cons ((congrArg (· % {g.z}) (A64Safe.Region.len_gap hu{g.j})).trans hz{g.j})"
    | _ => "A64Safe.Lent.Stride.even_cons rfl").foldr (fun a t => s!"({a} {t})") "A64Safe.Lent.Stride.even_nil"

def into : String :=
  x.ws.zipIdx.foldr (fun (d, j) t => s!"(A64Safe.All.{if d == .w then "in_w" else "in_x"} (by have := {x.name j}.isLt; omega) {t})") "rfl"

def factsS (q : Piece) : String :=
  ls id ((x.w.regs.flatMap fun g => match g.s with
    | .upto k => s!"A64Safe.Region.gapF {g.j} {k}" :: if g.z == 1 then [] else [s!"A64Safe.Region.stepF {g.j} {k} {Nat.log2 g.z}"]
    | _ => []) ++ match q.brim with
    | some (i, e, k, n) => s!"A64Safe.Region.runF {i} {e}" :: if n == 0 then [s!"A64Safe.Region.brimF {i} {e} {k}"] else if n == 1 then [s!"A64Safe.Region.pastF {i} {e} {k}"] else []
    | none => [])

def heldS (q : Piece) : String :=
  ((x.w.regs.flatMap fun g => match g.s with
    | .upto _ => s!"(A64Safe.Region.gap hu{g.j} hv{g.j})" :: if g.z == 1 then [] else [s!"(A64Safe.Region.step (by decide) hu{g.j} hz{g.j})"]
    | _ => []) ++ match q.brim with
    | some (i, _, k, n) =>
      let same := if x.ws.getD k .x == .w then s!"(A64Safe.Region.low_w {x.name k})" else "rfl"
      s!"(A64Safe.Region.run hu{i} hv{i})" :: if n == 0 then [s!"(A64Safe.Region.brim {same} hu{i} hv{i} hk)"] else if n == 1 then [s!"(A64Safe.Region.past {same} hu{i} hk hj)"] else []
    | none => []).foldr (fun a t => s!"(A64Safe.Region.held_cons {a} {t})") "rfl"

def brimT (q : Piece) : String := match q.brim with
  | some (i, e, k, _) => s!"1 * {x.name k}.toNat ≤ {x.name e}.toNat - {x.name i}.toNat"
  | none => "True"

def brimB (q : Piece) : String := match q.brim with
  | some (_, _, k, n) => s!" (hk : {if n == 0 then "" else "¬ "}{x.brimT q})" ++ if n == 0 then "" else s!" (hj : {if n == 1 then "" else "¬ "}{x.name k}.toNat < 2 ^ 63)"
  | none => ""

def brimA (q : Piece) : String := match q.brim with
  | some (_, _, _, n) => if n == 0 then " hk" else " hk hj"
  | none => ""

def ofPiece (q : Piece) : Words := { x with w := { x.w with regs := q.regs } }

def entry (q : Piece) : String :=
  s!"  have hi : A64Safe.inside {x.vals} {ls All.rngSrc q.rs} = true := {x.into}\n  have hf : A64Safe.held {x.vals} {x.factsS q} = true := {x.heldS q}\n"

def meets : String := "(A64Safe.Region.enters rfl rfl rfl (by kernel_rfl) hi hf)"

def head : String :=
  let n := x.l.blocks.length
  let s : Study := ⟨x.l, allArgsL x.w.r x.l, Array.replicate n #[], Array.replicate n #[], Array.replicate n [], [], marksOf x.l.o.u.code⟩
  (({ f := x.f, s := s, globs := x.w.r.globs, gmap := x.w.r.gmap } : Paper).src x.w.r.strangers).splitOn s!"def {x.f}.bufs" |>.headD ""

def tables : String :=
  String.join (x.w.regs.map fun g => match g.s with
    | .cases _ l => s!"def {x.f}.bytes{g.j} (a : BitVec 32) : Nat :=\n  {" else ".intercalate (l.map fun (lo, hi, n) => s!"if {lo} ≤ a.toNat ∧ a.toNat ≤ {hi} then {g.z * n}")} else 0\n\n"
    | _ => "")

def certS (i : Nat) (q : Piece) (blocks : String) (p : Lent.Plan) (c : Cfg) : String :=
  s!"def {x.f}.lent{i} : A64Safe.Lent.Plan := {Lent.planSrc p}\n\ndef {x.f}.keeps{i} : A64Safe.Cfg :=\n  {All.cfgSrc c}\n\n" ++
  s!"theorem {x.f}.lends{i} : A64Safe.Region.ok {x.f}.lent{i} {q.z} {blocks} {x.f}.keeps{i} (A64Safe.Region.pre {ls wS x.ws} {ls All.rngSrc q.rs} {x.factsS q} {evenly x.w.regs}) = true := by kernel_rfl\n\n"

def split (qs : List Piece) (call : Nat → String → String) : String :=
  if let some (i, _, k, _) := (qs.head?.bind (·.brim)) then
    let at_ := (x.w.regs.findIdx? (·.j == i)).getD 0
    let cut := (List.range at_).foldl (fun t _ => s!"(A64Safe.Region.under fun hB => {t} hB)") "(A64Safe.Region.shorter hk)"
    let far := if qs.length == 3 then s!"  · by_cases hj : {x.name k}.toNat < 2 ^ 63\n    · exact {call 1 ""}\n    · exact {call 2 ""}\n"
      else s!"  · have hj : {x.name k}.toNat < 2 ^ 63 := by have := {x.name k}.isLt; omega\n    exact {call 1 ""}\n"
    s!"  by_cases hk : {(qs.head?.map x.brimT).getD "True"}\n  · have hB := {cut} hB\n    exact {call 0 ""}\n" ++ far
  else
  if qs.all (·.pick.isNone) then s!"  exact {call 0 ""}\n" else
    let arg := match qs.head?.bind (·.pick) with | some (k, _) => x.name k | none => "a0"
    let g := (x.w.regs.find? fun g => match g.s with | .cases .. => true | _ => false).getD ⟨0, 1, .lit 0⟩
    let ors := " ∨ ".intercalate (qs.map fun q => match q.pick with | some (_, lo, hi, _) => s!"({lo} ≤ {arg}.toNat ∧ {arg}.toNat ≤ {hi})" | none => "False")
    s!"  have hw : {arg}.toNat < 2 ^ 32 := {arg}.isLt\n  have hc : {ors} := by omega\n  rcases hc with {" | ".intercalate (qs.map fun _ => "hc")}\n" ++
      String.join (qs.zipIdx.map fun (q, i) =>
        s!"  · have e : {x.f}.bytes{g.j} {arg} = {g.z * ((pickOf q).getD 0)} := by\n      unfold {x.f}.bytes{g.j}\n      repeat' split\n      all_goals omega\n    rw [e] at hb{g.j} hB\n    exact {call i " hc"}\n")

def openB : String :=
  let g := x.l.o.u.sig
  s!" (img : Mem) (base : BitVec 64) (callee : Nat → BitVec 64) (data : Nat → BitVec 64)\n    (hl : Placed img base {x.f}.fn.u.code callee data) (hd : Holds img {x.f}.fn.u.data data) (s : State) (hp : Pre img base {g.depth} s){x.binds}\n    (ha : ArgsAt s {x.vals} {ls toString g.locs})"

def shutB (pick : Option Nat) : String := s!" (M : Mem) (hM : Lends img {x.l.o.u.sig.depth} s M)\n    (hB : A64Safe.Covers {x.bufs pick} M)"

def given (extra : String) (pick : Option Nat) (last : String := "") : String := s!"img base callee data hl hd s hp{x.apps} ha{extra}{x.roomA pick}{last} M hM hB"

def regions (qs : List (Piece × (Lent.Plan × Cfg) × All.Cert)) : String :=
  let f := x.f
  let ms := ((qs.head?.map fun q => q.2.2.bs).getD [])
  let asked := !dry x.l.blocks
  let some_ (t : String) : String := if asked then s!"∃ ans, Heard {f}.fn.u base s ans ∧ {t} ans" else t ++ " []"
  let fine := some_ s!"A64Safe.Fine {f}.fn {f}.blocks s {x.vals} M k"
  let safe := some_ s!"A64Safe.Safe {f}.fn {f}.marked s {x.vals} M"
  let hc (q : Piece) : String := if q.pick.isSome then " hc" else ""
  let last (i : Nat) : String := ((qs[i]?).map fun q => brimA q.1).getD ""
  let part (i : Nat) (q : Piece) (p : Lent.Plan) (c : Cfg) (k : All.Cert) : String :=
    let y := x.ofPiece q
    x.certS i q s!"{f}.blocks" p c ++
    s!"theorem {f}.inside{i}{x.openB}{x.pickB q}{x.roomB (pickOf q)}{x.brimB q}{y.shutB (pickOf q)} (k : Nat) :\n    {fine} := by\n{x.entry q}" ++
    s!"  kernel_exact A64Safe.{if asked then "fine_free" else "fine_plain"} {f}.checked (by kernel_rfl) (by kernel_rfl) ⟨data, hl, hd⟩ hp rfl ha hM (A64Safe.Region.stays_of (args := {x.vals}) {f}.lends{i} {y.evens q.z} rfl {y.lens}) (A64Safe.Region.starts {f}.lends{i} rfl {meets}) hB k\n\n" ++
    s!"def {f}.care{i} : A64Safe.Cfg :=\n  {All.cfgSrc k.cfg}\n\n" ++
    s!"theorem {f}.certified{i} : A64Safe.All.certOf {f}.fn {f}.marked ⟨[], [], []⟩ {f}.care{i} ⟨{ls All.rngSrc q.rs}, {x.factsS q}⟩ = true := by kernel_rfl\n\n" ++
    s!"theorem {f}.closed{i}{x.openB}{x.pickB q}{x.roomB (pickOf q)}{x.brimB q}{y.shutB (pickOf q)} :\n    {safe} := by\n{x.entry q}" ++
    (if asked then
      s!"  obtain ⟨ans, h1, h2, _⟩ := A64Safe.All.whole_ask {f}.certified{i} (by kernel_rfl) rfl (A64Safe.Region.meets_all hi hf) fun k => {f}.inside{i} {x.given (hc q) (pickOf q) (last i)} k\n  exact ⟨ans, h1, h2⟩\n\n"
    else s!"  exact (A64Safe.All.whole_plain {f}.certified{i} (by kernel_rfl) rfl (A64Safe.Region.meets_all hi hf) fun k => {f}.inside{i} {x.given (hc q) (pickOf q) (last i)} k).1\n\n")
  let ps := qs.map (·.1)
  x.head ++ x.tables ++ s!"def {f}.marked : List A64Safe.SBlk :=\n  [{",\n   ".intercalate (ms.map All.sblkS)}]\n\n" ++
    String.join (qs.zipIdx.map fun ((q, (p, c), k), i) => part i q p c k) ++
    s!"theorem {f}.regions{x.openB}{x.roomB none}{x.shutB none} (k : Nat) :\n    {fine} := by\n{x.split ps fun i h => s!"{f}.inside{i} {x.given h none (last i)} k"}\n#print axioms {f}.regions\n\n" ++
    s!"theorem {f}.settled{x.openB}{x.roomB none}{x.shutB none} :\n    {safe} := by\n{x.split ps fun i h => s!"{f}.closed{i} {x.given h none (last i)}"}\n#print axioms {f}.settled\n\n"

def veil (qs : List (Piece × (Lent.Plan × Cfg))) : String :=
  let f := x.f
  let ret := s!"{f}.fn.u.sig.ret"
  let check := if x.w.r.globs.isEmpty then "check" else "checkG"
  let bs := s!"({f}.blocks.map A64Safe.Veil.stillB)"
  let said (pick : Option Nat) : String :=
    s!"{f}.fn.{check} {f}.blocks = true ∧ ∀ (k : Nat) (m M : Mem) (ans : List Answer), A64Safe.Covers {x.bufs pick} M →\n      A64Safe.Veil.outerV {ret} noCalls {x.bufs pick} {f}.blocks k 0 {x.vals} m M ans = outer {ret} noCalls {f}.blocks k 0 {x.vals} m M ans"
  let part (i : Nat) (q : Piece) (p : Lent.Plan) (c : Cfg) : String :=
    x.certS i q bs p c ++
    s!"theorem {f}.lone{i}{x.binds}{x.pickB q}{x.roomB (pickOf q)} :\n    {said (pickOf q)} := by\n{x.entry q}" ++
    s!"  exact ⟨{f}.checked, fun k m M ans hM => A64Safe.Veil.unread (args := {x.vals}) (by kernel_rfl) {f}.lends{i} {x.evens q.z} rfl {x.lens} {meets} k m M ans hM⟩\n\n"
  let ps := qs.map (·.1)
  x.head ++ x.tables ++ String.join (qs.zipIdx.map fun ((q, p, c), i) => part i q p c) ++
    s!"theorem {f}.unread{x.binds}{x.roomB none} :\n    {said none} := by\n{(x.split ps fun i h => s!"{f}.lone{i}{x.apps}{h}{x.roomA none}").replace " hB\n" " ⊢\n"}\n#print axioms {f}.unread\n\n"

end Words

def once : String := ", once Lean accepts the theorem"

def lead : String :=
  "import A64Safe.LiveVc\nimport A64Run.KnowTable\nimport A64Safe.OutHit\nimport A64Safe.Veil\n\nset_option autoImplicit false\nset_option linter.unusedVariables false\nset_option maxRecDepth 100000\n\nopen A64 A64Run\n\n"

def wordsOf (l : String) : Except String Words :=
  match wishOf l with
  | none => .error "the lengths of the signature are not read"
  | some w =>
    if !w.r.odd.isEmpty then .error s!"not lifted: {oddsText w.r.odd}" else
    let r := { w.r with strangers := w.r.callees ++ w.r.strangers, callees := [] }
    match planO (askOf r []) with
    | .error e => .error s!"not lifted: {stopText r e}"
    | .ok l => .ok ⟨r.name, { w with r := r }, l, l.o.u.sig.args ++ r.globs.map fun _ => Width.x⟩

def nameOf (l : String) : String := ((l.splitOn " ").filter (· ≠ "")).getD 1 "?"

def endText (x : Words) : String :=
  let l := x.w.regs.filterMap fun g => match g.s with | .upto k => some s!"a{g.j} ends where a{k} points, whole elements, fewer than 2^63 bytes" | _ => none
  if l.isEmpty then "" else "; " ++ "; ".intercalate l ++ " [assume len:ptrdiff]"

def reqOfWish (w : Wish) (line : String) : Option Req :=
  let r := w.r
  if !r.odd.isEmpty then none else
  let forms : List (Nat × ArgForm) := w.regs.filterMap fun g => match g.s with
    | .upto k => some (g.j, .upto k)
    | .cases k l => some (g.j, .cases k l)
    | _ => none
  if forms.isEmpty then none else
  let args := r.args.zipIdx.map fun (a, i) =>
    match w.regs.find? (·.j == i) with
    | some g => match g.s with
      | .lit n => { a with size := g.z, cnt := .lit n }
      | .times k => { a with size := g.z, cnt := .arg k }
      | .upto _ | .cases .. => { a with size := g.z, cnt := .none }
    | none => a
  some { r with args := args, forms := forms, line := line }

def searchFallback (x : Words) (line : String) (more : List String) (fallback : List String) : List String × String :=
  match (reqOfWish x.w line).bind fun r => OutRow.searchLink r [] false (some x.l.o.u.sig.depth) with
  | some h =>
    let r := x.w.r
    let row := s!"{r.name}\t{hx (h.pc - 0x10000#64).toNat}\t{h.kind}\tinput\t{r.name}.leaves\t{h.detail}{searchTags r h.tags}"
    (more ++ [row], lead ++ h.lean)
  | none => (more ++ fallback, "")

def regions (line : String) : List String × String :=
  let f := nameOf line
  let open_ (kind why : String) : String := s!"{f}\t\t{kind}\tunknown\t\t{why}"
  match wordsOf line with
  | .error e => ([open_ "outside" e], "")
  | .ok x =>
    let r := x.w.r
    let far := r.strays.map fun pc => s!"{f}\t{All.hexAt (4 * pc)}\tcrosses\tunknown\t\t{Border.oddText}"
    let more := shiftRows r ++ far
    let fail (why : String) := searchFallback x line more [open_ "outside" why]
    if !r.strangers.isEmpty || x.l.o.free then fail "a buffer whose length is an end pointer or a table of cases, in a function that calls something" else
    if !r.globs.isEmpty || !r.tabs.isEmpty then fail "a buffer whose length is an end pointer or a table of cases, in a function that uses data of the program" else
    if !(x.l.blocks.all plainB) then fail "a buffer whose length is an end pointer or a table of cases, beside an own array" else
    let ps := piecesOf x.w x.ws
    let whole (rims : Bool) (ps : List Piece) : Option (List (Piece × Lent.Plan × Cfg)) := ps.mapM fun q => (seek x.l x.ws x.l.blocks rims q).map fun (z, c) => ({ q with z := z }, c)
    match whole false ps <|> (brims x.w x.ws).findSome? (whole false) <|> whole true ps with
    | none => fail "no relation found that keeps the access inside"
    | some qs =>
      match qs.mapM fun (q, c) => (certify x.l.o x.l.blocks x.ws r.edges q).map fun k => (q, c, k) with
      | .error e => searchFallback x line more [open_ "outside" "the accesses stay inside, the rest is open", open_ "end" e]
      | .ok ks =>
        match ks.find? fun (_, _, k) => !(k.term && k.left.isEmpty) with
        | some (_, _, k) => searchFallback x line more (open_ "outside" "the accesses stay inside, the rest is open" :: All.rows f (.ok k))
        | none =>
          if ks.any fun (_, _, k) => !k.asm.cross.isEmpty || !k.asm.near.isEmpty || !k.lost.isEmpty || !k.astray.isEmpty || !k.loan.isEmpty then fail "an index into an own array, beside a buffer with an end pointer" else
          let ptrs := ", ".intercalate (x.w.regs.map fun g => s!"a{g.j}")
          (more ++ [s!"{f}\t\toutside\topen\t{f}.regions\tno access outside the buffers{once}; assumes of {ptrs}: mapped for the whole length, not past the end of the address space, apart from the function's frame and code{endText x}{cpuNote x.l}",
            s!"{f}\t\twhole\topen\t{f}.settled\tevery run ends, no division by 0, no smallest number divided by -1, every shift amount below its width, accesses to the own frame area stay inside and read only what was written, under the assumptions of the row outside{once}"],
            lead ++ x.regions ks)

def veil (line : String) : List String × String :=
  let f := nameOf line
  let open_ (why : String) : List String := [s!"{f}\t\tunread\tunknown\t\t{why}"]
  match wordsOf line with
  | .error e => (open_ s!"no proof that memory without content is not read: {e}", "")
  | .ok x =>
    let bs := x.l.blocks.map Veil.stillB
    let hidden := ", ".intercalate (x.w.veiled.map fun j => s!"a{j}")
    let asks (c : Slot) : Bool := match c with
      | .word w => byReg w
      | _ => false
    if !Veil.calm x.l.blocks || x.l.o.u.code.any asks || x.w.r.strangers.any fun n => !["abort", "exit", "_exit", "__stack_chk_fail", "malloc", "calloc", "free"].contains n then (open_ s!"a callee may read {hidden}, whose content the entry does not define", "") else
    match (piecesOf x.w x.ws).mapM fun q => (seek x.l x.ws bs false q).map fun (z, c) => ({ q with z := z }, c) with
    | none => (open_ s!"a load may read {hidden}, whose content the entry does not define", "")
    | some qs =>
      let seen := (x.w.regs.map fun g => s!"a{g.j}") ++ x.w.r.globs.zipIdx.map fun (_, m) => s!"g{m}"
      ([s!"{f}\t\tunread\topen\t{f}.unread\tno load of the function reads {hidden}, whose content the entry does not define: {if seen.isEmpty then "it loads nothing through a pointer" else s!"every load reads only {", ".intercalate seen}, which lie apart from it [assume objects:apart]"}{once}"], lead ++ x.veil qs)

def writeMine (next : String → Bool → String → IO (Option String)) (out : String) (facts : Bool) (l : String) : IO (Option String) := do
  let put (line end_ : String) (tell : String → List String × String) : IO (Option String) := do
    let r := tell line
    if r.2 != "" then IO.FS.writeFile (out ++ "/" ++ nameOf line ++ end_) r.2
    return some (String.join (r.1.map (· ++ "\n")))
  if l.startsWith "region " then put (l.drop 7).toString ".lean" regions
  else if l.startsWith "veil " then put (l.drop 5).toString ".veil" veil
  else next out facts l

end A64Safe.RegionRow
