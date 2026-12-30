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

def searchP (p : Plan) (bs : List Blk) (ps : List (List Width)) (size : Size) : Cfg :=
  let lay : Cfg := { M := [], sk := [], term := false, ps := ps, invs := [], cs := [] }
  let qs := quests p bs lay
  let flat := qs.map All.flatQ
  let f := All.findIn 0 qs flat ps ((flat.flatMap Find.lits).filter (· < 2 ^ 32)).eraseDups (pairs p.ws (roomOf p.ws size)) {} false p.ws.length
  grown { f.cfg with cut := 0, term := false, cells := [], room := [] } qs

def search (ws : List Width) (bs : List Blk) (ps : List (List Width)) (at_ : Nat) (size : Size) (to : List Nat) : Option Cfg :=
  (lenE ws size).map fun len => searchP ⟨ws, at_, len, to, [], []⟩ bs ps size

def puts (bs : List Blk) : List Nat :=
  (bs.flatMap fun b => b.moves.filterMap fun m => match m with
    | .store pc _ _ _ _ => some pc
    | .deal pc _ D _ _ => if D.spans.any (·.wr) then some pc else none
    | _ => none).eraseDups

def lessTo (to : List Nat) (c : Cfg) : List Nat := to.filter fun pc => !(c.sk.contains (code .wild pc) || c.sk.contains (code .raw pc))

def trimmed (p : Plan) (bs : List Blk) (size : Size) (c : Cfg) (ap : List (Nat × Size) := []) : Cfg :=
  let t := Trim.fewer c (quests p bs c)
  if ok p.ws bs p.at_ size p.to t ap p.hint then t else c

def tries (ws : List Width) (bs : List Blk) (ps : List (List Width)) (at_ : Nat) (size : Size) : Nat → List Nat → Option (List Nat × Cfg)
  | 0, _ => none
  | f + 1, to => do
    let c ← search ws bs ps at_ size to
    if ok ws bs at_ size to { c with sk := [] } then
      let len ← lenE ws size
      return (to, trimmed ⟨ws, at_, len, to, [], []⟩ bs size { c with sk := [] })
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

def beside (ws : List Width) (bs : List Blk) (ps : List (List Width)) (size : Size) (ap : List (Nat × Size)) : Nat → Plan → Option (Plan × Cfg)
  | 0, _ => none
  | f + 1, p =>
    let c := searchP p bs ps size
    if ok ws bs p.at_ size p.to { c with sk := [] } ap p.hint then some (p, trimmed p bs size { c with sk := [] } ap) else
    let qs := quests p bs c
    let near := (List.range bs.length).flatMap fun h => match c.ps[h]?, c.invs[h]? with
      | some ws, some I => Lent.picks c.M p.ap (open_ ws I) ws.length (body qs h)
      | _, _ => []
    let hint := p.hint.map fun (pc, j) => (pc, ((Lent.hints near).lookup pc).getD j)
    let less := lessTo p.to c
    let next := { p with hint := hint, to := if less.isEmpty then p.to else less }
    if next == p then none else beside ws bs ps size ap f next

def sizeOf (D : Deal) (k : Nat) : Option Size := (D.spans.find? fun p => p.wr && p.at_ == k).map (·.size)

def fixed : Size → Bool
  | .lit _ => true
  | _ => false

structure Sure where
  at_ : Nat
  size : Size
  to : List Nat
  cfg : Cfg
  ap : List (Nat × Size) := []
  hint : List (Nat × Nat) := []
  pairs : List (Nat × Nat) := []

def wsOf (l : OLifted) : List Width := l.o.u.sig.args

def psOf (l : OLifted) : List (List Width) := (wsOf l :: (l.o.u.heads.drop 1).map A64Run.Head.params).map (wsOf l ++ ·)

def fillsOf (l : OLifted) (D : Deal) : List Sure :=
  let ws := wsOf l
  let to := puts l.blocks
  if to.isEmpty then [] else
  (List.range ws.length).filterMap fun k => do
    let size ← sizeOf D k
    if !fixed size || !surely k size D then none else
    let (to, c) ← tries ws l.blocks (psOf l) k size 3 to
    return ⟨k, size, to, c, [], [], []⟩

def best (D : Deal) (l : List Sure) : Deal := l.foldl (fun D s => sure s.at_ D s.pairs) D

def closeOf (l : OLifted) (D : Deal) (have_ : List Nat) : Option Sure :=
  let ws := wsOf l
  let to := puts l.blocks
  if to.isEmpty then none else
  (List.range ws.length).findSome? fun k => do
    let size ← sizeOf D k
    if have_.contains k || !fixed size || !surely k size D then none else
    let ap := (D.spans.filter fun p => !p.wr && p.at_ != k && plainAt p.at_ p.size p).map fun p => (p.at_, p.size)
    if ap.isEmpty then none else
    let D' := sure k D
    let m ← D'.spans.findIdx? (plainAt k size)
    let pairs ← ap.mapM fun q => (D'.spans.findIdx? (plainAt q.1 q.2)).map (·, m)
    let len ← lenE ws size
    let aps ← apE ws ap
    let (p, c) ← beside ws l.blocks (psOf l) size ap 5 ⟨ws, k, len, to, aps, (gets l.blocks).map (·, 0)⟩
    if parted k size (sure k D pairs) ap then return ⟨k, size, p.to, c, ap, p.hint, pairs⟩ else none

def sizeS : Size → String
  | .lit n => s!"(.lit {n})"
  | .arg i => s!"(.arg {i})"
  | .mul a b => s!"(.mul {sizeS a} {sizeS b})"
  | _ => "(.lit 0)"

def text (f : String) (rw : Width) (ws : List Width) (D : Deal) (l : List Sure) : String := Id.run do
  let mut D := D
  let mut out := ""
  let pairS (p : Nat × Nat) : String := s!"({p.1}, {p.2})"
  for s in l do
    D := sure s.at_ D s.pairs
    let ap := ls (fun (p : Nat × Size) => s!"({p.1}, {sizeS p.2})") s.ap
    out := out ++ s!"def {f}.fill{s.at_} : A64Safe.Cfg :=\n  {All.cfgSrc s.cfg}\n\n" ++
      s!"theorem {f}.fills{s.at_} : A64Safe.Fill.Fills {wS rw} {ls wS ws} {f}.blocks {s.at_} {sizeS s.size} {ap} :=\n" ++
      s!"  A64Safe.Fill.fills (to := {ls toString s.to}) (c := {f}.fill{s.at_}) (hint := {ls pairS s.hint}) (by kernel_rfl)\n\n#print axioms {f}.fills{s.at_}\n\n" ++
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
