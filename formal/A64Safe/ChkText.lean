import A64Safe.ChkFind
import A64Safe.ChkParts
import A64Safe.OutRow

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Chk

open A64 A64Run A64Run.Emit A64Run.OutPlan A64Safe.OutRow

def wT : Width → String
  | .w => ".w"
  | .x => ".x"

def linT (l : Lin) : String := s!"⟨{l.c}, {ls (fun p => s!"({p.1}, {p.2})") l.l}⟩"

def rngT (r : Rng) : String := s!"({r.1}, {r.2})"

def factT (f : Fact) : String := s!"⟨{wT f.w}, {linT f.l}, {f.lo}, {f.hi}⟩"

def invT (I : Inv) : String :=
  s!"⟨{ls rngT I.bs}, {ls factT I.fs}, {I.z}, {ls (fun (r : Width × Lin) => s!"({wT r.1}, {linT r.2})") I.rank}, {ls (fun (p : Nat × Lin) => s!"({p.1}, {linT p.2})") I.up}⟩"

def cfgT (c : Cfg) : String :=
  s!"⟨{ls toString c.M}, {ls toString c.sk}, {c.term}, {ls (fun p => ls wT p) c.ps},\n  [" ++ ",\n   ".intercalate (c.invs.map invT) ++
    s!"],\n  [], {c.cut}, {ls (fun l => ls (fun (x, w) => s!"({x}, {wT w})") l) c.cells}, {ls (fun (r : Nat × Nat × Nat) => s!"({r.1}, {r.2.1}, {r.2.2})") c.room}⟩"

def askT (p : A64Safe.Ask) : String := s!"⟨{ls rngT p.rs}, {ls factT p.fs}⟩"

def wantT (x : Want) : String := s!"⟨{x.pc}, {x.lo}, {x.hi}, {x.g}, {x.a}⟩"

def fnT (f : String) (l : OLifted) : String :=
  let o := l.o
  let u := o.u
  let globs := if o.globs.isEmpty then "" else s!"\n  globs := {ls toString o.globs}\n  gmap := {ls (fun (k, m, off) => s!"({k}, {m}, {off})") o.gmap}"
  let deals := if u.deals.isEmpty then "" else s!"\n    deals := {ls (fun (d : Nat × Deal) => s!"({keyS d.1}, {d.2.text})") u.deals}"
  let outs := if u.outs.isEmpty then "" else s!"\n    outs := {u.outs}"
  s!"def {f}.fn : OFn where\n  js := {ls toString o.js}\n  room := {o.room}{globs}\n  u := \{\n    code := {wrapWords (u.code.map srcSlot)}\n    sig := {srcSig u.sig}\n    lo := {u.lo}\n    size := {u.size}\n    heads := [\n      {",\n      ".intercalate (u.heads.map srcHead)}]\n    callees := []\n    data := {ls (fun v => s!"0x{hex16 v}#64") u.data}{deals}{outs} }\n\n" ++
  s!"def {f}.blocks : List Blk :=\n  [{",\n   ".intercalate (l.blocks.map blkS)}]\n\n" ++
  s!"theorem {f}.lifted : {f}.fn.checkG {f}.blocks = true := by kernel_rfl\n\n"

def twinT (tw : List (Nat × List Nat)) : String := ls (fun t => s!"({t.1}, {ls toString t.2})") tw

def runs_ (g : Got) (bs : List Blk) : List Blk :=
  let bs := if g.ns.isEmpty then bs else onces g.ns bs
  if g.tw.isEmpty then bs else clone g.tw bs

def cleanT (f care : String) (g : Got) (size : Nat) (all : String) (pre : A64Safe.Ask) (L : List Want) : String :=
  let at_ := s!"{f}.{care} {ls toString g.P} {size} {all}"
  let hs := List.range g.cfg.ps.length
  if hs.length < 2 then s!"theorem {f}.clean : A64Safe.Chk.clean {at_} {askT pre} {ls wantT L} = true := by kernel_rfl\n\n" else
  s!"theorem {f}.rest : A64Safe.Chk.restOk {at_} {askT pre} {ls wantT L} = true := by kernel_rfl\n\n" ++
  String.join (hs.map fun h => s!"theorem {f}.part{h} : A64Safe.Chk.partOk {at_} {ls wantT L} {h} = true := by kernel_rfl\n\n") ++
  s!"theorem {f}.clean : A64Safe.Chk.clean {at_} {askT pre} {ls wantT L} = true :=\n  A64Safe.Chk.clean_parts {f}.rest {hs.foldr (fun h t => s!"(A64Safe.Chk.parts_cons {f}.part{h} {t})") "A64Safe.Chk.parts_nil"}\n\n"

def proofT (f : String) (l : OLifted) (g : Got) (pre : A64Safe.Ask) (L : List Want) : String :=
  let ns := ls toString g.ns
  let once_ := if g.ns.isEmpty then s!"{f}.blocks" else s!"(A64Safe.Chk.onces {ns} {f}.blocks)"
  let all := if g.tw.isEmpty then once_ else s!"(A64Safe.Chk.clone {f}.twins {once_})"
  let end_ := if g.ns.isEmpty && g.tw.isEmpty then s!"A64Safe.Chk.proved_of {f}.clean rfl {f}.lifted rfl"
    else if g.tw.isEmpty then s!"A64Safe.Chk.proved_like (A64Safe.Chk.like_once {f}.fits rfl) {f}.clean rfl {f}.lifted rfl"
    else if g.ns.isEmpty then s!"A64Safe.Chk.proved_like (A64Safe.Chk.like_copy {f}.same) {f}.clean rfl {f}.lifted rfl"
    else s!"A64Safe.Chk.proved_like ((A64Safe.Chk.like_copy {f}.same).trans (A64Safe.Chk.like_once {f}.fits rfl)) {f}.clean rfl {f}.lifted rfl"
  s!"def {f}.care : A64Safe.Cfg :=\n  {cfgT g.cfg}\n\n" ++
  (if g.ns.isEmpty then "" else s!"theorem {f}.fits : A64Safe.Chk.fitting {ns} {f}.blocks = true := by kernel_rfl\n\n") ++
  (if g.tw.isEmpty then "" else s!"def {f}.twins : List (Nat × List Nat) := {twinT g.tw}\n\ntheorem {f}.same : A64Safe.Chk.copies {f}.twins {once_} = true := by kernel_rfl\n\n") ++
  cleanT f "care" g l.o.u.size all pre L ++
  s!"theorem {f}.checked : A64Safe.Chk.Proved {f}.fn {f}.blocks {ls toString g.P} {askT pre} {ls wantT L} :=\n  {end_}\n\n#print axioms {f}.checked\n\n"

def header : String := "import A64Safe.ChkParts\nimport A64Run.KnowTable\nimport A64Safe.OutHit\n\nset_option autoImplicit false\nset_option linter.unusedVariables false\nset_option maxRecDepth 100000\n\nopen A64 A64Run\n\n"

def brksOf (r : Req) : List (Nat × Nat) :=
  r.code.zipIdx.filterMap fun (s, i) => match s with
    | .word w => if trapWord w then some (i, (w >>> 5).toNat % 65536) else none
    | _ => none

def paramsOf (o : OFn) : List (List Width) :=
  o.u.heads.zipIdx.map fun (t, h) => if h == 0 then o.u.sig.args ++ List.replicate o.globs.length .x else t.params

def studyC (pre : A64Safe.Ask) (L : List Want) (l : OLifted) (all : List Nat) (fat : Bool := false) : Got :=
  match seekC pre L (paramsOf l.o) l.o.u.size l.blocks all fat with
  | some g => g
  | none => ⟨{ M := [], sk := [], term := false, ps := [], invs := [], cs := [] }, [], all, [], []⟩

def natsOf (sep : String) (s : String) : List Nat := (s.splitOn sep).filterMap (·.toNat?)

def preTok (p : A64Safe.Ask) (s : String) : A64Safe.Ask :=
  match s.splitOn ":" with
  | ["r", lo, hi] => { p with rs := p.rs ++ [(lo.toNat!, hi.toNat!)] }
  | ["f", w, c, l, lo, hi] =>
    let l := (l.splitOn ",").filterMap fun t => match natsOf "*" t with
      | [k, i] => some (i, k)
      | _ => none
    { p with fs := p.fs ++ [⟨if w == "w" then .w else .x, ⟨c.toNat!, l⟩, lo.toNat!, hi.toNat!⟩] }
  | _ => p

def wantsOf (l : String) : List Want := (l.splitOn " ").filterMap fun s => match s.splitOn ":" with
  | ["w", pc, lo, hi, g] => some ⟨pc.toNat!, lo.toNat!, hi.toNat!, g.toNat!, false⟩
  | ["a", pc, lo, hi] => some ⟨pc.toNat!, lo.toNat!, hi.toNat!, 0, true⟩
  | _ => none

def preOf (l : String) : A64Safe.Ask := ((l.splitOn " ").drop 1).foldl preTok {}

def showQ (i : String) (n : Nat) : Q → String
  | .ret e => s!"{i}ret {eS e}\n"
  | .bind w r k => s!"{i}v{n} : {wT w} := {rhsS r}\n" ++ showQ i (n + 1) k
  | .ite c t f => s!"{i}if {cndS c}\n" ++ showQ (i ++ "  ") n t ++ s!"{i}else\n" ++ showQ (i ++ "  ") n f
  | .jump h as => s!"{i}jump {h} {argsS as}\n"
  | .callT w g as k => s!"{i}v{n} : {wT w} := call {g} {argsS as}\n" ++ showQ i (n + 1) k
  | .callP pc w g as k => s!"{i}v{n} : {wT w} := callP {pc} {g} {argsS as}\n" ++ showQ i (n + 1) k
  | .load pc w _ o k => s!"{i}v{n} : {wT w} := load@{pc} {eS o}\n" ++ showQ i (n + 1) k
  | .store pc w _ o v k => s!"{i}store@{pc} {wT w} {eS o} := {eS v}\n" ++ showQ i n k
  | .loadN pc h _ o k => s!"{i}v{n} : w := load{8 * nBytes h}@{pc} {eS o}\n" ++ showQ i (n + 1) k
  | .storeN pc h _ o v k => s!"{i}store{8 * nBytes h}@{pc} {eS o} := {eS v}\n" ++ showQ i n k
  | .note pc c k => s!"{i}note@{pc} {repr c}\n" ++ showQ i n k

def stateT (A : Abs) (n : Nat) : String :=
  let one (i : Nat) := s!"v{i}:{rngT (aV [] A .x (.var .x i)).r}"
  s!"    {" ".intercalate ((List.range n).map one)}\n    lin {ls (fun (p : Nat × AV) => s!"v{p.1}={linT p.2.l}") A.vs}\n    fs {ls factT (A.fs.take 12)}\n    lt {ls (fun (p : Width × Lin × Lin) => s!"{linT p.2.1}<{linT p.2.2}") A.lt} le {ls (fun (p : Width × Lin × Lin) => s!"{linT p.2.1}<={linT p.2.2}") A.le}\n"

def trail (c : Cfg) : Abs → Nat → List String → Q → List (Nat × String)
  | A, n, t, .bind w r k => trail c (A.bind c.M n w r) (n + 1) (s!"v{n} := {rhsS r}" :: t) k
  | A, n, t, .ite g a b =>
    (match assume c.M A g true with | some A => trail c A n (s!"yes {cndS g}" :: t) a | none => []) ++
      (match assume c.M A g false with | some A => trail c A n (s!"no {cndS g}" :: t) b | none => [])
  | A, n, t, .callT w g as k => trail c (A.push n w (callE c.M A w g as)) (n + 1) (s!"v{n} := call" :: t) k
  | A, n, t, .callP _ w _ _ k => trail c (A.push n w ⟨none, full w⟩) (n + 1) (s!"v{n} := callP" :: t) k
  | A, n, t, .load _ w _ _ k => trail c (A.push n w ⟨none, full w⟩) (n + 1) (s!"v{n} := load" :: t) k
  | A, n, t, .store _ w z o _ k => trail c (A.write c.M w z o) n t k
  | A, n, t, .loadN _ h _ _ k => trail c (A.push n .w (smallE h)) (n + 1) (s!"v{n} := load" :: t) k
  | A, n, t, .storeN _ h z o _ k => trail c (A.writeB c.M (nBytes h) z o) n t k
  | A, n, t, .note pc x k => (if noteOk c.M A x then [] else [(pc, "\n    ".intercalate t.reverse ++ "\n" ++ stateT A n)]) ++ trail c A n t k
  | _, _, _, _ => []

def showWhy (L : List Want) (l : OLifted) (g : Got) (P : List Nat) : String :=
  match (qsFrom L P l.o.u.size g.cfg.base 0 (runs_ g l.blocks)).bind (raiseFrom g.cfg 0) with
  | none => "no obligations\n"
  | some qs => String.join ((opened g.cfg.ps 0 qs).zipIdx.map fun (q, h) =>
      let ws := g.cfg.ps.getD h []
      let I := g.cfg.invs.getD h ⟨[], [], 0, [], []⟩
      String.join ((trail g.cfg (A64Safe.open_ ws I) ws.length [] (split g.cfg q)).map fun (pc, t) => s!"head {h} of {ws.length}: trap {hx (4 * pc)} M {g.cfg.M.take 12}\n    {t}"))

def showAll (L : List Want) (l : OLifted) (g : Got) (P : List Nat) : String :=
  match (qsFrom L P l.o.u.size g.cfg.base 0 (runs_ g l.blocks)).bind (raiseFrom g.cfg 0) with
  | none => "no obligations\n"
  | some qs => String.join ((opened g.cfg.ps 0 qs).zipIdx.map fun (q, h) =>
      s!"head {h} at {hx (4 * (l.o.u.heads.getD ((g.tw.map Prod.fst).getD h h) default).pc)} {ls wT (g.cfg.ps.getD h [])} cells {repr (g.cfg.cellsAt h)}\n  {invT (g.cfg.invs.getD h ⟨[], [], 0, [], []⟩)}\n" ++ showQ "  " (g.cfg.ps.getD h []).length q)

end A64Safe.Chk
