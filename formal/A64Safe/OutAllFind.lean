import A64Safe.OutAll
import A64Safe.EndPart
import A64Safe.ExclFind
import A64Safe.Edges
import A64Safe.OutText
import A64Safe.KnowAim

set_option autoImplicit false

namespace A64Safe.All

open A64 A64Run A64Run.OutPlan A64Run.Emit A64Safe.Find A64Safe.OutRow

def moveE : Move → Prog → Prog
  | .bind w r, k => .bind w r k
  | .load _ _ a, k => .bind .x (.val a) k
  | .store _ _ a w v, k => .bind .x (.val a) (.bind w (.val v) k)
  | .ask _ _, k => k
  | .fop w g as, k => .callT w g as k
  | .deal _ _ _ _ _, k => k
  | .live _ a, k => .bind .x (.val a) k
  | .free, k => k

def flatQ : Q → Prog
  | .ret e => .ret e
  | .bind w r k => .bind w r (flatQ k)
  | .ite c t f => .ite c (flatQ t) (flatQ f)
  | .jump h as => .jump h as
  | .callT w g as k => .callT w g as (flatQ k)
  | .callP _ w _ as k => .callP w 0 (as.take 1) (flatQ k)
  | .load _ w _ o k => .load w o (flatQ k)
  | .store _ w z o v k => .store w z o v (flatQ k)
  | .loadN _ h _ o k => .loadN h o (flatQ k)
  | .storeN _ h z o v k => .storeN h z o v (flatQ k)
  | .note _ _ k => flatQ k

def flatOf (b : SBlk) : Prog := (bare b.moves).foldr moveE (flatQ b.body)

def topsQ : Q → List Nat
  | .ret _ | .jump _ _ => []
  | .bind _ _ k | .callT _ _ _ k | .load _ _ _ _ k | .store _ _ _ _ _ k | .storeN _ _ _ _ _ k | .note _ _ k => topsQ k
  | .loadN _ h _ _ k => 2 ^ (8 * nBytes h) :: topsQ k
  | .callP _ w g _ k => (if g < outBase then [] else [topOf (pullOf w (g - outBase))]) ++ topsQ k
  | .ite _ t f => topsQ t ++ topsQ f

def topsOf (b : SBlk) : List Nat :=
  ((bare b.moves).flatMap fun m => match m with | .load _ l _ => [topOf l] | _ => []) ++ topsQ b.body

def wideOf (ps : List (List Width)) (cells : List (List Find.Cell)) : List (List Width) :=
  if cells.isEmpty then ps else ps.zipIdx.map fun (t, h) => t ++ (cells.getD h []).map Prod.snd

structure Task where
  bs : List SBlk
  ps : List (List Width)
  pre : Ask

def noteLitsN : Note → List Nat
  | .shift w _ => [w.bits]
  | .sdiv w _ _ => [2 ^ (w.bits - 1)]
  | _ => []

def noteLitsQ : Q → List Nat
  | .ret _ | .jump _ _ => []
  | .bind _ _ k | .callT _ _ _ k | .callP _ _ _ _ k | .load _ _ _ _ k | .store _ _ _ _ _ k
  | .loadN _ _ _ _ k | .storeN _ _ _ _ _ k => noteLitsQ k
  | .ite _ t f => noteLitsQ t ++ noteLitsQ f
  | .note _ c k => noteLitsN c ++ noteLitsQ k

def noteLits (b : SBlk) : List Nat :=
  (b.moves.flatMap fun m => match m with | .note _ c => noteLitsN c | .move _ => []) ++ noteLitsQ b.body

def lslE : E → List Nat
  | .shi .lsl a k => k :: lslE a
  | .shi _ a _ | .not a | .low a | .sx a | .bit _ a => lslE a
  | .bin _ a b | .mulh _ a b => lslE a ++ lslE b
  | .lit _ | .var _ _ => []

def lslC : Cnd → List Nat
  | .cmp _ _ a b | .carry _ a b | .addOv _ a b | .subOv _ a b => lslE a ++ lslE b
  | .bit _ a _ => lslE a
  | .not c => lslC c
  | .and a b | .or a b => lslC a ++ lslC b
  | .tt | .ff => []

def lslR : Rhs → List Nat
  | .val e => lslE e
  | .sel c a b => lslC c ++ lslE a ++ lslE b

def lslP : Prog → List Nat
  | .ret e => lslE e
  | .bind _ r k => lslR r ++ lslP k
  | .ite c t f => lslC c ++ lslP t ++ lslP f
  | .jump _ as => as.flatMap fun p => lslE p.2
  | .callT _ _ as k | .callP _ _ as k => as.flatMap (fun p => lslE p.2) ++ lslP k
  | .load _ o k | .loadN _ o k => lslE o ++ lslP k
  | .store _ _ o v k | .storeN _ _ o v k => lslE o ++ lslE v ++ lslP k

def Task.lits (t : Task) (own : Bool) : List Nat :=
  let ps := t.bs.map flatOf
  let one := ps.flatMap (if own then tests else Find.lits)
  let ks := (ps.flatMap lslP).eraseDups.filter fun k => 1 ≤ k && k ≤ 6
  let shifted := ((one.filter fun n => 0 < n && n ≤ 1024).eraseDups.flatMap fun n => ks.map fun k => n * 2 ^ k).filter (· < 2 ^ 32) |>.eraseDups.take 16
  let notes := t.bs.flatMap noteLits
  (one ++ notes ++ shifted ++ (t.bs.flatMap topsOf).filter (· < 2 ^ 32)).eraseDups

def Task.quests (t : Task) (plan : Find.Plan) : List Q :=
  let lay : Cfg := { M := [], sk := [], term := false, ps := wideOf t.ps plan.cells, invs := [], cs := [], cells := plan.cells, room := plan.room }
  (raised lay (All.quests t.bs lay)).getD []

def findIn (cut : Nat) (qs : List Q) (ps : List Prog) (ws : List (List Width)) (lits : List Nat) (pre : Ask) (plan : Find.Plan) (ends : Bool) (g : Nat := 0) : Find.Found :=
  let own := !plan.cells.isEmpty
  let ks := (lits.flatMap fun n => [n - 1, n, n + 1]).eraseDups ++ [2 ^ 31 - 1, 2 ^ 32 - 2, 2 ^ 32 - 1, 2 ^ 63 - 1, 2 ^ 64 - 2]
  let whole := ws.map fun w => some (⟨w.map full, [], 0, []⟩ : Find.Head)
  let wide := (ps.flatMap shifts).eraseDups.filter fun k => 1 ≤ k && k ≤ 6
  let arcs := leapsOf (cfgOf [] [] ws whole) qs whole
  let arcs' := arcs.map fun j => (⟨j.src, j.to, j.av⟩ : Ties.Arc)
  let pace := stepsOf arcs ++ wide.flatMap (fun k => (2 ^ 64 + 2 ^ k) :: powers .x k) ++ (if ps.any odds then [2 ^ 31, 2 ^ 63] else [])
  let odd := strides (ps.flatMap Find.lits)
  let units := pace.eraseDups ++ odd
  let M := pace.eraseDups ++ (2 ^ 64 - 1) :: (2 ^ 32 - 1) :: odd
  let first : Find.Head := ⟨(ws.headD []).zipIdx.map fun (w, i) => meet (full w) (pre.rs.getD i (full w)), pre.fs.map (fun f => (⟨f.w, f.l⟩, f.lo, f.hi)), 0, []⟩
  let start := ws.zipIdx.map fun (_, i) => if i == 0 then some first else none
  let os := ws.zipIdx.map fun (ps, i) =>
    let from_ (r : Width → Rng) := offs M ps.length (open_ ps ⟨ps.map r, [], 0, [], []⟩) ps.length (body qs i)
    (from_ full ++ from_ fun w => if w == .w then (2 ^ 20, 2 ^ 31) else full w).eraseDups.take 8
  let stops := ws.zipIdx.map fun (ps, i) => (Find.ends M ps.length (open_ ps ⟨ps.map full, [], 0, [], []⟩) ps.length (body qs i)).eraseDups
  let more := (Ties.all ws arcs' os).zipIdx.map fun (t, i) => t ++ Ties.held arcs' i ((os.getD i []).map (Width.x, ·) ++ stops.getD i [])
  let more := if g == 0 then more else (more.zip (Ties.origins g ws arcs' more)).map fun (a, b) => (a ++ b).eraseDups
  let ks := ks ++ ((stops.flatten.flatMap Find.turn).eraseDups.take 12 |>.flatMap fun n => [n - 1, n, n + 1])
  let hs := settle os M [] ws qs ks (if own then 60 + 40 * ws.length else 90) 0 start own more
  let c := cfgOf M [] ws hs
  let ls := leapsOf c qs hs
  let sk := (over ws hs qs (gaps c)).eraseDups
  let rank := if ends then rankOf M ws units 5 (List.range ws.length) ls else none
  let deep := ((rank.getD []).map fun p => p.2.length).foldl max 0
  let invs := c.invs.zipIdx.map fun (I, i) => { I with rank := match rank with
    | none => []
    | some r => padTo deep ((r.lookup i).getD []) }
  let dead := hs.zipIdx.filterMap fun (h, i) => if h.isNone then some i else none
  let invs := invs.zipIdx.map fun (I, i) => if dead.contains i then { I with fs := [absurd_], bs := (ws.getD i []).map full } else I
  ⟨{ c with sk := sk, term := rank.isSome, invs := invs, cut := cut, cells := plan.cells, room := plan.room }, sk, {}⟩

def findAt (cut : Nat) (t : Task) (plan : Find.Plan := {}) : Find.Found :=
  findIn cut ((t.quests plan).map (fork cut)) (t.bs.map flatOf) (wideOf t.ps plan.cells) (t.lits (!plan.cells.isEmpty)) t.pre plan true

def lifted (t : Task) (qs : List Q) (ns : List Nat) : Nat → List Nat → Option Find.Found
  | 0, _ => none
  | f + 1, blind =>
    let plan := planOf qs ns blind
    let got := findAt 0 t plan
    let lost := plan.room.filterMap fun r => if got.cfg.sk.contains (code .args r.1) then some r.1 else none
    if lost.isEmpty then some got else lifted t qs ns f (if f ≤ 1 then plan.room.map Prod.fst else lost ++ blind)

def find (t : Task) : Find.Found :=
  let one := findAt 0 t
  let qs := t.quests {}
  if Find.whole one then one else
  let ns := t.ps.map List.length
  let one := if 1 < ns.length || qs.any fixedLoad then ((lifted t qs ns 4 []).map (better one)).getD one else one
  let plan : Find.Plan := ⟨one.cfg.cells, one.cfg.room⟩
  let n := min 5 ((qs.map sels).foldl max 0)
  if n == 0 || Find.whole one then one else
  match (List.range (n + 1)).reverse.find? fun k => 1 ≤ k && qs.all fun q => leaves (fork k q) ≤ 64 with
  | none => one
  | some k => better one (findAt k t plan)

def noteS : Note → String
  | .div w b => s!"(.div {wS w} {eS b})"
  | .sdiv w a b => s!"(.sdiv {wS w} {eS a} {eS b})"
  | .shift w b => s!"(.shift {wS w} {eS b})"
  | .cross o a b => s!"(.cross {eS o} {a} {b})"
  | .near o a b => s!"(.near {eS o} {a} {b})"
  | .wrap o w a b => s!"(.wrap {binS o} {wS w} {eS a} {eS b})"
  | .args as _ => s!"(.args {argsS as} ⟨[], []⟩)"

def qS (i : String) : Q → String
  | .ret e => s!".ret {eS e}"
  | .bind w r k => s!".bind {wS w} {rhsS r} <|\n{i}{qS i k}"
  | .ite c t f => s!".ite {cndS c}\n{i}  ({qS (i ++ "   ") t})\n{i}  ({qS (i ++ "   ") f})"
  | .jump h as => s!".jump {h} {argsS as}"
  | .callT w g as k => s!".callT {wS w} {g} {argsS as} <|\n{i}{qS i k}"
  | .callP pc w g as k => s!".callP {pc} {wS w} {if g < outBase then toString g else s!"(outBase + {g - outBase})"} {argsS as} <|\n{i}{qS i k}"
  | .load pc w z o k => s!".load {pc} {wS w} {z} {eS o} <|\n{i}{qS i k}"
  | .store pc w z o v k => s!".store {pc} {wS w} {z} {eS o} {eS v} <|\n{i}{qS i k}"
  | .loadN pc h z o k => s!".loadN {pc} {h} {z} {eS o} <|\n{i}{qS i k}"
  | .storeN pc h z o v k => s!".storeN {pc} {h} {z} {eS o} {eS v} <|\n{i}{qS i k}"
  | .note pc c k => s!".note {pc} {noteS c} <|\n{i}{qS i k}"

def beatS : Beat → String
  | .move m => s!".move ({moveS m})"
  | .note pc c => s!".note {pc} {noteS c}"

def sblkS (b : SBlk) : String :=
  let ms := if b.moves.isEmpty then "[]" else "[\n      " ++ ",\n      ".intercalate (b.moves.map beatS) ++ "]"
  s!"⟨{ms},\n    {qS "    " b.body}⟩"

def linSrc (l : Lin) : String := s!"⟨{l.c}, {ls (fun p => s!"({p.1}, {p.2})") l.l}⟩"

def rngSrc (r : Rng) : String := s!"({r.1}, {r.2})"

def factSrc (f : Fact) : String := s!"⟨{wS f.w}, {linSrc f.l}, {f.lo}, {f.hi}⟩"

def askSrc (p : Ask) : String := s!"⟨{ls rngSrc p.rs}, {ls factSrc p.fs}⟩"

def invSrc (I : Inv) : String :=
  s!"⟨{ls rngSrc I.bs}, {ls factSrc I.fs}, {I.z}, {ls (fun (r : Width × Lin) => s!"({wS r.1}, {linSrc r.2})") I.rank}, {ls (fun (p : Nat × Lin) => s!"({p.1}, {linSrc p.2})") I.up}⟩"

def asmSrc (a : Asm) : String :=
  let at_ (l : List (Nat × Rng)) := ls (fun (pc, r) => s!"({pc}, {rngSrc r})") l
  s!"⟨{at_ a.cross}, {at_ a.near}, []⟩"

def cfgSrc (c : Cfg) : String :=
  s!"⟨{ls toString c.M}, {ls toString c.sk}, {c.term}, {ls (fun p => ls wS p) c.ps},\n  [" ++ ",\n   ".intercalate (c.invs.map invSrc) ++
    s!"],\n  [], {c.cut}, {ls (fun l => ls (fun (x, w) => s!"({x}, {wS w})") l) c.cells}, {ls (fun (r : Nat × Nat × Nat) => s!"({r.1}, {r.2.1}, {r.2.2})") c.room}⟩"

def ceil (w : Width) : Nat := 2 ^ w.bits - 1

def roomOf (args : List OutRow.Arg) (globs : List Nat) : List Rng :=
  let up (j : Nat) (w : Width) : Rng := args.zipIdx.foldl (fun r (a, i) =>
    if a.size == 0 then r else match a.cnt with
    | .arg b => if b == j then (r.1, min r.2 ((2 ^ 64 - 1) / a.size)) else r
    | .lit n => if i == j then (r.1, min r.2 (2 ^ 64 - 1 - a.size * n)) else r
    | _ => r) (0, ceil w)
  (args.zipIdx.map fun (a, j) => up j a.wd) ++ globs.map fun n => (0, 2 ^ 64 - 1 - n)

def preOf (args : List OutRow.Arg) (globs : List Nat) : Ask :=
  let rs := roomOf args globs
  let nz := (args.zipIdx.filterMap fun (a, j) => if a.live && a.wd == .x then some j else none) ++
    (args.filterMap fun a => if a.text && 0 < a.size then match a.cnt with | .arg b => some b | _ => none else none)
  ⟨rs.zipIdx.map fun (r, j) => if nz.contains j then (max r.1 1, r.2) else r, []⟩

structure Cert where
  bs : List SBlk
  cfg : Cfg
  pre : Ask
  left : List Nat
  term : Bool
  asm : Asm := {}
  own : List (Nat × String) := []
  lines : Border.Lines := {}
  lost : List (Nat × Rng) := []
  astray : List Nat := []
  loan : List (Nat × Nat × Option Rng) := []
  size : Nat := 0
  tried : Bool := false

def sitesOf (t : Task) (c : Cfg) : List Border.Site :=
  Border.gather (Border.each c (All.quests t.bs { c with sk := [] }) (Border.spans c []))

def gapsOf (t : Task) (a : Asm) (c : Cfg) : List Nat :=
  (Border.each c (All.quests (t.bs.map (fenced a)) { c with sk := [] }) (gaps c)).eraseDups

def lends (bs : List SBlk) : List (Nat × Nat × Option Rng) :=
  (bs.flatMap fun b => (bare b.moves).flatMap fun m => match m with
    | .deal pc _ D _ as => (D.spans.filter fun p => ownAt as p.at_).map fun p => (pc, p.at_, (spotOf as p).map fun (a, k) => (a, a + k))
    | _ => []).eraseDups

def certWith (o : OFn) (t : Task) (edges : List Border.Edge) (f : Find.Found) : Cert :=
  let ls := lends t.bs
  let lent (p : Border.Site) : Bool := ls.any (·.1 == p.pc)
  let sites := (sitesOf t f.cfg).filter fun p => p.fixed || !lent p
  let (l, own) := Border.linesIn o.u edges sites
  let all : Asm := { cross := l.cross, near := l.near }
  let open_ := (gapsOf t all f.cfg).filter fun n => !f.left.contains n
  let keep := l.cross.filter fun p => !open_.contains (code .cross p.1)
  { bs := t.bs, cfg := f.cfg, pre := t.pre, left := f.left, term := f.cfg.term, asm := { cross := keep, near := l.near }, own := Border.ownText o.u edges sites l own, lines := l, astray := Border.strays o.u edges (sites.filter (!lent ·)),
    loan := ls.filter fun (pc, k, r) => !r.any (Border.given o.u edges pc k),
    lost := l.cross.filter fun p => open_.contains (code .cross p.1), size := o.u.size }

def luck (o : OFn) (t : Task) (edges : List Border.Edge) (f : Find.Found) : Option Cert :=
  if f.cfg.term || !f.cfg.sk.isEmpty || !f.left.isEmpty || !Excl.tries t.bs then none else
  let g := find { t with bs := Excl.cutAll f.cfg t.bs }
  if !Find.whole g then none else
  let areas (c : Cfg) := certWith o t edges { g with cfg := c }
  (Excl.pick (fun c => Excl.certLuck (t.bs.map (fenced (areas c).asm)) c t.pre && (c.cellsAt 0).isEmpty) f.cfg g.cfg).map fun c => { areas c with tried := true }

def certify (o : OFn) (bs : List Blk) (args : List OutRow.Arg) (globs : List Nat) (edges : List Border.Edge) (ended : Bool := false) (lucky : Bool := true) : Except String Cert :=
  match (List.range bs.length).mapM fun h => sblock o h (blockAt bs h) with
  | none => .error "the places of divisions and shifts were not found again in the blocks"
  | some ms =>
    if !marksOk o ms || ms.map SBlk.strip != bs then .error "the marked blocks are not the blocks of the model" else
    let ps := (o.u.sig.args ++ globs.map fun _ => Width.x) :: (o.u.heads.drop 1).map A64Run.Head.params
    let t : Task := ⟨ms, ps, preOf args globs⟩
    let f := find t
    if let some c := if ended || !lucky then none else luck o t edges f then .ok c else
    if !(Find.whole f || ended && f.cfg.sk.isEmpty && f.left.isEmpty) then .ok { bs := ms, cfg := f.cfg, pre := t.pre, left := f.left, term := f.cfg.term, size := o.u.size } else
    let c := certWith o t edges f
    if (if f.cfg.term then certAll (ms.map (fenced c.asm)) f.cfg t.pre else Ends.certPart (ms.map (fenced c.asm)) f.cfg t.pre) && (f.cfg.cellsAt 0).isEmpty then .ok c else .error "the certificate that the search found is not accepted"

def namesOf (binds : String) : String := Id.run do
  let mut out := ""
  let mut depth := 0
  let mut word := ""
  let mut head := false
  for c in binds.toList do
    if c == '(' then
      depth := depth + 1
      if depth == 1 then
        head := true
        word := ""
        continue
    if c == ')' then
      depth := depth - 1
      if depth == 0 then head := false
    if head && c == ':' then
      out := out ++ " " ++ word.trimAscii.toString
      head := false
    else if head then word := word ++ c.toString
  return out

def text (f : String) (args : List OutRow.Arg) (globs : List Nat) (c : Cert) (src : String) : Option String :=
  match src.splitOn s!"theorem {f}.outside " with
  | [_, rest] => match rest.splitOn " (k : Nat) :\n" with
    | binds :: said :: _ =>
      let ty := (said.splitOn " := by\n").headD ""
      let strange := (ty.splitOn "∃ ans").length == 2
      let glob := (ty.splitOn "A64Safe.FineG ").length == 2
      let name (j : Nat) : String := if j < args.length then s!"a{j}" else s!"g{j - args.length}"
      let vs := "[" ++ ", ".intercalate (args.zipIdx.map fun (a, j) => s!"{wS a.wd} a{j}") ++ "]"
      let vs := if glob then s!"({vs} ++ {ls (fun m => s!"g{m}") (List.range globs.length)}.map Val.x)" else vs
      let all := args.map (·.wd) ++ globs.map fun _ => Width.x
      let pf (j : Nat) : Option String :=
        if (c.pre.rs.getD j (0, 0)).1 == 0 then some s!"by have := {name j}.isLt; omega"
        else if (args[j]?.map fun a => a.live && a.wd == .x).getD false && (binds.splitOn s!"(hnn{j} :").length == 2 then
          some s!"by have h0 : {name j}.toNat ≠ 0 := fun e => hnn{j} (BitVec.eq_of_toNat_eq e); have := {name j}.isLt; omega"
        else match args.zipIdx.find? fun (a, i) => a.text && 0 < a.size && a.cnt == .arg j && (binds.splitOn s!"(hzp{i} :").length == 2 with
          | some (_, i) => some s!"by have := hzp{i}; have := {name j}.isLt; omega"
          | none => none
      let into? := all.zipIdx.foldr (fun (w, j) acc => match acc, pf j with
        | some t, some p => some s!"(A64Safe.All.{if w == .w then "in_w" else "in_x"} ({p}) {t})"
        | _, _ => none) (some "rfl")
      match into? with
      | none => none
      | some into =>
        let or_ := if backs c.bs then "" else "Or"
        let two (t : String) := s!"A64Safe.Safe{or_} {f}.fn {f}.marked s {vs} M {t} ∧ A64Safe.All.Kept{or_} {f}.fn {f}.marked {f}.areas {vs} M {t}"
        let kind := if c.tried then "Excl" else if c.term then "All" else "Ends"
        some <| s!"def {f}.marked : List A64Safe.SBlk :=\n  [{",\n   ".intercalate (c.bs.map sblkS)}]\n\n" ++
          s!"def {f}.areas : A64Safe.Asm := {asmSrc c.asm}\n\n" ++
          s!"def {f}.care : A64Safe.Cfg :=\n  {cfgSrc c.cfg}\n\n" ++
          s!"theorem {f}.certified : A64Safe.{kind}.certOf {f}.fn {f}.marked {f}.areas {f}.care {askSrc c.pre} = true := by kernel_rfl\n\n" ++
          (if c.tried then Excl.tried f vs binds said else "") ++
          s!"theorem {f}.settled {binds}{if c.tried then " (hx : ExclEnds s)" else ""} :\n    {if strange then s!"∃ ans, Heard {f}.fn.u base s ans ∧ {two "ans"}" else two "[]"} := by\n" ++
          s!"  have hi : A64Safe.meets {vs} {askSrc c.pre} = true := A64Safe.All.meets_of {into}\n" ++
          s!"  exact A64Safe.{kind}.whole_{if strange then "ask" else "plain"}{if backs c.bs then "" else "_or"}{if glob then "_g" else ""} {f}.certified (by kernel_rfl) rfl hi {if c.tried then s!"hx fun n hn k => {f}.tried{namesOf binds} n hn k" else s!"(fun k => {f}.outside{namesOf binds} k)"}{if c.term then "" else s!" ({f}.ended{namesOf binds})"}\n\n" ++
          s!"#print axioms {f}.settled\n\n"
    | _ => none
  | _ => none

def kindOf (n : Nat) : String × String :=
  match n % 16 with
  | 0 => ("frame", "an access may leave the function's own frame area")
  | 1 => ("unwritten", "bytes of the own frame area may be read before they are written")
  | 3 => ("div0", "the divisor may be 0")
  | 4 => ("min_div", "the smallest number may be divided by -1")
  | 5 => ("shift", "the amount may be as large as the width")
  | _ => ("model", "a place of the model without a proof")

def hexAt (n : Nat) : String := s!"+0x{String.ofList (Nat.toDigits 16 n)}"

def siteRows (name : String) (c : Cert) : List String :=
  let note := if c.tried then Excl.noted else ""
  let at_ (pc : Nat) := s!"{name}\t{hexAt (4 * pc)}\t"
  let said (r : Rng) := s!"the index stays in bytes {r.1} to {r.2 - 1} of the frame area"
  (c.asm.cross.map fun (pc, r) => at_ pc ++ s!"crosses\topen\t{name}.settled\tfor all inputs {said r}{(c.own.lookup pc).getD ", once Lean accepts the theorem"}{note}") ++
  (c.asm.near.map fun (pc, r) => at_ pc ++ s!"beside\tarray\t{name}.settled\tfor all inputs {said r}, once Lean accepts the theorem; that is no error if these bytes are one array, which the binary does not say: the index passes {" ".intercalate (((c.lines.marks.lookup pc).getD []).map toString)}, where other instructions use a fixed place, begin, or stop reading{note}") ++
  c.lost.map fun (pc, r) => at_ pc ++ s!"crosses\tunknown\t\tno proof that {said r}{match c.own.lookup pc with | some t => s!", the place of its variable{Border.assumed t}" | none => ", where one array may end: this border is a guess"}"

def rows (name : String) (r : Except String Cert) : List String :=
  match r with
  | .error e => [s!"{name}\t\tend\tunknown\t\t{e}"]
  | .ok c =>
    ((c.left.map fun n => let k := kindOf n; s!"{name}\t{hexAt (4 * (n / 16))}\t{k.1}\tunknown\t\t{k.2}, no proof") ++
      if c.term then [] else [s!"{name}\t\tend\tunknown\t\tno proof that it ends"])

def lasts (bs : List SBlk) : List String :=
  (bs.flatMap fun b => (bare b.moves).filterMap fun m => match m with | .deal _ _ D _ _ => if D.gone then some (Aim.bare D.name) else none | _ => none).eraseDups

def lastS (bs : List SBlk) : String :=
  let l := lasts bs
  if l.isEmpty then "" else s!" or stops in {", ".intercalate l}, which does not return"

def tell (name : String) (l : OLifted) (args : List OutRow.Arg) (globs : List Nat) (edges : List Border.Edge) (odd : List Nat) (src : String) : String × List String :=
  let ended := (src.splitOn s!"theorem {name}.ended ").length == 2
  let made := certify l.o l.blocks args globs edges ended ((src.splitOn "A64Safe.fine_").length > 1)
  let astray := match made with
    | .ok c => c.astray
    | .error _ => []
  let loan := match made with
    | .ok c => c.loan
    | .error _ => []
  let far := ((odd ++ astray).eraseDups.map fun pc => s!"{name}\t{hexAt (4 * pc)}\tcrosses\tunknown\t\t{Border.oddText}") ++
    loan.map fun (pc, k, r) => s!"{name}\t{hexAt (4 * pc)}\tcrosses\tunknown\t\t{Border.lentText k r}"
  match made with
  | .error e => ("", far ++ rows name (.error e))
  | .ok c =>
    if !((c.term || ended) && c.left.isEmpty) then ("", far ++ rows name (.ok c)) else
    match text name args globs c src with
    | some t => (t, s!"{name}\t\twhole\topen\t{name}.settled\tevery run ends{lastS c.bs}, no division by 0, no smallest number divided by -1, every shift amount below its width, accesses to the own frame area stay inside and read only what was written, under the assumptions of the row outside, once Lean accepts the theorem{if c.tried then Excl.noted else ""}" :: (far ++ siteRows name c))
    | none => ("", [s!"{name}\t\tend\tunknown\t\tthe theorem about accesses has another shape"])

end A64Safe.All
