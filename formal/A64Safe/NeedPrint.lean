import A64Safe.NeedSign

set_option autoImplicit false
set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false

namespace A64Safe.Need

open A64 A64Run A64Run.Plan A64Run.OutPlan A64Run.Emit A64Run.Print A64Safe.OutRow

def tmS : Tm → String
  | .lit n => s!"(.lit {n})"
  | .arg i => s!"(.arg {i})"
  | .sarg i => s!"(.sarg {i})"
  | .gap i j => s!"(.gap {i} {j})"
  | .cell p off mw => s!"(.cell {p} {off} {mwS mw})"
  | .first p => s!"(.first {p})"
  | .add a b => s!"(.add {tmS a} {tmS b})"
  | .sub a b => s!"(.sub {tmS a} {tmS b})"
  | .mul a b => s!"(.mul {tmS a} {tmS b})"
  | .min a b => s!"(.min {tmS a} {tmS b})"
  | .max a b => s!"(.max {tmS a} {tmS b})"
  | .div a k => s!"(.div {tmS a} {k})"
  | .up a k => s!"(.up {tmS a} {k})"
  | .ite o x y a b => s!"(.ite {match o with | .eq => ".eq" | .le => ".le"} {tmS x} {tmS y} {tmS a} {tmS b})"

def baseS : Base → String
  | .arg i => s!".arg {i}"
  | .glob m => s!".glob {m}"
  | .at p off => s!".at {p} {off}"

def partS (s : Shape) (p : Part) (k : Nat) : String :=
  let z := match s.zeros.find? (·.1 == k) with | some (_, mw) => s!", zero := some {mwS mw}" | none => ""
  s!"\{ base := {baseS p.base}, rd := {tmS p.rd}, wr := {tmS p.wr}, off := {tmS p.off}, back := {tmS p.back}{z} }"

def retS : Ret → String
  | .any => ".any"
  | .num a b => s!".num {tmS a} {tmS b}"
  | .signed w b => s!".signed {wS w} {tmS b}"
  | .into p a b n => s!".into {p} {tmS a} {tmS b} {n}"

def condS : Cd → String
  | .rel o x y => s!"(.rel {match o with | .eq => ".eq" | .le => ".le"} {tmS x} {tmS y})"
  | .mod x k c => s!"(.mod {tmS x} {k} {c})"
  | _ => ".tt"

def condsS : List Cd → String
  | [] => ".tt"
  | c :: t => s!"(.and {condS c} {condsS t})"

def Plan.contractS (p : Plan) (name thm : String) : String :=
  s!"\{ name := \"{name}\"\n    args := {ls (fun (a : Arg) => wS a.wd) p.s.args}\n    parts := [{",\n      ".intercalate (p.parts.zipIdx.map fun (q, k) => partS p.s q k)}]\n    apart := {ls (fun (a, b) => s!"({a}, {b})") p.apart}\n    cond := {condsS p.cond}\n    ret := {retS p.ret}\n    basis := .proved \"{thm}\" }"

def boundN (bufs : List (String × String)) (k : Nat) (a : String) : String := withinTx bufs k a

structure Gen where
  w : Work
  h : Nat
  rds : List (String × String)
  wrs : List (String × String)
  invs : Nat → List String → String → String
  spot : Nat → Option Nat

structure Live where
  id : Nat
  hyp : String

def orAt (n k : Nat) : String :=
  match k with
  | 0 => "(Or.inl (by nd_leaf))"
  | k + 1 => s!"(Or.inr {orAt n k})"

def Gen.inside (g : Gen) (pc : Nat) : String :=
  match g.spot pc with
  | some k => s!"exact {orAt g.rds.length k}"
  | none => "nd_or"

def pullS (l : Pull) : String := s!"⟨{mwS l.mw}, {l.sg}, {wS l.wd}⟩"

structure St2 where
  ns : Names
  n : Nat
  M : String
  live : List Live
  ords : List (Nat × Nat) := []
  alt : List (String × String) := []

def St2.seen (st : St2) : Names := st.ns.map fun (i, v) => match st.alt.lookup v.text with
  | some t => (i, { v with text := t })
  | none => (i, v)

def Gen.loadTx (g : Gen) (st : St2) (pc : Nat) (l : Pull) (a : E) (w : Width) (ind : String) : String × String × St2 :=
  let (ns', v) := newVar st.ns st.n w
  let at_ := tx st.ns .x a
  let stmt := s!"{withinTx g.rds l.mw.bytes at_} ∧ (∀ {v} : {tyOf w}, A64Safe.Need.Got (w := {wS w}) {st.M} {pullS l} {at_} {v} →\n  "
  let ord := (st.ords.lookup pc).getD 0
  let key := 4 * pc + min ord 3
  let i := s!"{st.n}"
  let fit := if l.sg then "" else s!"{ind}have hf{i} : {v}.toNat < {2 ^ (8 * l.mw.bytes)} := A64Safe.Need.got_fits hg{i} rfl\n"
  let steady (id : Nat) : Bool :=
    let c := g.w.cells.toArray[id]!
    c.kind == 2 || g.w.lk.loads.any fun (k', _, _, _, same) => k' == key && same
  let hit := if l.sg then [] else st.live.filter fun c => (g.w.lk.hits.any fun (h, k', id) => h == g.h && k' == key && id == c.id) && steady c.id
  let use := String.join <| hit.map fun c =>
      let i := if hit.length == 1 then i else s!"{i}_{c.id}"
      let hg := s!"hg{st.n}"
      let k := g.w.cells.toArray[c.id]!
      match k.kind with
      | 0 => s!"{ind}have hs{i} : {k.val} = {v} := (A64Safe.Need.got_ptr {hg} ({c.hyp} (by nd_leaf)) (by nd_leaf)).symm\n"
      | 1 => s!"{ind}have hs{i} : {v}.toNat = {k.val} := A64Safe.Need.got_num {hg} ({c.hyp} (by nd_leaf)) (by nd_leaf) (by decide)\n"
      | _ => s!"{ind}have hs{i} : ({tx st.seen .x a} - {g.w.p.base k.part}).toNat = {k.mw.bytes} * z{k.part} → {v}.toNat = 0 := fun h => A64Safe.Need.got_zero {hg} ({c.hyp} (by nd_leaf)) (A64Safe.Need.eq_of_off h) (by decide)\n"
  let script := s!"{ind}refine ⟨by {g.inside pc}, ?_⟩\n{ind}intro {v} hg{i}\n{fit}{use}"
  (stmt, script, { st with ns := ns', n := st.n + 1, ords := (pc, ord + 1) :: st.ords.filter (·.1 != pc) })

def rhsIntro (v : String) (n : Nat) : Rhs → String
  | .val _ => s!"intro {v} hv{n}"
  | .sel _ _ _ => s!"intro {v} hv{n} hw{n}'"

def maskFact (ns : Names) (v : String) (n : Nat) (w : Width) (ind : String) : Rhs → String
  | .val (.bin .and a (.lit c)) =>
    let k := Nat.log2 (c + 1)
    if 2 ^ k == c + 1 && k < w.bits then s!"{ind}have hm{n} := A64Safe.Need.and_mask {k} hv{n} (by decide)\n" else s!"{ind}have hm{n} := A64Safe.Need.and_low hv{n}\n"
  | .val (.bin .and _ _) => s!"{ind}have hm{n} := A64Safe.Need.and_low hv{n}\n"
  | _ => ""

def Gen.retTx (g : Gen) (st : St2) (e : E) : String :=
  let r := match g.w.p.l.o.u.sig.ret with | .w => s!"({tx st.ns .w e}.setWidth 64)" | .x => tx st.ns .x e
  let t (u : Tm) : String := (shape g.w.p g.w.gs u).2
  match g.w.p.ret with
  | .any => "True"
  | .num a b => s!"({t a} ≤ {r}.toNat ∧ {r}.toNat ≤ {t b})"
  | .signed w b => s!"({r}.toNat ≤ {t b} ∨ {2 ^ (w.bits - 1)} ≤ {r}.toNat)"
  | .into p a b null => s!"(({null} = true ∧ {r} = 0#64) ∨ ({t a} ≤ ({r} - {g.w.p.base p}).toNat ∧ ({r} - {g.w.p.base p}).toNat ≤ {t b}))"

def Gen.retPf (g : Gen) (ind : String) : String :=
  match g.w.p.ret with
  | .any => s!"{ind}exact True.intro\n"
  | .num _ _ => s!"{ind}exact ⟨by nd_leaf, by nd_leaf⟩\n"
  | .signed _ _ => s!"{ind}first\n{ind}  | exact Or.inl (by nd_leaf)\n{ind}  | exact Or.inr (by nd_leaf)\n{ind}  | nd_leaf\n"
  | .into _ _ _ true => s!"{ind}first\n{ind}  | exact Or.inl ⟨rfl, by nd_leaf⟩\n{ind}  | exact Or.inr ⟨by nd_leaf, by nd_leaf⟩\n{ind}  | (simp only [true_and]; nd_leaf)\n"
  | .into _ _ _ false => s!"{ind}exact Or.inr ⟨by nd_leaf, by nd_leaf⟩\n"

def tuple (l : List String) : String := if l.isEmpty then "True.intro" else "⟨" ++ String.join (l.map (· ++ ", ")) ++ "True.intro⟩"

def Gen.body (g : Gen) (st : St2) (ind : String) : Prog → String × String
  | .ret e => (g.retTx st e, g.retPf ind)
  | .bind w r k =>
    let (ns', v) := newVar st.ns st.n w
    let (s, t) := g.body { st with ns := ns', n := st.n + 1 } ind k
    (s!"∀ {v} : {tyOf w}, {rhsTx st.ns w v r}{s}", s!"{ind}{rhsIntro v st.n r}\n{maskFact st.ns v st.n w ind r}{t}")
  | .ite c a b =>
    let (s1, t1) := g.body st (ind ++ "  ") a
    let (s2, t2) := g.body st (ind ++ "  ") b
    let q := cndTx st.ns c
    let i := ind.length
    (s!"(({q} → {s1}) ∧\n  (¬ ({q}) → {s2}))", s!"{ind}refine ⟨fun hi{i} => ?_, fun hi{i} => ?_⟩\n{ind}·\n{t1}{ind}·\n{t2}")
  | .jump h as =>
    let xs := as.map fun (w, e) => tx st.ns w e
    let nf := if h == 0 then 0 else g.w.st.facts[h]!.length
    let ny := if h == 0 then 0 else (g.w.symAll h).length
    let cs := g.w.alive[h]!.map fun id => match st.live.find? (·.id == id) with | some c => c.hyp | none => "(by nd_leaf)"
    (g.invs h xs st.M, s!"{ind}exact {tuple (List.replicate ny "by nd_sym" ++ List.replicate nf "by nd_leaf" ++ cs)}\n")
  | .callT w _ _ k =>
    let (ns', v) := newVar st.ns st.n w
    let (s, t) := g.body { st with ns := ns', n := st.n + 1 } ind k
    (s!"∀ {v} : {tyOf w}, {s}", s!"{ind}intro {v}\n{t}")
  | .callP w c as k =>
    if c < outBase then
      let (ns', v) := newVar st.ns st.n w
      let (s, t) := g.body { st with ns := ns', n := st.n + 1 } ind k
      (s!"∀ {v} : {tyOf w}, {s}", s!"{ind}intro {v}\n{t}")
    else match as with
      | [(_, a), (_, .lit pc)] =>
        let (a1, a2, st') := g.loadTx st pc (pullOf w (c - outBase)) a w ind
        let (s, t) := g.body st' ind k
        (a1 ++ s ++ ")", a2 ++ t)
      | _ => ("False", s!"{ind}skip\n")
  | .load w _ k =>
    let (ns', v) := newVar st.ns st.n w
    let (s, t) := g.body { st with ns := ns', n := st.n + 1 } ind k
    (s!"∀ {v} : {tyOf w}, {s}", s!"{ind}intro {v}\n{t}")
  | .store _ _ _ _ k => g.body st ind k
  | .loadN h _ k =>
    let (ns', v) := newVar st.ns st.n .w
    let (s, t) := g.body { st with ns := ns', n := st.n + 1 } ind k
    (s!"∀ {v} : {tyOf .w}, {v}.toNat < {2 ^ (8 * nBytes h)} → {s}", s!"{ind}intro {v} hf{st.n}\n{t}")
  | .storeN _ _ _ _ k => g.body st ind k

def zxTx (ns : Names) (w : Width) (e : E) : String :=
  match w with
  | .w => s!"({tx ns .w e}.setWidth 64)"
  | .x => tx ns .x e

def Gen.moves (g : Gen) (st : St2) (ind : String) (p : Prog) : List Move → String × String
  | [] => g.body st ind p
  | .bind w r :: u =>
    let (ns', v) := newVar st.ns st.n w
    let (s, t) := g.moves { st with ns := ns', n := st.n + 1 } ind p u
    (s!"∀ {v} : {tyOf w}, {rhsTx st.ns w v r}{s}", s!"{ind}{rhsIntro v st.n r}\n{maskFact st.ns v st.n w ind r}{t}")
  | .load pc l a :: u =>
    let (a1, a2, st') := g.loadTx st pc l a l.wd ind
    let (s, t) := g.moves st' ind p u
    (a1 ++ s ++ ")", a2 ++ t)
  | .store pc mw a w v :: u =>
    let at_ := tx st.ns .x a
    let i := st.M.length + st.n * 10 + u.length
    let M' := s!"M{i}"
    let ahead := (jumpEs p).flatMap fun j => g.w.alive[j.1]!
    let here := g.w.lk.hits.toList.filterMap fun (h, _, id) => if h == g.h then some id else none
    let kept := st.live.filter fun c => (ahead.contains c.id || here.contains c.id) && !g.w.lk.kills.any fun (pc', id) => pc' == pc && id == c.id
    let keep := kept.map fun c =>
      let k := g.w.cells.toArray[c.id]!
      let nm := s!"c{c.id}_{i}"
      let how := if k.kind == 1 then s!"A64Safe.Need.num_keep ({c.hyp} h) (by show {k.mw.bytes} ≤ _; nd_leaf) (by nd_leaf)" else s!"A64Safe.Need.cell_keep ({c.hyp} h) (by decide) (by nd_leaf) (by nd_leaf)"
      s!"{ind}have {nm} : {k.need} → {k.body M'} := fun h => by\n{ind}  rw [hM{i}]\n{ind}  exact {how}\n"
    let st' := { st with M := M', live := kept.map fun c => ⟨c.id, s!"c{c.id}_{i}"⟩ }
    let (s, t) := g.moves st' ind p u
    (s!"{withinTx g.wrs mw.bytes at_} ∧ (∀ {M'} : Mem, {M'} = A64Run.wr {st.M} {at_} {mw.bytes} {zxTx st.ns w v} →\n  {s})",
      s!"{ind}refine ⟨by {g.inside pc}, ?_⟩\n{ind}intro {M'} hM{i}\n{String.join keep}{t}")
  | .fop w _ _ :: u =>
    let (ns', v) := newVar st.ns st.n w
    let (s, t) := g.moves { st with ns := ns', n := st.n + 1 } ind p u
    (s!"∀ {v} : {tyOf w}, {s}", s!"{ind}intro {v}\n{t}")
  | _ :: _ => ("False", s!"{ind}skip\n")

structure Out where
  text : String
  thm : String

def Work.src (w : Work) (f0 : String) (sg : List (Option Tm) := []) : String × String := Id.run do
  let p := w.p
  let f := f0
  let u := p.l.o.u
  let args := p.s.args.zipIdx
  let ng := p.s.globs.length
  let hasGlob := ng > 0
  let kids := p.s.kids
  let parts := p.parts.zipIdx
  let odd := (w.ps.zipIdx.filter fun (t, _) => t.startEq != "").map (·.2)
  let nn := p.s.nums.size
  let zs := p.s.zeros.toList
  let ty (a : Arg) : String := tyOf a.wd
  let vars : List (String × String) :=
    (args.map fun (a, i) => (s!"a{i}", ty a)) ++ ((List.range ng).map fun m => (s!"g{m}", "BitVec 64")) ++
    (kids.map fun (k, _, _) => (s!"p{k}", "BitVec 64")) ++ (odd.map fun k => (s!"q{k}", "BitVec 64")) ++
    ((List.range nn).map fun j => (s!"n{j}", "Nat")) ++ (zs.map fun (q, _) => (s!"z{q}", "Nat")) ++ (w.gs.zipIdx.map fun (_, j) => (s!"e{j}", "Nat"))
  let binds := String.join (vars.map fun (n, t) => s!" ({n} : {t})")
  let binds' := String.join (vars.map fun (n, t) => s!" \{{n} : {t}}")
  let apps := String.join (vars.map fun (n, _) => s!" {n}")
  let given := String.join (vars.map fun (n, _) => s!" ({n} := {n})")
  let pt (k : Nat) : PartTx := w.ps.toArray[k]!
  let hyps : List (String × String × String) :=
    (odd.map fun k => (s!"hq{k}", s!"q{k} = {(pt k).startEq}", "rfl")) ++
    (parts.map fun (_, k) => (s!"hr{k}", s!"{(pt k).start}.toNat + {(pt k).rd} < 2 ^ 64", s!"r{k}.1")) ++
    ((parts.filter fun (_, k) => (pt k).wr != "0").map fun (_, k) => (s!"hw{k}", s!"{(pt k).start}.toNat + {(pt k).wr} < 2 ^ 64", s!"r{k}.2")) ++
    (w.gs.zipIdx.map fun (g, j) => (s!"he{j}", g.facts, g.why)) ++
    ((List.range nn).map fun j => let (q, off, mw) := p.s.nums[j]!; (s!"hn{j}", s!"n{j} < {2 ^ (8 * mw.bytes)}", s!"A64Safe.Need.cellN_lt M {mwS mw} {offTx (p.base q) off}")) ++
    (p.apart.zipIdx.map fun ((i, j), x) => (s!"ha{x}", s!"{(pt i).start}.toNat + {(pt i).wr} ≤ {(pt j).start}.toNat ∨ {(pt j).start}.toNat + {(pt j).rd} ≤ {(pt i).start}.toNat",
      s!"hA.{String.join (List.replicate x "2.")}1")) ++
    (p.cond.zipIdx.map fun (c, j) => (s!"hc{j}", condTx (fun t => (shape p w.gs t).2) c, s!"hC.{String.join (List.replicate j "2.")}1"))
  let hypH := String.join (hyps.map fun (n, t, _) => s!" ({n} : {t})")
  let hypA := String.join (hyps.map fun (n, _, _) => s!" {n}")
  let hs := List.range p.l.blocks.length
  let names (h : Nat) : List String :=
    if h == 0 then (args.map fun (_, j) => s!"y{j}") ++ ((List.range ng).map fun m => s!"yg{m}") else (p.l.names.toArray[h]!)
  let wids (h : Nat) : List Width := if h == 0 then u.sig.args ++ List.replicate ng .x else (u.heads.toArray[h]!).params
  let keyN (j : Nat) : String := w.names.toArray[j]?.getD "0"
  let startN (b : Nat) : String := match (List.range p.s.parts.size).find? fun k => p.s.pid k == b with
    | some k => if isLit0 ((p.parts.toArray[k]?.getD { base := .arg 0 }).back) then p.base k else (pt k).start
    | none => "0#64"
  let atomT (ps : Array String) : OutRow.Atom → String
    | .par i => s!"{ps[i]!}.toNat"
    | .off i b k => if k == 0 then s!"({ps[i]!} - {startN b}).toNat" else s!"({ps[i]!} + {k}#64 - {startN b}).toNat"
    | .neg i => s!"(0#64 - {ps[i]!}).toNat"
    | .low i => s!"({ps[i]!}.setWidth 32).toNat"
    | .arg j => keyN j
  let linT (ps : Array String) (l : Lin) : String :=
    let ts := l.ts.map fun (k, a) => if k == 1 then atomT ps a else s!"{k} * {atomT ps a}"
    " + ".intercalate (ts ++ (if l.c != 0 || ts.isEmpty then [toString l.c] else []))
  let factT (ps : Array String) : Fact → String
    | .eq l r => s!"{linT ps l} = {linT ps r}"
    | .le l r => s!"{linT ps l} ≤ {linT ps r}"
    | .mod l k c => s!"({linT ps l}) % {k} = {c}"
    | .null l r k => s!"({linT ps l} = 0 ∨ {linT ps r} = {k})"
  let ns0 : Names := (args.map fun (a, i) => (i, ⟨s!"a{i}", a.wd, 2⟩)) ++ (List.range ng).map fun m => (args.length + m, ⟨s!"g{m}", .x, 2⟩)
  let cellT (h : Nat) (M : String) : List String := w.alive[h]!.map fun id => let c := w.cells.toArray[id]!; s!"({c.need} → {c.body M})"
  let invT (h : Nat) (ps : List String) (M : String) : String :=
    let fs := if h == 0 then (ps.zip ((args.map fun (_, j) => s!"a{j}") ++ (List.range ng).map fun m => s!"g{m}")).map fun (y, x) => s!"{y} = {x}"
      else (w.symAll h).map (fun (i, k, e) => s!"{tx ns0 k e} = {ps.toArray[i]!}") ++ w.st.facts[h]!.map (factT ps.toArray)
    " ∧ ".intercalate (fs ++ cellT h M ++ ["True"])
  let rds := parts.map fun (_, k) => ((pt k).start, (pt k).rd)
  let wrs := parts.map fun (_, k) => ((pt k).start, (pt k).wr)
  let pat (h : Nat) : String := "[" ++ ", ".intercalate ((names h).zip (wids h) |>.map fun (y, w) => s!"{wS w} {y}") ++ "]"
  let globFields := if hasGlob then s!"\n  globs := {ls toString p.s.globs}\n  gmap := {ls (fun (k, m, off) => s!"({k}, {m}, {off})") p.l.o.gmap}" else ""
  let mut out := s!"def {f}.fn : OFn where\n  js := {ls toString p.l.o.js}\n  room := {p.l.o.room}{globFields}\n  u := \{\n    code := {wrapWords (u.code.map srcSlot)}\n    sig := {srcSig u.sig}\n    lo := {u.lo}\n    size := {u.size}\n    heads := [\n      {",\n      ".intercalate (u.heads.map srcHead)}]\n    callees := []\n    data := {ls (fun v => s!"0x{hex16 v}#64") u.data} }\n\n"
  out := out ++ s!"def {f}.blocks : List Blk :=\n  [{",\n   ".intercalate (p.l.blocks.map blkS)}]\n\n"
  out := out ++ s!"theorem {f}.checked : {f}.fn.{if hasGlob then "checkG" else "check"} {f}.blocks = true := by kernel_rfl\n\n"
  out := out ++ s!"def {f}.contract : A64Safe.Need.Contract :=\n  {p.contractS f0 (f ++ ".need")}\n\n"
  let bufT (l : List (String × String)) : String := ls (fun (q : String × String) => s!"({q.1}, {q.2})") l
  out := out ++ s!"def {f}.inv{binds} (M : Mem) : Nat → List Val → Prop\n"
  for h in hs do out := out ++ s!"  | {h}, {pat h} => {invT h (names h) "M"}\n"
  out := out ++ "  | _, _ => False\n\n"
  for h in hs do
    let ps := names h
    let ns : Names := (ps.zip (wids h)).zipIdx.map fun ((y, w), i) => (i, ⟨y, w, 2⟩)
    let b := p.l.blocks.toArray[h]!
    let spot (pc : Nat) : Option Nat := match (w.lk.spots.toList.filter (·.1 == pc)) with | [(_, k)] => some k | _ => none
    let g : Gen := ⟨w, h, rds, wrs, invT, spot⟩
    let sy := if h == 0 then [] else w.symAll h
    let live : List Live := w.alive[h]!.map fun id => ⟨id, s!"c{id}"⟩
    let (stmt, script) := g.moves ⟨ns, ps.length, "M", live, [], sy.map fun (i, k, e) => (ps.toArray[i]!, tx ns0 k e)⟩ "  " b.body b.moves
    let nf := if h == 0 then ps.length else w.st.facts[h]!.length
    let hn := String.join (sy.map fun (i, _, _) => s!"y{i}, ") ++ String.join ((List.range nf).map fun i => s!"h{i}, ") ++ String.join (live.map fun c => c.hyp ++ ", ")
    let offs := if h == 0 then "" else String.join ((w.st.atoms[h]!).toList.filterMap fun a => match a with
      | .off i b _ => if (w.sym h i).isSome then none else some s!"  obtain ⟨o{i}, ho{i}⟩ := A64Safe.off_of {ps.toArray[i]!} {startN b}\n"
      | _ => none)
    let hbs := String.join (((names h).zip (wids h)).map fun (y, w) => s!" \{{y} : {tyOf w}}")
    out := out ++ s!"theorem {f}.vc{h}{binds'}{hypH}{hbs} \{M : Mem} (h : {invT h ps "M"}) :\n  {stmt} := by\n  obtain {if hn == "" then "_" else s!"⟨{hn}_⟩"} := h\n{String.join (sy.map fun (i, _, _) => s!"  subst y{i}\n")}{offs}{script}\n"
  let retQ := match p.ret with
    | .any => "fun _ _ => True"
    | _ => "fun r _ => " ++ (let g : Gen := ⟨w, 0, rds, wrs, invT, fun _ => none⟩
        (match p.ret with
          | .num a b => s!"({(shape p w.gs a).2} ≤ r.toNat ∧ r.toNat ≤ {(shape p w.gs b).2})"
          | .signed w' b => s!"(r.toNat ≤ {(shape p w.gs b).2} ∨ {2 ^ (w'.bits - 1)} ≤ r.toNat)"
          | .into q a b null => s!"(({null} = true ∧ r = 0#64) ∨ ({(shape p w.gs a).2} ≤ (r - {p.base q}).toNat ∧ (r - {p.base q}).toNat ≤ {(shape p w.gs b).2}))"
          | .any => "True"))
  out := out ++ s!"theorem {f}.stays{binds}{hypH} : ∀ h as M, {f}.inv{apps} M h as → A64Safe.Need.BlkN {bufT rds} {bufT wrs} (fun h as M => {f}.inv{apps} M h as) ({retQ}) {wS u.sig.ret} (blockAt {f}.blocks h) as M := by\n  intro h as M hi\n  unfold {f}.inv at hi\n  split at hi\n"
  for h in hs do
    let ps := names h
    out := out ++ s!"  · {if ps.isEmpty then "" else s!"rename_i{String.join (ps.map fun y => " " ++ y)}\n    "}kernel_exact {f}.vc{h}{given}{String.join (ps.map fun y => s!" ({y} := {y})")} (M := M){hypA} hi\n"
  out := out ++ "  · exact hi.elim\n\n"
  let argB := String.join (args.map fun (a, i) => s!" (a{i} : {ty a})") ++ String.join ((List.range ng).map fun m => s!" (g{m} : BitVec 64)")
  let vs := "[" ++ ", ".intercalate (args.map fun (a, j) => s!"{wS a.wd} a{j}") ++ "]"
  let gl := ls (fun m => s!"g{m}") (List.range ng)
  let gmapHyp := if hasGlob then s!" (hgmap : GMapOk {f}.fn {gl} data)" else ""
  let fine := if hasGlob then s!"A64Safe.FineG {f}.fn {f}.blocks s {vs} {gl} M k []" else s!"A64Safe.Fine {f}.fn {f}.blocks s {vs} M k []"
  let np := p.parts.length
  let bsN := (List.range np).map fun k => s!"p{k}"
  let zsN := (List.range np).map fun k => s!"z{k}"
  let gone := parts.filterMap fun (q, k) => match q.base with
    | .arg i => some (k, s!"a{i}")
    | .glob m => some (k, s!"g{m}")
    | _ => none
  let psT := ls (fun (k : Nat) => p.base k) (List.range np)
  let inst : List String :=
    (args.map fun (_, i) => s!"a{i}") ++ ((List.range ng).map fun m => s!"g{m}") ++ (kids.map fun (k, _, _) => s!"p{k}") ++
    (odd.map fun k => s!"({(pt k).startRaw})") ++ (p.s.nums.toList.map fun (q, off, mw) => s!"({rawTm p (.cell q off mw)})") ++
    (zs.map fun (q, _) => s!"z{q}") ++ w.gs.map fun g => s!"({g.raw})"
  let instT := String.join (inst.map (" " ++ ·))
  let hypI := String.join (hyps.map fun (n, _, y) => if n.startsWith "he" || n.startsWith "hq" then s!" (by exact ({y}))" else s!" (by kernel_exact ({y}))")
  let cellI := w.alive[0]!.map fun id =>
    let c := w.cells.toArray[id]!
    match c.kind with
    | 0 => s!"by kernel_exact b{(kids.toArray[id]?.map (·.1)).getD 0}, "
    | 1 => s!"fun h => A64Safe.Need.num_part (M := M) (b := {p.base c.part}) (off := {(p.s.nums[id - kids.length]!).2.1}) (n := {(pt c.part).rdRaw}) (by kernel_exact m{c.part}.1) {mwS c.mw} (by kernel_exact h) (by decide), "
    | _ => s!"by kernel_exact t{c.part}, "
  let init := "⟨" ++ String.join (List.replicate (args.length + ng) "rfl, ") ++ String.join cellI ++ "True.intro⟩"
  let psL := ls id bsN
  let zsL := ls id zsN
  let ctx := s!"⟨{vs}, {psL}, {zsL}, {gl}, M⟩"
  let binPZ := String.join (bsN.map fun b => s!" ({b} : BitVec 64)") ++ String.join (zsN.map fun z => s!" ({z} : Nat)")
  out := out ++ s!"theorem {f}.model{argB} (M : Mem){binPZ}\n    (hH : {f}.contract.HoldsAt {ctx}) (ans : List Answer) (k : Nat) :\n    A64Safe.Need.Model {f}.contract {f}.fn {f}.blocks {ctx} ans k := by\n"
  for (k, a) in gone do
    out := out ++ s!"  have b{k} : {a} = p{k} := by kernel_exact (hH.1.{String.join (List.replicate k "2.")}1.1).symm\n  subst b{k}\n"
  for (_, k) in parts do
    let at_ := s!"hH.1.{String.join (List.replicate k "2.")}1"
    if !gone.any (·.1 == k) then out := out ++ s!"  have b{k} := {at_}.1\n"
    out := out ++ s!"  have r{k} := {at_}.2.1\n  have t{k} := {at_}.2.2.1\n  have m{k} := {at_}.2.2.2\n"
  out := out ++ s!"  have hA := hH.2.1\n  have hC := hH.2.2.1\n"
  out := out ++ s!"  kernel_exact A64Safe.Need.model_of (c := {f}.contract) (o := {f}.fn) (bs := {f}.blocks) (x := ⟨{vs}, {psT}, {zsL}, {gl}, M⟩)\n    (I := fun h' as' M' => {f}.inv{instT} M' h' as')\n    (by kernel_exact {f}.stays{instT}{hypI})\n    (show {f}.inv{instT} M 0 _ from {init}) (by kernel_exact hH) ans k\n\n"
  let core := if hasGlob then "need_globs" else "need_plain"
  let place := if hasGlob then "⟨data, hl, hd, hgmap⟩" else "⟨data, hl, hd⟩"
  let argA := String.join (args.map fun (_, i) => s!" a{i}") ++ String.join ((List.range ng).map fun m => s!" g{m}")
  let pzA := String.join ((bsN ++ zsN).map (" " ++ ·))
  out := out ++ s!"theorem {f}.need (img : Mem) (base : BitVec 64) (callee : Nat → BitVec 64) (data : Nat → BitVec 64)\n    (hl : Placed img base {f}.fn.u.code callee data) (hd : Holds img {f}.fn.u.data data) (s : State) (hp : Pre img base {u.sig.depth} s){argB}\n    (ha : ArgsAt s {vs} {ls toString u.sig.locs}){gmapHyp} (M : Mem) (hM : Lends img {u.sig.depth} s M)\n    (hN : {f}.contract.Holds {vs} {gl} M) (k : Nat) :\n    {fine} ∧ A64Safe.Need.Meets {f}.contract {f}.fn {f}.blocks {vs} {gl} M k := by\n"
  out := out ++ s!"  obtain ⟨{String.join (bsN.map (· ++ ", "))}{String.join (zsN.map (· ++ ", "))}hH⟩ := hN\n"
  out := out ++ s!"  kernel_exact A64Safe.Need.{core} (c := {f}.contract) (ps := {psL}) (zs := {zsL})\n    {f}.checked (by kernel_rfl) (by kernel_rfl) {place} hp rfl ha hM\n    ({f}.model{argA} M{pzA} (by kernel_exact hH)) (by kernel_exact hH) k\n\n"
  out := out ++ s!"#print axioms {f}.need\n\n"
  let gs2 := (sg.zip p.parts).foldl (fun gs (t, _) => match t with | some t => (shape p gs t).1 | none => gs) w.gs
  let old (n : String) : Bool := !(n.startsWith "q") && !(n.startsWith "e")
  let keepV := (vars.zip inst).filter fun (v, _) => old v.1
  let eV := gs2.zipIdx.map fun (g, j) => ((s!"e{j}", "Nat"), s!"({g.raw})")
  let vars2 := keepV ++ eV
  let hyps2 : List (String × String × String) := (gs2.zipIdx.map fun (g, j) => (s!"he{j}", g.facts, g.why)) ++ hyps.filter fun (n, _, _) => n.startsWith "hn"
  let part2 := (sg.zip p.parts).filterMap fun (t, q) => t.map fun t =>
    let x (u : Tm) : String := (shape p gs2 u).2
    s!"({x q.back} = 0 ∧ {x q.off} + {x q.rd} ≤ {x t} ∧ {x q.off} + {x q.wr} ≤ {x t})"
  let sgS := "[" ++ ", ".intercalate (sg.map fun t => match t with | some t => s!"some {tmS t}" | none => "none") ++ "]"
  let mut sig := s!"def {f}.signed : A64Safe.Need.Contract := {f}.contract.wide {sgS}\n\n"
  sig := sig ++ s!"theorem {f}.size{String.join (vars2.map fun ((n, t), _) => s!" ({n} : {t})")}{String.join (hyps2.map fun (n, t, _) => s!" ({n} : {t})")} :\n    {" ∧ ".intercalate (part2 ++ ["True"])} :=\n  {tuple (part2.map fun _ => "⟨by nd_leaf, by nd_leaf, by nd_leaf⟩")}\n\n"
  sig := sig ++ s!"theorem {f}.agrees{argB} (M : Mem){binPZ}\n    (hH : {f}.signed.HoldsAt {ctx}) : {f}.contract.HoldsAt {ctx} := by\n"
  for (k, a) in gone do
    sig := sig ++ s!"  have b{k} : {a} = p{k} := by kernel_exact (hH.1.{String.join (List.replicate k "2.")}1.1).symm\n  subst b{k}\n"
  sig := sig ++ s!"  exact A64Safe.Need.holds_of_wide (c := {f}.contract) (sg := {sgS})\n    (by kernel_exact {f}.size{String.join (vars2.map fun (_, t) => " " ++ t)}{String.join (hyps2.map fun (n, _, y) => if n.startsWith "he" then s!" (by exact ({y}))" else s!" (by kernel_exact ({y}))")}) hH\n\n"
  let exI := (bsN ++ zsN).foldr (fun n t => s!"(Exists.intro {n} {t})") s!"({f}.agrees{argA} M{pzA} (by kernel_exact hH))"
  sig := sig ++ s!"theorem {f}.rooted (img : Mem) (base : BitVec 64) (callee : Nat → BitVec 64) (data : Nat → BitVec 64)\n    (hl : Placed img base {f}.fn.u.code callee data) (hd : Holds img {f}.fn.u.data data) (s : State) (hp : Pre img base {u.sig.depth} s){argB}\n    (ha : ArgsAt s {vs} {ls toString u.sig.locs}){gmapHyp} (M : Mem) (hM : Lends img {u.sig.depth} s M)\n    (hN : {f}.signed.Holds {vs} {gl} M) (k : Nat) :\n    {fine} ∧ A64Safe.Need.Meets {f}.contract {f}.fn {f}.blocks {vs} {gl} M k := by\n"
  sig := sig ++ s!"  obtain ⟨{String.join (bsN.map (· ++ ", "))}{String.join (zsN.map (· ++ ", "))}hH⟩ := hN\n"
  sig := sig ++ s!"  exact {f}.need img base callee data hl hd s hp{argA} ha{if hasGlob then " hgmap" else ""} M hM {exI} k\n\n#print axioms {f}.rooted\n\n"
  return (out, sig)

def header : String :=
  "import A64Safe.NeedSig\nimport A64Safe.OutHit\n\nset_option autoImplicit false\nset_option linter.unusedVariables false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 1000000\n\nopen A64 A64Run\n\n"

end A64Safe.Need
