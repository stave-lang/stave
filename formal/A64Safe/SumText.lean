import A64Safe.SumFind
import A64Safe.SumKept
import A64Safe.OutRow

set_option autoImplicit false
set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false

namespace A64Safe.OutRow

open A64 A64Run A64Run.Plan A64Run.OutPlan A64Run.Emit A64Run.Print

def noteS : Note → String
  | .div w b => s!"(.div {wS w} {eS b})"
  | .sdiv w a b => s!"(.sdiv {wS w} {eS a} {eS b})"
  | .shift w b => s!"(.shift {wS w} {eS b})"
  | c => s!"({(repr c).pretty})"

def beatS : Beat → String
  | .move m => s!".move ({moveS m})"
  | .note pc c => s!".note {pc} {noteS c}"

def questS (i : String) : Q → String
  | .ret e => s!".ret {eS e}"
  | .bind w r k => s!".bind {wS w} {rhsS r} <|\n{i}{questS i k}"
  | .ite c t f => s!".ite {cndS c}\n{i}  ({questS (i ++ "   ") t})\n{i}  ({questS (i ++ "   ") f})"
  | .jump h as => s!".jump {h} {argsS as}"
  | .callT w g as k => s!".callT {wS w} {g} {argsS as} <|\n{i}{questS i k}"
  | .callP pc w g as k => s!".callP {pc} {wS w} {if g < outBase then toString g else s!"(outBase + {g - outBase})"} {argsS as} <|\n{i}{questS i k}"
  | .load pc w n o k => s!".load {pc} {wS w} {n} {eS o} <|\n{i}{questS i k}"
  | .store pc w n o v k => s!".store {pc} {wS w} {n} {eS o} {eS v} <|\n{i}{questS i k}"
  | .loadN pc h n o k => s!".loadN {pc} {h} {n} {eS o} <|\n{i}{questS i k}"
  | .storeN pc h n o v k => s!".storeN {pc} {h} {n} {eS o} {eS v} <|\n{i}{questS i k}"
  | .note pc c k => s!".note {pc} {noteS c} <|\n{i}{questS i k}"

def sblkS (b : SBlk) : String :=
  let ms := if b.moves.isEmpty then "[]" else "[\n      " ++ ",\n      ".intercalate (b.moves.map beatS) ++ "]"
  s!"⟨{ms},\n    {questS "    " b.body}⟩"

structure Sx where
  t : Tx
  spans : Nat → List String → List (String × String)
  rank : Nat → List String → List String
  now : List String

def noteTx (ns : Names) : Note → String
  | .div w b => s!"¬ {tx ns w b}.toNat = 0"
  | .sdiv w a b => s!"¬ ({tx ns w a}.toNat = {2 ^ (w.bits - 1)} ∧ {tx ns w b}.toNat = {2 ^ w.bits - 1})"
  | .shift w b => s!"{tx ns w b}.toNat < {w.bits}"
  | .cross o lo hi => s!"{lo} ≤ {tx ns .x o}.toNat ∧ {tx ns .x o}.toNat < {hi}"
  | _ => "False"

def inTx (x : String) : List (String × String) → String
  | [] => "False"
  | (a, b) :: t => s!"(({a} ≤ {x} ∧ {x} < {b}) ∨ {inTx x t})"

def covTx (lo hi : String) (w : List (String × String)) : String := s!"(∀ x : Nat, {lo} ≤ x → x < {hi} → {inTx "x" w})"

def lexTx : List String → List String → String
  | a :: s, b :: t => s!"({a} < {b} ∨ ({a} = {b} ∧ {lexTx s t}))"
  | _, _ => "False"

structure Held where
  w : Width
  l : Pull
  e : E
  a : String
  n : String

def sameTx (c : List Held) (w : Width) (l : Pull) (e : E) (a n : String) : String :=
  match c.find? fun c => c.w == w && c.l == l && c.e == e with
  | some c => s!"({c.a} = {a} → {c.n} = {n}) → "
  | none => ""

def questTx (t : Sx) (ns : Names) (c : List Held) (n : Nat) (w : List (String × String)) : Q → String
  | .ret _ => "True"
  | .bind wd r k =>
    let (ns', v) := newVar ns n wd
    s!"∀ {v} : {tyOf wd}, {rhsTx ns wd v r}{questTx t ns' c (n + 1) w k}"
  | .ite d a b => s!"(({cndTx ns d} → {questTx t ns c n w a}) ∧\n  (¬ ({cndTx ns d}) → {questTx t ns c n w b}))"
  | .jump h as =>
    let l := as.map fun (w, e) => tx ns w e
    let dry := (t.spans h l).map fun (a, b) => covTx a b w ++ " ∧ "
    s!"({t.t.invs h l}) ∧ ({String.join dry}True) ∧ {lexTx (t.rank h l) t.now}"
  | .callT wd _ _ k =>
    let (ns', v) := newVar ns n wd
    s!"∀ {v} : {tyOf wd}, {questTx t ns' c (n + 1) w k}"
  | .callP _ wd g as k =>
    let (ns', v) := newVar ns n wd
    if g < outBase then "False"
    else match as with
      | (.x, a) :: _ =>
        let l := pullOf wd (g - outBase)
        let at_ := tx ns .x a
        let num := s!"{v}.toNat"
        pullTx t.t ns l a v wd (sameTx c wd l a at_ num ++ questTx t ns' (⟨wd, l, a, at_, num⟩ :: c) (n + 1) w k)
      | _ => "False"
  | .load _ wd _ o k =>
    let (ns', v) := newVar ns n wd
    let a := tx ns .x o ++ ".toNat"
    s!"{a} + {widthBytes wd} ≤ {2 ^ 64} ∧ {covTx a s!"{a} + {widthBytes wd}" w} ∧\n  (∀ {v} : {tyOf wd}, {questTx t ns' c (n + 1) w k})"
  | .store _ wd z o _ k =>
    let a := tx ns .x o ++ ".toNat"
    s!"{a} + {widthBytes wd} ≤ {z} ∧\n  ({questTx t ns c n ((a, s!"{a} + {widthBytes wd}") :: w) k})"
  | .loadN _ h _ o k =>
    let (ns', v) := newVar ns n .w
    let a := tx ns .x o ++ ".toNat"
    s!"{a} + {nBytes h} ≤ {2 ^ 64} ∧ {covTx a s!"{a} + {nBytes h}" w} ∧\n  (∀ {v} : {tyOf .w}, {v}.toNat < {2 ^ (8 * nBytes h)} → {questTx t ns' c (n + 1) w k})"
  | .storeN _ h z o _ k =>
    let a := tx ns .x o ++ ".toNat"
    s!"{a} + {nBytes h} ≤ {z} ∧\n  ({questTx t ns c n ((a, s!"{a} + {nBytes h}") :: w) k})"
  | .note _ d k => s!"({noteTx ns d}) ∧ ({questTx t ns c n w k})"

def beatsTx (t : Sx) (ns : Names) (c : List Held) (n : Nat) (w : List (String × String)) (p : Q) : List Beat → String
  | [] => questTx t ns c n w p
  | .note _ d :: u => s!"({noteTx ns d}) ∧ ({beatsTx t ns c n w p u})"
  | .move (.bind wd r) :: u =>
    let (ns', v) := newVar ns n wd
    s!"∀ {v} : {tyOf wd}, {rhsTx ns wd v r}{beatsTx t ns' c (n + 1) w p u}"
  | .move (.load _ l a) :: u =>
    let (ns', v) := newVar ns n l.wd
    let at_ := tx ns .x a
    let num := s!"{v}.toNat"
    pullTx t.t ns l a v l.wd (sameTx c l.wd l a at_ num ++ beatsTx t ns' (⟨l.wd, l, a, at_, num⟩ :: c) (n + 1) w p u)
  | .move (.store _ mw a _ _) :: u =>
    let ap := match t.t.fields with
      | some fr => s!"A64Safe.ApartFields {mwS mw} {tx ns .x a} {fr} ∧ "
      | none => ""
    s!"{withinTx t.t.bufs mw.bytes (tx ns .x a)} ∧ ({ap}{beatsTx t ns [] n w p u})"
  | .move (.ask _ _) :: u =>
    match t.t.fields with
    | some _ => "False"
    | none =>
      let (ns', v) := newVar ns n .x
      let (ns', d) := newVar ns' (n + 1) .x
      s!"∀ {v} {d} : BitVec 64, {beatsTx t ns' [] (n + 2) w p u}"
  | .move (.fop wd _ _) :: u =>
    let (ns', v) := newVar ns n wd
    s!"∀ {v} : {tyOf wd}, {beatsTx t ns' [] (n + 1) w p u}"
  | .move (.deal pc g D up as) :: u =>
    if !Move.whole (.deal pc g D up as) then "False" else
    let (ns', v) := newVar ns n .x
    let (ns', d) := newVar ns' (n + 1) .x
    KnowText.dealT t.t.ctx (toString n) v d D (as.map fun a => match a with | .val w e => .val w (tx ns w e) | .own _ _ => .own) (beatsTx t ns' [] (n + 2) w p u)
  | .move (.live _ a) :: u => s!"¬ {tx ns .x a} = 0#64 ∧ {beatsTx t ns c n w p u}"
  | .move .free :: u =>
    let (ns', v) := newVar ns n .x
    s!"∀ {v} : BitVec 64, {beatsTx t ns' c (n + 1) w p u}"

def cutAt (s a : String) : String × String := match s.splitOn a with
  | x :: t => (x, a.intercalate t)
  | [] => (s, "")

def termTx (argc ng : Nat) (ps : Array String) (t : Term) : String :=
  let p := linTx argc ps t.pos ng
  if t.ring != 0 then s!"(min ({p}) ({t.ring} - ({p})))" else
  if t.neg.ts.isEmpty && t.neg.c == 0 then (if t.pos.ts.isEmpty then p else s!"({p})") else s!"(({p}) - ({linTx argc ps t.neg ng}))"

def sumText (f : String) (k : Sketch) (globs : List Nat) (gmap : List (Nat × Nat × Nat)) (strange : List String) (a : Asm := {}) : String := Id.run do
  let s := k.s
  let tied := !a.cross.isEmpty
  let whole := (Paper.mk f s globs gmap [] []).src strange
  let (fnDef, r) := cutAt whole s!"def {f}.blocks"
  let (_, r) := cutAt r s!"def {f}.bufs"
  let (bufDef, r) := cutAt r s!"def {f}.inv"
  let (_, r) := cutAt r s!"theorem {f}.outside "
  let (head, _) := cutAt r " (k : Nat) :\n"
  let (_, oldEnd) := cutAt r "kernel_exact "
  let u := s.l.o.u
  let origArgs := s.args.take u.sig.args.length
  let argc := origArgs.length
  let args := origArgs.zipIdx
  let fspecs := fieldSpecsOf origArgs
  let asks := s.l.blocks.any fun b => b.moves.any fun m => match m with | .ask .. => true | _ => false
  let deals := s.l.blocks.flatMap fun b => b.moves.filterMap fun m => match m with | .deal _ _ D _ _ => some D | _ => none
  let useFields := !asks && !fspecs.isEmpty
  let hasGlob := !globs.isEmpty
  let ng := globs.length
  let argNames := (args.map fun (_, j) => argName j) ++ (if useFields then fspecs.zipIdx.map fun (_, k) => s!"f{k}" else []) ++ (List.range ng).map fun m => s!"g{m}"
  let argTypes := (args.map fun (a, _) => tyOf a.wd) ++ (if useFields then fspecs.map fun _ => "BitVec 64" else []) ++ (List.range ng).map fun _ => "BitVec 64"
  let binds := String.join ((argNames.zip argTypes).map fun (n, t) => s!" ({n} : {t})")
  let binds' := String.join ((argNames.zip argTypes).map fun (n, t) => s!" \{{n} : {t}}")
  let apps := String.join (argNames.map (" " ++ ·))
  let app := String.join (args.map fun (_, j) => " " ++ argName j)
  let fieldApps := if useFields then String.join (fspecs.zipIdx.map fun (_, k) => s!" f{k}") else ""
  let ptrs := args.filter fun (a, _) => a.size > 0
  let fieldBufs := if useFields then fspecs.zipIdx.map fun ((_, _, fs), k) => (s!"f{k}", fieldLenTx fs) else []
  let solid := globs.zipIdx.filter fun (sz, _) => sz > 0
  let globBufs := solid.map fun (sz, m) => (s!"g{m}", toString sz)
  let bufs := (ptrs.map fun (a, j) => (argName j, lenTx a)) ++ fieldBufs ++ globBufs
  let hasStores := deals.any (fun D => D.spans.any (·.wr)) || s.l.blocks.any fun b => b.moves.any fun m => match m with | .store .. => true | _ => false
  let argRoom := (ptrs.map fun (a, j) => s!"{argName j}.toNat + {lenTx a} < 2 ^ 64").zipIdx.map fun (r, i) => (s!"hb{i}", r)
  let fieldRoom := if useFields then fspecs.zipIdx.map fun ((_, _, fs), k) => (s!"hbf{k}", s!"f{k}.toNat + {fieldLenTx fs} < 2 ^ 64") else []
  let globRoom := solid.map fun (sz, m) => (s!"hbg{m}", s!"g{m}.toNat + {sz} < 2 ^ 64")
  let slotRoom := if useFields && hasStores then
    fspecs.zipIdx.map fun ((_, oi, fs), k) =>
      (s!"hsl{k}", s!"8 ≤ (f{k} - ({argName oi} + {fs.off}#64)).toNat ∧ {fieldLenTx fs} ≤ (({argName oi} + {fs.off}#64) - f{k}).toNat")
    else []
  let beside := deals.any (fun D => !D.apart.isEmpty) || (useFields && !deals.isEmpty && hasStores)
  let apartRoom := if !beside then [] else (bufs.zipIdx.flatMap fun ((a, n), i) => (bufs.drop (i + 1)).zipIdx.map fun ((b, m), j) =>
    (s!"hap{i}_{i + 1 + j}", s!"0 < {n} → 0 < {m} → {n} ≤ ({b} - {a}).toNat ∧ {m} ≤ ({a} - {b}).toNat"))
  let roomAll := argRoom ++ fieldRoom ++ globRoom ++ slotRoom ++ apartRoom
  let roomH := String.join (roomAll.map fun (nm, r) => s!" ({nm} : {r})")
  let roomA := String.join (roomAll.map fun (nm, _) => s!" {nm}")
  let hs := List.range k.bs.size
  let names (h : Nat) : List String :=
    if h == 0 then (args.map fun (_, j) => s!"y{j}") ++ (List.range ng).map fun m => s!"yg{m}" else s.l.names.toArray[h]!
  let wids (h : Nat) : List Width := if h == 0 then u.sig.args ++ List.replicate ng .x else (u.heads.toArray[h]!).params
  let factOf (h : Nat) (ps : List String) : String :=
    if h == 0 then
      let rhs := (args.map fun (_, j) => argName j) ++ (List.range ng).map fun m => s!"g{m}"
      " ∧ ".intercalate ((ps.zip rhs).map (fun (y, x) => s!"{y} = {x}") ++ ["True"])
    else factsTx ps.toArray s.facts[h]! argc ng
  let spanOf (h : Nat) (ps : List String) : List (String × String) :=
    (k.spans[h]!).map fun (a, b) => (linTx argc ps.toArray a ng, linTx argc ps.toArray b ng)
  let rankOf (h : Nat) (ps : List String) : List String := (k.rank[h]!).map (termTx argc ng ps.toArray)
  let pat (h : Nat) : String := "[" ++ ", ".intercalate ((names h).zip (wids h) |>.map fun (y, w) => s!"{wS w} {y}") ++ "]"
  let depth := (k.rank[0]!).length
  let mut out := fnDef
  out := out ++ s!"def {f}.marked : List A64Safe.SBlk :=\n  [{",\n   ".intercalate (k.bs.toList.map sblkS)}]\n\n"
  out := out ++ s!"theorem {f}.agrees : {f}.fn.checkG ({f}.marked.map A64Safe.SBlk.strip) = true := by kernel_rfl\n\n"
  out := out ++ s!"theorem {f}.marks : A64Safe.marksOk {f}.fn {f}.marked = true := by kernel_rfl\n\n"
  if tied then out := out ++ s!"def {f}.areas : A64Safe.Asm := {All.asmSrc a}\n\n"
  out := out ++ s!"def {f}.bufs" ++ bufDef
  out := out ++ s!"def {f}.inv{binds} : Nat → List Val → Prop\n"
  for h in hs do out := out ++ s!"  | {h}, {pat h} => {factOf h (names h)}\n"
  out := out ++ "  | _, _ => False\n\n"
  out := out ++ s!"def {f}.spans{binds} : Nat → List Val → A64Safe.Spans\n"
  for h in hs do if !(k.spans[h]!).isEmpty then
    out := out ++ s!"  | {h}, {pat h} => {ls (fun (p : String × String) => s!"({p.1}, {p.2})") (spanOf h (names h))}\n"
  out := out ++ "  | _, _ => []\n\n"
  out := out ++ s!"def {f}.rank{binds} : Nat → List Val → List Nat\n"
  for h in hs do out := out ++ s!"  | {h}, {pat h} => {ls id (rankOf h (names h))}\n"
  out := out ++ "  | _, _ => []\n\n"
  out := out ++ s!"def {f}.plan{binds} : A64Safe.Plan := ⟨{depth}, {f}.inv{apps}, {f}.spans{apps}, {f}.rank{apps}⟩\n\n"
  let fieldsRef := if useFields then some s!"({f}.fields{app}{fieldApps})" else none
  let fieldArg := (fieldsRef.map (" " ++ ·)).getD ""
  for h in hs do
    let ps := names h
    let ns : Names := (ps.zip (wids h)).zipIdx.map fun ((y, w), i) => (i, ⟨y, w, 2⟩)
    let b := if tied then All.fenced a k.bs[h]! else k.bs[h]!
    let now := rankOf h ps
    let t : Sx := ⟨{ bufs := bufs, invs := factOf, fields := fieldsRef, slots := if useFields then fspecs.map (fun (_, oi, fs) => s!"({argName oi} + {fs.off}#64)") else [] }, spanOf, rankOf, now⟩
    let hbs := String.join ((ps.zip (wids h)).map fun (y, w) => s!" \{{y} : {tyOf w}}")
    let nf := if h == 0 then args.length + ng else s.facts[h]!.length
    let hn := String.join ((List.range nf).map fun i => s!"h{i}, ")
    let small := String.join (now.map fun r => s!"{r} < {2 ^ 80} ∧ ")
    out := out ++ s!"theorem {f}.vc{h}{binds'}{roomH}{hbs} (h : {factOf h ps}) :\n  ({small}True) ∧\n  ({beatsTx t ns [] ps.length (spanOf h ps) b.body b.moves}) := by\n  obtain ⟨{hn}_⟩ := h\n{proof (ties h ps argc ng) (offs h ps argc ng)}\n"
  out := out ++ s!"theorem {f}.holds{binds}{roomH} : ∀ h as, ({f}.plan{apps}).I h as → A64Safe.SBlkP ({f}.bufs{apps}) ({f}.plan{apps}) (A64Safe.sblkAt {if tied then s!"({f}.marked.map (A64Safe.All.fenced {f}.areas))" else s!"{f}.marked"} h) h as{fieldArg} := by\n  intro h as hi\n  replace hi : {f}.inv{apps} h as := hi\n  unfold {f}.inv at hi\n  split at hi\n"
  for h in hs do
    let ps := names h
    let given := String.join ((argNames ++ ps).map fun y => s!" ({y} := {y})")
    out := out ++ s!"  · {if ps.isEmpty then "" else s!"rename_i{String.join (ps.map fun y => " " ++ y)}\n    "}kernel_exact {f}.vc{h}{given}{roomA} hi\n"
  out := out ++ "  · exact hi.elim\n\n"
  let vs := "[" ++ ", ".intercalate (args.map fun (a, j) => s!"{wS a.wd} {argName j}") ++ "]"
  let globList := ls (fun m => s!"g{m}") (List.range ng)
  let vals := vs ++ (if hasGlob then s!" ++ {globList}.map Val.x" else "")
  let gm := if hasGlob then "hgmap" else "A64Safe.gmap_none rfl rfl"
  let hF := if useFields then fieldsProof f fspecs.length else "(fun _ hp => nomatch hp)"
  let h0 := s!"(show {factOf 0 ((args.map fun (_, j) => argName j) ++ (List.range ng).map fun m => s!"g{m}")} from {ands (args.length + ng)})"
  let common := s!"{f}.agrees {f}.marks"
  let rest := s!"(by kernel_rfl) ⟨data, hl, hd, {gm}⟩ hp rfl ha hM ({f}.holds{apps}{roomA}) {h0} rfl hB {hF}"
  let gsArg := s!"(gs := {globList}) (P := {f}.plan{apps}) (F := {fieldsRef.getD "[]"})"
  let or_ := if backs k.bs.toList then "" else "Or"
  let kept (ans : String) := if tied then s!" ∧ A64Safe.All.Kept{or_} {f}.fn {f}.marked {f}.areas ({vals}) M {ans}" else ""
  let by_ := if tied then "All.kept_" else "safe_"
  let gsArg := if tied then s!"(a := {f}.areas) {gsArg}" else gsArg
  if strange.isEmpty && !s.l.o.free && dry s.l.blocks then
    out := out ++ s!"theorem {f}.safe {head} :\n    A64Safe.Safe {f}.fn {f}.marked s ({vals}) M []{kept "[]"} := by\n  kernel_exact A64Safe.{by_}plain {gsArg} {common} (by kernel_rfl) {rest}\n\n"
  else
    let told := s!"(dry ({f}.marked.map A64Safe.SBlk.strip) = true → ans = []) ∧ Heard {f}.fn.u base s ans"
    out := out ++ s!"theorem {f}.safe {head} :\n    ∃ ans, {if tied then s!"({told})" else told} ∧ A64Safe.Safe{or_} {f}.fn {f}.marked s ({vals}) M ans{kept "ans"} := by\n  kernel_exact A64Safe.{by_}{if backs k.bs.toList then "ask" else "or"} {gsArg} {common} {rest} {if strange.isEmpty && !s.l.o.free then "(A64Safe.no_calls (by kernel_rfl))" else "hs"}\n\n"
  return out ++ s!"#print axioms {f}.safe\n\n"
where
  nameOf (argc ng b : Nat) : String := if b < argc then argName b else if b < argc + ng then s!"g{b - argc}" else s!"f{b - argc - ng}"
  isZero : Fact → Option Nat
    | .eq ⟨[(1, .off i _ 0)], 0⟩ ⟨[], 0⟩ => some i
    | _ => none
  ties (h : Nat) (ps : List String) (argc ng : Nat) : String :=
    if h == 0 then "" else
    let same := (k.s.facts[h]!).zipIdx.filterMap fun (f, k) => (isZero f).map fun i => (i, k)
    String.join (same.map fun (_, k) => s!"  out_same h{k}\n") ++
    String.join ((k.s.atoms[h]!).toList.map fun a => match a with
      | .off i b 0 => if !k.s.near.contains (h, i) || same.any (·.1 == i) then "" else s!"  sum_ptr {ps.toArray[i]!} {nameOf argc ng b}\n"
      | _ => "")
  offs (h : Nat) (ps : List String) (argc ng : Nat) : String :=
    let same := (k.s.facts[h]!).filterMap isZero
    let l := if h == 0 then [] else (k.s.atoms[h]!).toList.filterMap fun a => match a with
      | .off i b 0 => if same.contains i then none else some s!"    out_off {ps.toArray[i]!} {nameOf argc ng b}\n"
      | _ => none
    if l.isEmpty then "" else
      String.join ((k.s.facts[h]!).zipIdx.filterMap fun (f, k) => (isZero f).map fun _ => s!"    out_same h{k}\n") ++ String.join l
  proof (a b : String) : String :=
    if b == "" then s!"  first\n  |\n{a.replace "  out_" "    out_"}    sum_vc\n  |\n{a.replace "  out_" "    out_"}    sum_vo\n"
    else if (b.splitOn "out_off").length ≤ 4 then
      s!"  first\n  |\n{(a.replace "  out_" "    out_").replace "  sum_" "    sum_"}    sum_vc\n  |\n{b}    sum_vo\n"
    else s!"  first\n  |\n{b}    sum_vo\n  |\n{(a.replace "  out_" "    out_").replace "  sum_" "    sum_"}    sum_vc\n"
  ands : Nat → String
    | 0 => "True.intro"
    | n + 1 => s!"⟨rfl, {ands n}⟩"

def ownPlaces : Q → List (Nat × E × Nat)
  | .ret _ | .jump _ _ => []
  | .bind _ _ k | .callT _ _ _ k | .callP _ _ _ _ k | .note _ _ k => ownPlaces k
  | .load pc w _ o k | .store pc w _ o _ k => (pc, o, widthBytes w) :: ownPlaces k
  | .loadN pc h _ o k | .storeN pc h _ o _ k => (pc, o, nBytes h) :: ownPlaces k
  | .ite _ t f => ownPlaces t ++ ownPlaces f

def freeAt (bs : Array SBlk) : List Nat :=
  ((bs.toList.flatMap fun b => ownPlaces b.body).filterMap fun (pc, o, _) => match o with | .lit _ => none | _ => some pc).eraseDups

def areasOf (r : Req) (u : Fn) (bs : Array SBlk) : Asm :=
  if !Border.armed r.edges then {} else
  { cross := (freeAt bs).filterMap fun pc => match r.edges.filter fun e => e.use == some pc && e.arg.isNone with
      | [e] => if r.strays.contains pc then none else (Border.spot u e).map fun p => (pc, p)
      | _ => none }

def strayed (r : Req) (u : Fn) (bs : Array SBlk) : List Nat :=
  if !Border.armed r.edges then [] else
  (r.strays ++ (bs.toList.flatMap fun b => ownPlaces b.body).filterMap fun (pc, o, n) => match o with
    | .lit b => if Border.held u r.edges { pc := pc, lo := b, hi := b + n, at_ := b, base := b, fixed := true } then none else some pc
    | _ => none).eraseDups

def ownRows (r : Req) (u : Fn) (bs : Array SBlk) (a : Asm) : String :=
  let at_ (pc : Nat) := s!"{r.name}\t{hx (4 * pc)}\t"
  String.join ((strayed r u bs).map fun pc => at_ pc ++ s!"crosses\tunknown\t\t{Border.oddText}\n") ++
  String.join (a.cross.map fun (pc, p) =>
    at_ pc ++ s!"crosses\topen\t{r.name}.safe\tfor all inputs the index stays in bytes {p.1} to {p.2 - 1} of the frame area{Border.owned true (((Border.used r.edges pc).map (·.read)).getD 0)}\n") ++
  String.join (((freeAt bs).filter fun pc => !a.cross.any (·.1 == pc)).map fun pc =>
    at_ pc ++ "beside\tif_one_array\t\tan index into the own frame area stays inside the area; no error only if the area is one array\n")

def without_ (a : Asm) (out : List Nat) : Asm := { a with cross := a.cross.filter fun p => !out.contains p.1 }

def whyText : List (String × Nat × String) → String → String
  | [], _ => ""
  | (kind, pc, why) :: t, name => s!"{name}\t{if pc == 1000000 then "" else hx (4 * pc)}\t{kind}\tunknown\t\t{why}\n" ++ whyText t name

def refused (l : OLifted) (args : List Arg) (r : Req) : Option String :=
  let moves := l.blocks.flatMap (·.moves)
  if args.any fun a => a.text || a.ghost then some "an argument is a text whose end is not given"
  else if !(sitesOf l).isEmpty || args.any (·.block) then some "a callee gives or takes memory"
  else if !r.tabs.isEmpty || args.any fun a => a.live || a.tab then some "the function uses a function pointer or a constant table"
  else moves.findSome? fun m => match m with
    | .live _ _ => some "a call through a pointer"
    | .deal pc g D up as =>
      if D.heapy || !D.cells.isEmpty then some s!"the callee {D.name} gives, takes or keeps memory"
      else if !D.strs.isEmpty then some s!"the callee {D.name} reads a text up to its end"
      else if !Move.whole (.deal pc g D up as) then some s!"the callee {D.name} gets a place of the own frame"
      else none
    | _ => none

def unsettled (r : Req) (l : OLifted) (kind : String) : String :=
  let wild := l.blocks.any fun b => b.moves.any fun m => match m with | .ask _ g => g ≥ regBase | _ => false
  let loose := r.unknown ++ if wild then ["the function that a pointer leads to"] else []
  if !sureOf l then guessed
  else
    let near := if kind == "frame" || kind == "unwritten" then beside l loose (kind == "frame") else ""
    if near != "" then near
    else if loose.isEmpty then "" else "; the answers of the callee are invented, so it decides nothing"

def sumRow (r0 : Req) (firm : Bool := false) : String × List String := Id.run do
  let r := { r0 with strangers := r0.callees ++ r0.strangers, callees := [] }
  let head := r.name ++ "\t"
  let idle (why : String) : String × List String := (s!"{head}\tall\thint\t\tno plan for the whole function was tried: {why}\n", [])
  if !r.odd.isEmpty then return idle "the request has a part that is not understood"
  match planO (askOf r []) with
  | .error e => return idle s!"not lifted: {e.text}"
  | .ok l =>
    if l.o.u.size > deepest then return (s!"{head}\tall\tunknown\t\tthe own frame area has {l.o.u.size} bytes, and the search for a proof goes up to {deepest}\n", []) else
    ((do
      let (r, l, seen) ← settle (r.areas.length + 1) r l (← drive l (allArgsL r l) lvls 6 160)
      if seen.bad.isSome then return idle "a run of the model leaves the buffers"
      if seen.deep.isSome then return idle "an address comes from memory or from a callee"
      let args := allArgsL r l
      if let some why := refused l args r then return idle why
      if args.any fun a => a.size > 0 && a.cnt == .none then return idle "a pointer has no length"
      if args.any fun a => a.fields.any fun fs => fs.cnt == .none then return idle "a pointer in a field has no length"
      let marked := (List.range l.blocks.length).map fun h => sblock l.o h (l.blocks.toArray[h]!)
      if marked.any Option.isNone then return (s!"{head}\tall\tunknown\t\tthe marks of a division or a shift do not fit the blocks\n", [])
      let bs := (marked.filterMap id).toArray
      let areas := areasOf r l.o.u bs
      let t ← tour l (bs.map (All.fenced areas)) args lvls 12 160
      let areas := without_ areas (t.broke.filterMap fun ((y, pc), _) => if y == Why.cross then some pc else none)
      let t := { t with broke := t.broke.filter fun ((y, _), _) => y != Why.cross }
      let kept := keptOf l
      let wild := l.blocks.any fun b => b.moves.any fun m => match m with | .ask _ g => g ≥ regBase | _ => false
      let named := contractNames kept ++ r.unknown.map (fun n => "callee:" ++ n) ++ byPointer r l ++ r.names
      let pac := cpuNote l ++ if named.isEmpty then "" else s!"; [assume {" ".intercalate named}]"
      let loose := r.unknown ++ if wild then ["the function that a pointer leads to"] else []
      let mark := (if kept.isEmpty then "" else s!"; rests on the contract of {", ".intercalate kept}") ++ if loose.isEmpty then "" else s!"; assumes of {", ".intercalate loose}: it returns, keeps x19-x30, sp, d8-d15, the caller's frame and the code, and leaves everything mapped, so a use after free does not show"
      let ptrs := (r.args.zipIdx.filterMap fun (a, j) => if a.size > 0 then some s!"a{j}" else none) ++ r.globs.zipIdx.map fun (_, m) => s!"g{m}"
      let lent := if ptrs.isEmpty then "" else s!"; assumes of {", ".intercalate ptrs}: mapped for the whole length, not past the end of the address space, apart from the function's frame and code" ++ sizeText r
      let fnote := if r.strangers.isEmpty && !(fieldSpecsOf r.args).isEmpty then "; assumes valid pointer slots holding mapped buffers apart from writes" else ""
      match t.broke with
      | ((y, pc), c, seed, initBufs) :: _ =>
        let (kind, _) := reasonOf y
        if kind == "callee" then return idle s!"a run of the model reaches a trap or an unknown callee at {hx (4 * pc)}"
        if kind == "frame" && l.blocks.any fun b => tested b.body then return idle "a run of the model reaches an orr on an address of the own frame whose value is too large for it"
        let vague := if ← dim r l c seed then dimmed else unsettled r l kind
        let argc := r.args.length
        let extraBufs := initBufs.filterMap fun (i, p, bs) =>
          if i < argc || i ≥ argc + r.globs.length then some (p, bs) else none
        let wit : Option (String × Nat × List String) :=
          if vague != "" then none
          else match y with
          | .div0 => (linkArith r l c seed .div0 pc (some extraBufs)).map fun (t, ts) => (t, 4 * pc, ts)
          | .minus => (linkArith r l c seed .minus pc (some extraBufs)).map fun (t, ts) => (t, 4 * pc, ts)
          | .shift => (linkArith r l c seed .shift pc (some extraBufs)).map fun (t, ts) => (t, 4 * pc, ts)
          | .wild => (linkWitness r l c seed [] false (some extraBufs)).map fun (t, addr, ts) => (t, (addr - 0x10000#64).toNat, ts)
          | _ => none
        if wit.isNone && seen.deep.isNone then
          if let some h := searchLink r [] false (some l.o.u.sig.depth) then
            return (s!"{head}{hx (h.pc - 0x10000#64).toNat}\t{h.kind}\tinput\t{r.name}.leaves\t{h.detail}{searchTags r h.tags}\n", [paperOf h.lean])
        let witPac := match wit with | some (_, _, ts) => searchTags r ts | none => pac
        let witMark := if wit.isSome then "" else mark
        let witRowPc := match wit with | some (_, off, _) => hx off | none => hx (4 * pc)
        let witThm := if wit.isSome then r.name ++ ".leaves" else ""
        let witTexts := match wit with | some (tx, _, _) => [paperOf tx] | none => []
        let whyTxt := if wit.isSome then "witness proved by Lean" else if vague == "" then "seen in a run of the model, no theorem" else "a run of the model comes here"
        return (s!"{head}{witRowPc}\t{if kind == "frame" then "outside" else kind}\t{if vague == "" then "input" else "unknown"}\t{witThm}\t{whyTxt}; arguments {countText args r.args.length c}{vague}{witMark}{witPac}\n", witTexts)
      | [] =>
      if !noTls l.o.u.code then return idle "a variable of a thread; the rows outside and whole speak about it"
      let first ← study2 l (bs.map (All.fenced areas)) args t firm
      let far := match first with
        | .no why => if why.all (fun p => p.1 == "crosses" || p.1 == "end") then why.filterMap fun p => if p.1 == "crosses" then some p.2.1 else none else []
        | .ok _ => []
      let areas := without_ areas far
      let last ← if far.isEmpty then pure first else study2 l (bs.map (All.fenced areas)) args t firm
      match last with
      | .no why =>
        if seen.deep.isNone then
          if let some h := searchLink r [] false (some l.o.u.sig.depth) then
            return (s!"{head}{hx (h.pc - 0x10000#64).toNat}\t{h.kind}\tinput\t{r.name}.leaves\t{h.detail}{searchTags r h.tags}\n", [paperOf h.lean])
        return (whyText why r.name, [])
      | .ok plans =>
        let file (k : Sketch) : String := "import A64Safe.SumKept\nimport A64Run.KnowTable\n\nset_option autoImplicit false\nset_option linter.unusedVariables false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 6000000\n\nopen A64 A64Run\n\n" ++ sumText r.name { k with bs := bs } r.globs r.gmap r.strangers areas
        let own := if l.blocks.all fun b => plain b.body then "" else ", every access to the own frame area is inside and reads only bytes that were written"
        let texts := (plans.map fun k => file { k with s := nearby k.s }).eraseDups
        return (s!"{head}\tall\topen\t{r.name}.safe\tevery run ends{let last := All.lastS bs.toList; if last.isEmpty then " and returns" else ", returns" ++ last}, no access outside the buffers{own}, no divisor 0, no smallest number / -1, no shift amount past the width, once Lean accepts the theorem{lent}{fnote}{mark}{pac}{roomNote (String.join texts)}\n" ++ ownRows r l.o.u bs areas, texts) : R (String × List String)).run (if firm then 0x2345671 else 0x7654321)).1

def sumAll (argv : List String) (lines : List String) : IO UInt32 := do
  let out := argv.headD "."
  let firm := argv.contains "firm"
  for l in lines do
    match reqOf l with
    | none => IO.println s!"bad request: {l}"
    | some r =>
      let (row, texts) := sumRow r firm
      for (t, i) in texts.zipIdx do IO.FS.writeFile (out ++ "/" ++ r.name ++ (if firm then s!".firm{i}" else if i == 0 then ".safe" else s!".more{i}") ++ ".lean") t
      IO.print row
  return 0

end A64Safe.OutRow
