import A64Safe.OutPick
import A64Safe.OutEnd

set_option autoImplicit false
set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false

namespace A64Safe.OutRow

open A64 A64Run A64Run.Plan A64Run.OutPlan A64Run.Emit A64Run.Print

def tx (ns : Names) (w : Width) (e : E) : String := "(" ++ (pe ns w e).1 ++ ")"

def withinTx (bufs : List (String × String)) (k : Nat) (a : String) : String :=
  match bufs with
  | [] => "False"
  | (p, n) :: t => s!"(({a} - {p}).toNat + {k} ≤ {n} ∨ {withinTx t k a})"

def cndTx (ns : Names) : Cnd → String
  | .tt => "True"
  | .ff => "False"
  | .cmp .eq w a b => s!"{tx ns w a} = {tx ns w b}"
  | .cmp .ne w a b => s!"¬ {tx ns w a} = {tx ns w b}"
  | .cmp .ult w a b => s!"{tx ns w a}.toNat < {tx ns w b}.toNat"
  | .cmp .ule w a b => s!"{tx ns w a}.toNat ≤ {tx ns w b}.toNat"
  | .cmp .slt w a b => s!"({tx ns w a}.toNat + {2 ^ (w.bits - 1)}) % {2 ^ w.bits} < ({tx ns w b}.toNat + {2 ^ (w.bits - 1)}) % {2 ^ w.bits}"
  | .cmp .sle w a b => s!"({tx ns w a}.toNat + {2 ^ (w.bits - 1)}) % {2 ^ w.bits} ≤ ({tx ns w b}.toNat + {2 ^ (w.bits - 1)}) % {2 ^ w.bits}"
  | .bit w a k => s!"{tx ns w a}.getLsbD {k} = true"
  | .carry w a b => s!"{2 ^ w.bits} ≤ {tx ns w a}.toNat + {tx ns w b}.toNat"
  | .addOv w a b => s!"BitVec.saddOverflow {tx ns w a} {tx ns w b} = true"
  | .subOv w a b => s!"BitVec.ssubOverflow {tx ns w a} {tx ns w b} = true"
  | .not c => s!"¬ ({cndTx ns c})"
  | .and a b => s!"({cndTx ns a}) ∧ ({cndTx ns b})"
  | .or a b => s!"({cndTx ns a}) ∨ ({cndTx ns b})"

def wS : Width → String
  | .w => ".w"
  | .x => ".x"

def mwS : MemWidth → String
  | .b => ".b"
  | .h => ".h"
  | .w => ".w"
  | .x => ".x"

def binS : Bin → String
  | .add => ".add" | .sub => ".sub" | .mul => ".mul" | .and => ".and" | .or => ".or" | .xor => ".xor" | .udiv => ".udiv"
  | .sdiv => ".sdiv" | .shl => ".shl" | .shr => ".shr" | .sar => ".sar" | .ror => ".ror"

def bitOpS : BitOp → String
  | .rbit => ".rbit" | .rev16 => ".rev16" | .rev32 => ".rev32" | .rev64 => ".rev64" | .clz => ".clz"

def shS : ShiftKind → String
  | .lsl => ".lsl" | .lsr => ".lsr" | .asr => ".asr" | .ror => ".ror"

def cmpS : Cmp → String
  | .eq => ".eq" | .ne => ".ne" | .ult => ".ult" | .ule => ".ule" | .slt => ".slt" | .sle => ".sle"

def eS : E → String
  | .lit n => s!"(.lit {hexNat n})"
  | .var k i => s!"(.var {wS k} {i})"
  | .bin o a b => s!"(.bin {binS o} {eS a} {eS b})"
  | .shi o a k => s!"(.shi {shS o} {eS a} {k})"
  | .not a => s!"(.not {eS a})"
  | .low a => s!"(.low {eS a})"
  | .sx a => s!"(.sx {eS a})"
  | .mulh s a b => s!"(.mulh {s} {eS a} {eS b})"
  | .bit op a => s!"(.bit {bitOpS op} {eS a})"

def cndS : Cnd → String
  | .tt => ".tt"
  | .ff => ".ff"
  | .cmp o w a b => s!"(.cmp {cmpS o} {wS w} {eS a} {eS b})"
  | .bit w a k => s!"(.bit {wS w} {eS a} {k})"
  | .carry w a b => s!"(.carry {wS w} {eS a} {eS b})"
  | .addOv w a b => s!"(.addOv {wS w} {eS a} {eS b})"
  | .subOv w a b => s!"(.subOv {wS w} {eS a} {eS b})"
  | .not c => s!"(.not {cndS c})"
  | .and a b => s!"(.and {cndS a} {cndS b})"
  | .or a b => s!"(.or {cndS a} {cndS b})"

def rhsS : Rhs → String
  | .val e => s!"(.val {eS e})"
  | .sel c a b => s!"(.sel {cndS c} {eS a} {eS b})"

def argsS (as : List (Width × E)) : String := ls (fun p => s!"({wS p.1}, {eS p.2})") as

def progS (i : String) : Prog → String
  | .ret e => s!".ret {eS e}"
  | .bind w r k => s!".bind {wS w} {rhsS r} <|\n{i}{progS i k}"
  | .ite c t f => s!".ite {cndS c}\n{i}  ({progS (i ++ "   ") t})\n{i}  ({progS (i ++ "   ") f})"
  | .jump h as => s!".jump {h} {argsS as}"
  | .callT w g as k => s!".callT {wS w} {g} {argsS as} <|\n{i}{progS i k}"
  | .callP w g as k => s!".callP {wS w} {if g < outBase then toString g else s!"(outBase + {g - outBase})"} {argsS as} <|\n{i}{progS i k}"
  | .load w o k => s!".load {wS w} {eS o} <|\n{i}{progS i k}"
  | .store w n o v k => s!".store {wS w} {n} {eS o} {eS v} <|\n{i}{progS i k}"

def moveS : Move → String
  | .bind w r => s!".bind {wS w} {rhsS r}"
  | .load pc l a => s!".load {pc} ⟨{mwS l.mw}, {l.sg}, {wS l.wd}⟩ {eS a}"
  | .store pc mw a w v => s!".store {pc} {mwS mw} {eS a} {wS w} {eS v}"
  | .ask pc g => s!".ask {pc} {g}"
  | .fop w g as => s!".fop {wS w} {g} {argsS as}"

def blkS (b : Blk) : String :=
  let ms := if b.moves.isEmpty then "[]" else "[\n      " ++ ",\n      ".intercalate (b.moves.map moveS) ++ "]"
  s!"⟨{ms},\n    {progS "    " b.body}⟩"

structure Tx where
  bufs : List (String × String)
  invs : Nat → List String → String
  fields : Option String := none

def newVar (ns : Names) (n : Nat) (w : Width) : Names × String := ((n, ⟨s!"v{n}", w, 2⟩) :: ns, s!"v{n}")

def rhsTx (ns : Names) (w : Width) (v : String) : Rhs → String
  | .val e => s!"{v} = {tx ns w e} →\n  "
  | .sel c a b => s!"(({cndTx ns c}) → {v} = {tx ns w a}) → (¬ ({cndTx ns c}) → {v} = {tx ns w b}) →\n  "

def pullTx (t : Tx) (ns : Names) (l : Pull) (a : E) (v : String) (w : Width) (k : String) : String :=
  let fit := if l.sg then "" else s!"{v}.toNat < {2 ^ (8 * l.mw.bytes)} → "
  let feq := match t.fields, l, w with
    | some fr, ⟨.x, false, .x⟩, .x => s!"A64Safe.FieldEq {fr} {tx ns .x a} {v} → "
    | _, _, _ => ""
  s!"{withinTx t.bufs l.mw.bytes (tx ns .x a)} ∧ (∀ {v} : {tyOf w}, {feq}{fit}\n  {k})"

def bodyTx (t : Tx) (ns : Names) (n : Nat) : Prog → String
  | .ret _ => "True"
  | .bind w r k =>
    let (ns', v) := newVar ns n w
    s!"∀ {v} : {tyOf w}, {rhsTx ns w v r}{bodyTx t ns' (n + 1) k}"
  | .ite c a b => s!"(({cndTx ns c} → {bodyTx t ns n a}) ∧\n  (¬ ({cndTx ns c}) → {bodyTx t ns n b}))"
  | .jump h as => t.invs h (as.map fun (w, e) => tx ns w e)
  | .callT w _ _ k =>
    let (ns', v) := newVar ns n w
    s!"∀ {v} : {tyOf w}, {bodyTx t ns' (n + 1) k}"
  | .callP w g as k =>
    let (ns', v) := newVar ns n w
    if g < outBase then s!"∀ {v} : {tyOf w}, {bodyTx t ns' (n + 1) k}"
    else match as with
      | (_, a) :: _ => pullTx t ns (pullOf w (g - outBase)) a v w (bodyTx t ns' (n + 1) k)
      | _ => "False"
  | .load w _ k =>
    let (ns', v) := newVar ns n w
    s!"∀ {v} : {tyOf w}, {bodyTx t ns' (n + 1) k}"
  | .store _ _ _ _ k => bodyTx t ns n k

def movesTx (t : Tx) (ns : Names) (n : Nat) (p : Prog) : List Move → String
  | [] => bodyTx t ns n p
  | .bind w r :: u =>
    let (ns', v) := newVar ns n w
    s!"∀ {v} : {tyOf w}, {rhsTx ns w v r}{movesTx t ns' (n + 1) p u}"
  | .load _ l a :: u =>
    let (ns', v) := newVar ns n l.wd
    pullTx t ns l a v l.wd (movesTx t ns' (n + 1) p u)
  | .store _ mw a _ _ :: u =>
    let ap := match t.fields with
      | some fr => s!"A64Safe.ApartFields {mwS mw} {tx ns .x a} {fr} ∧ "
      | none => ""
    s!"{withinTx t.bufs mw.bytes (tx ns .x a)} ∧ ({ap}{movesTx t ns n p u})"
  | .ask _ _ :: u =>
    match t.fields with
    | some _ => "False"
    | none =>
      let (ns', v) := newVar ns n .x
      let (ns', d) := newVar ns' (n + 1) .x
      s!"∀ {v} {d} : BitVec 64, {movesTx t ns' (n + 2) p u}"
  | .fop w _ _ :: u =>
    let (ns', v) := newVar ns n w
    s!"∀ {v} : {tyOf w}, {movesTx t ns' (n + 1) p u}"

def argName (j : Nat) : String := s!"a{j}"

def bufName (argc : Nat) (b : Nat) (ng : Nat := 0) : String :=
  if b < argc then s!"a{b}" else if b < argc + ng then s!"g{b - argc}" else s!"f{b - argc - ng}"

def atomTx (argc : Nat) (ps : Array String) (ng : Nat := 0) : Atom → String
  | .par i => s!"{ps[i]!}.toNat"
  | .off i b k => if k == 0 then s!"({ps[i]!} - {bufName argc b ng}).toNat" else s!"({ps[i]!} + {k}#64 - {bufName argc b ng}).toNat"
  | .neg i => s!"(0#64 - {ps[i]!}).toNat"
  | .arg j => s!"{bufName argc j ng}.toNat"

def linTx (argc : Nat) (ps : Array String) (l : Lin) (ng : Nat := 0) : String :=
  let ts := l.ts.map fun (k, a) => if k == 1 then atomTx argc ps ng a else s!"{k} * {atomTx argc ps ng a}"
  " + ".intercalate (ts ++ (if l.c != 0 || ts.isEmpty then [toString l.c] else []))

def factTx (argc : Nat) (ps : Array String) (ng : Nat := 0) : Fact → String
  | .eq l r => s!"{linTx argc ps l ng} = {linTx argc ps r ng}"
  | .le l r => s!"{linTx argc ps l ng} ≤ {linTx argc ps r ng}"
  | .mod l k c => s!"({linTx argc ps l ng}) % {k} = {c}"

def factsTx (ps : Array String) (fs : List Fact) (argc : Nat := 1000000) (ng : Nat := 0) : String :=
  " ∧ ".intercalate (fs.map (factTx argc ps ng) ++ ["True"])

def lenTx (a : Arg) : String :=
  match a.cnt with
  | .none => "0"
  | .lit n => toString (a.size * n)
  | .arg j => if a.size == 1 then s!"{argName j}.toNat" else s!"{a.size} * {argName j}.toNat"

def fieldLenTx (fs : FieldSpec) : String :=
  match fs.cnt with
  | .none => "0"
  | .lit n => toString (fs.size * n)
  | .arg j => if fs.size == 1 then s!"{argName j}.toNat" else s!"{fs.size} * {argName j}.toNat"

def fieldSpecsOf (args : List Arg) : List (Nat × Nat × FieldSpec) := Id.run do
  let mut k := args.length
  let mut out := []
  for (a, i) in args.zipIdx do
    if a.size > 0 then
      for fs in a.fields do
        out := out ++ [(k, i, fs)]
        k := k + 1
  return out

def fieldsProof (f : String) (n : Nat) : String :=
  let rec go (ind : String) : Nat → Nat → String
    | _, 0 => s!"{ind}exact nomatch hp"
    | i, 1 => s!"{ind}subst hp; exact hf{i}"
    | i, m + 1 => s!"{ind}rcases hp with rfl | hp\n{ind}· exact hf{i}\n{ind}·\n{go (ind ++ "  ") (i + 1) m}"
  s!"(by intro p hp; simp only [{f}.fields, List.mem_cons, List.not_mem_nil, or_false] at hp\n{go "      " 0 n})"

structure Paper where
  f : String
  s : Study
  globs : List Nat := []
  gmap : List (Nat × Nat × Nat) := []

def Paper.src (p : Paper) (strange : List String) : String := Id.run do
  let f := p.f
  let s := p.s
  let u := s.l.o.u
  let origArgs := s.args.take u.sig.args.length
  let argc := origArgs.length
  let args := origArgs.zipIdx
  let fspecs := fieldSpecsOf origArgs
  let useFields := strange.isEmpty && !fspecs.isEmpty
  let hasGlob := !p.globs.isEmpty
  let globBinds := String.join (p.globs.zipIdx.map fun (_, m) => s!" (g{m} : BitVec 64)")
  let globBinds' := String.join (p.globs.zipIdx.map fun (_, m) => s!" \{g{m} : BitVec 64}")
  let globApps := String.join (p.globs.zipIdx.map fun (_, m) => s!" g{m}")
  let globList := ls (fun m => s!"g{m}") (List.range p.globs.length)
  let fieldBinds := if useFields then String.join (fspecs.zipIdx.map fun (_, k) => s!" (f{k} : BitVec 64)") else ""
  let fieldBinds' := if useFields then String.join (fspecs.zipIdx.map fun (_, k) => s!" \{f{k} : BitVec 64}") else ""
  let fieldApps := if useFields then String.join (fspecs.zipIdx.map fun (_, k) => s!" f{k}") else ""
  let bind := String.join (args.map fun (a, j) => s!" ({argName j} : {tyOf a.wd})")
  let app := String.join (args.map fun (_, j) => " " ++ argName j)
  let ptrs := args.filter fun (a, _) => a.size > 0
  let fieldBufs := if useFields then fspecs.zipIdx.map fun ((_, _, fs), k) => (s!"f{k}", fieldLenTx fs) else []
  let globBufs := p.globs.zipIdx.map fun (sz, m) => (s!"g{m}", toString sz)
  let bufs := (ptrs.map fun (a, j) => (argName j, lenTx a)) ++ fieldBufs ++ globBufs
  let argRoom := (ptrs.map fun (a, j) => s!"{argName j}.toNat + {lenTx a} < 2 ^ 64").zipIdx.map fun (r, i) => (s!"hb{i}", r)
  let fieldRoom := if useFields then fspecs.zipIdx.map fun ((_, _, fs), k) => (s!"hbf{k}", s!"f{k}.toNat + {fieldLenTx fs} < 2 ^ 64") else []
  let globRoom := p.globs.zipIdx.map fun (sz, m) => (s!"hbg{m}", s!"g{m}.toNat + {sz} < 2 ^ 64")
  let hasStores := s.l.blocks.any fun b => b.moves.any fun m => match m with | .store .. => true | _ => false
  let slotRoom := if useFields && hasStores then
    fspecs.zipIdx.map fun ((_, oi, fs), k) =>
      (s!"hsl{k}", s!"8 ≤ (f{k} - ({argName oi} + {fs.off}#64)).toNat ∧ {fieldLenTx fs} ≤ (({argName oi} + {fs.off}#64) - f{k}).toNat")
    else []
  let roomAll := argRoom ++ fieldRoom ++ globRoom ++ slotRoom
  let roomH := String.join (roomAll.map fun (nm, r) => s!" ({nm} : {r})")
  let roomA := String.join (roomAll.map fun (nm, _) => s!" {nm}")
  let vs := "[" ++ ", ".intercalate (args.map fun (a, j) => s!"{wdTx a.wd} {argName j}") ++ "]"
  let allBinds := bind ++ fieldBinds ++ globBinds
  let allBinds' := String.join (args.map fun (a, j) => s!" \{{argName j} : {tyOf a.wd}}") ++ fieldBinds' ++ globBinds'
  let allApps := app ++ fieldApps ++ globApps
  let fieldsRef := if useFields then some s!"({f}.fields{app}{fieldApps})" else none
  let globFields := if hasGlob then s!"\n  globs := {ls toString p.globs}\n  gmap := {ls (fun (k, m, off) => s!"({k}, {m}, {off})") p.gmap}" else ""
  let mut out := s!"def {f}.fn : OFn where\n  js := {ls toString s.l.o.js}\n  room := {s.l.o.room}{globFields}\n  u := \{\n    code := {wrapWords (u.code.map srcSlot)}\n    sig := {srcSig u.sig}\n    lo := {u.lo}\n    size := {u.size}\n    heads := [\n      {",\n      ".intercalate (u.heads.map srcHead)}]\n    callees := []\n    data := {ls (fun v => s!"0x{hex16 v}#64") u.data} }\n\n"
  out := out ++ s!"def {f}.blocks : List Blk :=\n  [{",\n   ".intercalate (s.l.blocks.map blkS)}]\n\n"
  out := out ++ s!"theorem {f}.checked : {f}.fn.{if hasGlob then "checkG" else "check"} {f}.blocks = true := by kernel_rfl\n\n"
  if s.l.blocks.all fun b => plain b.body then
    out := out ++ s!"theorem {f}.whole : ({f}.blocks.all fun b => A64Safe.plain b.body) = true := by kernel_rfl\n\n"
  out := out ++ s!"def {f}.bufs{allBinds} : A64Safe.Bufs := {ls (fun (p : String × String) => s!"({p.1}, {p.2})") bufs}\n\n"
  if useFields then
    let fentries := fspecs.zipIdx.map fun ((_, oi, fs), k) => s!"({argName oi} + {fs.off}#64, f{k})"
    out := out ++ s!"def {f}.fields{bind}{fieldBinds} : A64Safe.Fields := [{", ".intercalate fentries}]\n\n"
  let hs := List.range s.l.blocks.length
  let names (h : Nat) : List String :=
    if h == 0 then (args.map fun (_, j) => s!"y{j}") ++ (p.globs.zipIdx.map fun (_, m) => s!"yg{m}")
    else (s.l.names.toArray[h]!)
  let wids (h : Nat) : List Width :=
    if h == 0 then u.sig.args ++ List.replicate p.globs.length .x
    else (u.heads.toArray[h]!).params
  let allArgName (j : Nat) : String := if j < argc then argName j else s!"g{j - argc}"
  let factOf (h : Nat) (ps : List String) : String :=
    if h == 0 then
      let rhs := (args.map fun (_, j) => argName j) ++ (p.globs.zipIdx.map fun (_, m) => s!"g{m}")
      " ∧ ".intercalate ((ps.zip rhs).map (fun (y, x) => s!"{y} = {x}") ++ ["True"])
    else factsTx ps.toArray s.facts[h]! argc p.globs.length
  let ptrs' (h : Nat) (ps : List String) : String :=
    if h == 0 then "" else
    let same := s.facts[h]!.zipIdx.filterMap fun (f, k) => match f with
      | .eq ⟨[(1, .off i _ 0)], 0⟩ ⟨[], 0⟩ => some (i, k)
      | _ => none
    String.join (same.map fun (_, k) => s!"  out_same h{k}\n") ++
    String.join ((s.atoms[h]!).toList.map fun a => match a with
      | .off i b 0 => if !s.near.contains (h, i) || same.any (·.1 == i) then "" else s!"  out_ptr {ps.toArray[i]!} {if b < argc then argName b else if hasGlob && b < argc + p.globs.length then s!"g{b - argc}" else s!"f{b - argc - p.globs.length}"}\n"
      | _ => "")
  let offs (h : Nat) (ps : List String) : String :=
    let same := s.facts[h]!.filterMap fun f => match f with
      | .eq ⟨[(1, .off i _ 0)], 0⟩ ⟨[], 0⟩ => some i
      | _ => none
    let l := if h == 0 then [] else (s.atoms[h]!).toList.filterMap fun a => match a with
      | .off i b 0 => if same.contains i then none else some s!"    out_off {ps.toArray[i]!} {if b < argc then argName b else if hasGlob && b < argc + p.globs.length then s!"g{b - argc}" else s!"f{b - argc - p.globs.length}"}\n"
      | _ => none
    if l.isEmpty then "" else
      String.join ((s.facts[h]!).zipIdx.filterMap fun (f, k) => match f with
        | .eq ⟨[(1, .off _ _ 0)], 0⟩ ⟨[], 0⟩ => some s!"    out_same h{k}\n"
        | _ => none) ++ String.join l
  let pat (h : Nat) : String := "[" ++ ", ".intercalate ((names h).zip (wids h) |>.map fun (y, w) => s!"{wdTx w} {y}") ++ "]"
  out := out ++ s!"def {f}.inv{allBinds} : Nat → List Val → Prop\n"
  for h in hs do out := out ++ s!"  | {h}, {pat h} => {factOf h (names h)}\n"
  out := out ++ "  | _, _ => False\n\n"
  let t : Tx := ⟨bufs, factOf, fieldsRef⟩
  for h in hs do
    let ps := names h
    let ns : Names := (ps.zip (wids h)).zipIdx.map fun ((y, w), i) => (i, ⟨y, w, 2⟩)
    let b := s.l.blocks.toArray[h]!
    let hbs := String.join (((names h).zip (wids h)).map fun (y, w) => s!" \{{y} : {tyOf w}}")
    let nf := if h == 0 then args.length + p.globs.length else s.facts[h]!.length
    let hn := String.join ((List.range nf).map fun i => s!"h{i}, ")
    out := out ++ s!"theorem {f}.vc{h}{allBinds'}{roomH}{hbs} (h : {factOf h ps}) :\n  {movesTx t ns ps.length b.body b.moves} := by\n  obtain ⟨{hn}_⟩ := h\n{proof (ptrs' h ps) (offs h ps)}\n"
  let fieldArg := if useFields then s!" ({f}.fields{app}{fieldApps})" else ""
  out := out ++ s!"theorem {f}.stays{allBinds}{roomH} : ∀ h as, {f}.inv{allApps} h as → A64Safe.BlkP ({f}.bufs{allApps}) ({f}.inv{allApps}) (blockAt {f}.blocks h) as{fieldArg} := by\n  intro h as hi\n  unfold {f}.inv at hi\n  split at hi\n"
  for h in hs do
    let ps := names h
    let baseNames := (args.map fun (p : Arg × Nat) => argName p.2) ++
      (if useFields then fspecs.zipIdx.map fun (_, k) => s!"f{k}" else []) ++
      (p.globs.zipIdx.map fun (_, m) => s!"g{m}") ++ ps
    let given := String.join (baseNames.map fun y => s!" ({y} := {y})")
    out := out ++ s!"  · {if ps.isEmpty then "" else s!"rename_i{String.join (ps.map fun y => " " ++ y)}\n    "}kernel_exact {f}.vc{h}{given}{roomA} hi\n"
  out := out ++ "  · exact hi.elim\n\n"
  let ty := s!"({ls (fun (p : String × String) => s!"({p.1}, {p.2})") bufs} : A64Safe.Bufs)"
  let fieldHyps := if useFields then String.join (fspecs.zipIdx.map fun ((_, oi, fs), k) => s!" (hf{k} : dwordAt M ({argName oi} + {fs.off}#64) = some f{k})") else ""
  let mark := if strange.isEmpty then "" else s!" (hs : Strange img callee {f}.fn s)"
  let gmapHyp := if hasGlob then s!" (hgmap : GMapOk {f}.fn {globList} data)" else ""
  let hplArg := if hasGlob then s!"⟨data, hl, hd, hgmap⟩" else s!"⟨data, hl, hd⟩"
  let fineTy := if hasGlob then s!"A64Safe.FineG {f}.fn {f}.blocks s {vs} {globList} M k" else s!"A64Safe.Fine {f}.fn {f}.blocks s {vs} M k"
  let h0Arg := s!"(show {factOf 0 ((args.map fun (_, j) => argName j) ++ (p.globs.zipIdx.map fun (_, m) => s!"g{m}"))} from {ands (args.length + p.globs.length)})"
  out := out ++ s!"theorem {f}.outside (img : Mem) (base : BitVec 64) (callee : Nat → BitVec 64) (data : Nat → BitVec 64)\n    (hl : Placed img base {f}.fn.u.code callee data) (hd : Holds img {f}.fn.u.data data) (s : State) (hp : Pre img base {u.sig.depth} s){allBinds}\n    (ha : ArgsAt s {vs} {ls toString u.sig.locs}){roomH}{gmapHyp} (M : Mem) (hM : Lends img {u.sig.depth} s M)\n    (hB : A64Safe.Covers {ty} M){fieldHyps}{mark} (k : Nat) :\n"
  if useFields then
    out := out ++ s!"    {fineTy} [] := by\n  kernel_exact A64Safe.{if hasGlob then "fine_plain_fields_g" else "fine_plain_fields"} {f}.checked (by kernel_rfl) (by kernel_rfl) {hplArg} hp rfl ha hM ({f}.stays{allApps}{roomA}) {h0Arg} hB {fieldsProof f fspecs.length} k\n\n"
  else if strange.isEmpty then
    out := out ++ s!"    {fineTy} [] := by\n  kernel_exact A64Safe.{if hasGlob then "fine_plain_g" else "fine_plain"} {f}.checked (by kernel_rfl) (by kernel_rfl) {hplArg} hp rfl ha hM ({f}.stays{allApps}{roomA}) {h0Arg} hB k\n\n"
  else
    out := out ++ s!"    ∃ ans, Heard {f}.fn.u base s ans ∧ {fineTy} ans := by\n  kernel_exact A64Safe.{if hasGlob then "fine_ask_g" else "fine_ask"} {f}.checked (by kernel_rfl) {hplArg} hp rfl ha hM ({f}.stays{allApps}{roomA}) {h0Arg} hB hs k\n\n"
  out := out ++ s!"#print axioms {f}.outside\n\n"
  return out
where
  proof (a b : String) : String :=
    if b == "" then s!"{a}  out_vc\n"
    else if (b.splitOn "out_off").length ≤ 4 then
      s!"  first\n  |\n{a.replace "  out_" "    out_"}    out_vc\n  |\n{b}    out_vo\n"
    else s!"  first\n  |\n{b}    out_vo\n  |\n{a.replace "  out_" "    out_"}    out_vc\n"
  wdTx : Width → String
    | .w => ".w"
    | .x => ".x"
  ands : Nat → String
    | 0 => "True.intro"
    | n + 1 => s!"⟨rfl, {ands n}⟩"

end A64Safe.OutRow
