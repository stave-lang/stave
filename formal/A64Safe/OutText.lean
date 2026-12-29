import A64Safe.OutPick
import A64Safe.KnowEnd
import A64Safe.KnowText
import A64Safe.ConstVc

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
  | .loadN h o k => s!".loadN {h} {eS o} <|\n{i}{progS i k}"
  | .storeN h n o v k => s!".storeN {h} {n} {eS o} {eS v} <|\n{i}{progS i k}"

def givenS : Given → String
  | .val w e => s!"(.val {wS w} {eS e})"
  | .own n e => s!"(.own {n} {eS e})"

def keyS (g : Nat) : String := if g < regBase then toString g else s!"(regBase + {g - regBase})"

def moveS : Move → String
  | .bind w r => s!".bind {wS w} {rhsS r}"
  | .load pc l a => s!".load {pc} ⟨{mwS l.mw}, {l.sg}, {wS l.wd}⟩ {eS a}"
  | .store pc mw a w v => s!".store {pc} {mwS mw} {eS a} {wS w} {eS v}"
  | .ask pc g => s!".ask {pc} {keyS g}"
  | .deal pc g D up as => s!".deal {pc} {keyS g} {D.text} {up} {ls givenS as}"
  | .live pc a => s!".live {pc} {eS a}"
  | .fop w g as => s!".fop {wS w} {g} {argsS as}"
  | .free (k := b) => s!".free (k := {b})"

def blkS (b : Blk) : String :=
  let ms := if b.moves.isEmpty then "[]" else "[\n      " ++ ",\n      ".intercalate (b.moves.map moveS) ++ "]"
  s!"⟨{ms},\n    {progS "    " b.body}⟩"

structure Tx where
  bufs : List (String × String)
  invs : Nat → List String → String
  fields : Option String := none
  slots : List String := []
  zeros : List (String × String) := []
  live : Option (List (String × String)) := none
  sites : List Nat := []
  tabs : List (String × String) := []
  words : List (String × String) := []
  liveInvs : List (String × String) → Nat → List String → String := fun _ _ _ => ""
  consts : List (String × List (BitVec 8)) := []

def Tx.all (t : Tx) : List (String × String) := t.bufs ++ KnowText.liveBufs (t.live.getD [])

def Tx.held (t : Tx) : List (String × String) := t.tabs ++ if t.fields.isSome then [] else t.words.map fun e => (e.1, "8")

def Tx.ctx (t : Tx) : KnowText.Ctx := ⟨t.bufs, t.slots, t.zeros, t.words⟩

def newVar (ns : Names) (n : Nat) (w : Width) : Names × String := ((n, ⟨s!"v{n}", w, 2⟩) :: ns, s!"v{n}")

def rhsTx (ns : Names) (w : Width) (v : String) : Rhs → String
  | .val e => s!"{v} = {tx ns w e} →\n  "
  | .sel c a b => s!"(({cndTx ns c}) → {v} = {tx ns w a}) → (¬ ({cndTx ns c}) → {v} = {tx ns w b}) →\n  "

def constInT (l : List (String × List (BitVec 8))) (p : Pull) (a v : String) (w : Width) : String :=
  match l with
  | [] => "True"
  | (g, bs) :: t =>
    let es := entries bs p w
    s!"((({a} - {g}).toNat + {p.mw.bytes} ≤ {bs.length} → ({a} - {g}).toNat % {p.mw.bytes} = 0 → {constLeast es} ≤ {v}.toNat ∧ {v}.toNat ≤ {constMost es}) ∧ {constInT t p a v w})"

def offConstsT (l : List (String × List (BitVec 8))) (n : Nat) (a : String) : String :=
  match l with
  | [] => "True"
  | (g, bs) :: t => s!"(({bs.length} ≤ ({a} - {g}).toNat ∧ {n} ≤ ({g} - {a}).toNat) ∧ {offConstsT t n a})"

def pullTx (t : Tx) (ns : Names) (l : Pull) (a : E) (v : String) (w : Width) (k : String) : String :=
  let k := if t.consts.isEmpty then k else s!"{constInT t.consts l (tx ns .x a) v w} → {k}"
  let fit := if l.sg then "" else s!"{v}.toNat < {2 ^ (8 * l.mw.bytes)} → "
  let zeq := if t.zeros.isEmpty || l.mw != .b then "" else s!"{KnowText.zeroEqT t.ctx (tx ns .x a) v w.bits} → "
  let teq := match l, w with
    | ⟨.x, false, .x⟩, .x => if t.tabs.isEmpty then "" else s!"{KnowText.tabNeT t.tabs (tx ns .x a) v} → "
    | _, _ => ""
  let weq := match l, w with
    | ⟨.x, false, .x⟩, .x => if t.words.isEmpty then "" else s!"{KnowText.wordEqT t.words (tx ns .x a) v} → "
    | _, _ => ""
  s!"{withinTx t.all l.mw.bytes (tx ns .x a)} ∧ (∀ {v} : {tyOf w}, {weq}{teq}{fit}{zeq}\n  {k})"

def bodyTx (t : Tx) (ns : Names) (n : Nat) : Prog → String
  | .ret _ => "True"
  | .bind w r k =>
    let (ns', v) := newVar ns n w
    s!"∀ {v} : {tyOf w}, {rhsTx ns w v r}{bodyTx t ns' (n + 1) k}"
  | .ite c a b => s!"(({cndTx ns c} → {bodyTx t ns n a}) ∧\n  (¬ ({cndTx ns c}) → {bodyTx t ns n b}))"
  | .jump h as => match t.live with
    | some g => t.liveInvs g h (as.map fun (w, e) => tx ns w e)
    | none => t.invs h (as.map fun (w, e) => tx ns w e)
  | .callT w _ _ k =>
    let (ns', v) := newVar ns n w
    s!"∀ {v} : {tyOf w}, {bodyTx t ns' (n + 1) k}"
  | .callP w g as k =>
    let (ns', v) := newVar ns n w
    if g < outBase then s!"∀ {v} : {tyOf w}, {bodyTx t ns' (n + 1) k}"
    else match as with
      | (.x, a) :: _ => pullTx t ns (pullOf w (g - outBase)) a v w (bodyTx t ns' (n + 1) k)
      | _ => "False"
  | .load w _ k =>
    let (ns', v) := newVar ns n w
    s!"∀ {v} : {tyOf w}, {bodyTx t ns' (n + 1) k}"
  | .store _ _ _ _ k => bodyTx t ns n k
  | .loadN h _ k =>
    let (ns', v) := newVar ns n .w
    s!"∀ {v} : {tyOf .w}, {v}.toNat < {2 ^ (8 * nBytes h)} → {bodyTx t ns' (n + 1) k}"
  | .storeN _ _ _ _ k => bodyTx t ns n k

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
      | some _ => s!"{KnowText.offTabsT (t.slots.map fun s => (s, "8")) (toString mw.bytes) (tx ns .x a)} ∧ "
      | none => if t.consts.isEmpty then "" else s!"{offConstsT t.consts mw.bytes (tx ns .x a)} ∧ "
    let az := if t.zeros.isEmpty then "" else s!"{KnowText.offZeroT t.ctx (toString mw.bytes) (tx ns .x a)} ∧ "
    let at_ := if t.held.isEmpty then "" else s!"{KnowText.offTabsT t.held (toString mw.bytes) (tx ns .x a)} ∧ "
    s!"{withinTx t.all mw.bytes (tx ns .x a)} ∧ ({ap}{at_}{az}{movesTx t ns n p u})"
  | .ask _ _ :: u =>
    match t.fields, t.zeros with
    | some _, _ | _, _ :: _ => "False"
    | none, [] =>
      let (ns', v) := newVar ns n .x
      let (ns', d) := newVar ns' (n + 1) .x
      s!"∀ {v} {d} : BitVec 64, {movesTx t ns' (n + 2) p u}"
  | .deal pc _ D _ as :: u =>
    let (ns', v) := newVar ns n .x
    let (ns', d) := newVar ns' (n + 1) .x
    if let some g := t.live then
      KnowText.dealLT t.bufs t.zeros t.held t.words g (t.sites.idxOf? pc) (toString n) v d D (as.map fun a => match a with | .val w e => .val w (tx ns w e) | .own _ _ => .own)
        fun g => movesTx { t with live := some g } ns' (n + 2) p u
    else KnowText.dealT t.ctx (toString n) v d D (as.map fun a => match a with | .val w e => .val w (tx ns w e) | .own _ _ => .own) (movesTx t ns' (n + 2) p u)
  | .live _ a :: u => s!"¬ {tx ns .x a} = 0#64 ∧ {movesTx t ns n p u}"
  | .fop w _ _ :: u =>
    let (ns', v) := newVar ns n w
    s!"∀ {v} : {tyOf w}, {movesTx t ns' (n + 1) p u}"
  | .free :: u =>
    let (ns', v) := newVar ns n .x
    s!"∀ {v} : BitVec 64, {movesTx t ns' (n + 1) p u}"

def argName (j : Nat) : String := s!"a{j}"

def bufName (argc : Nat) (b : Nat) (ng : Nat := 0) : String :=
  if b < argc then s!"a{b}" else if b < argc + ng then s!"g{b - argc}" else s!"f{b - argc - ng}"

def liveName (argc ng : Nat) (g : List (String × String)) (b : Nat) : String :=
  match if b < argc + ng then none else g[(b - argc - ng) / 2]? with
  | some (p, n) => if (b - argc - ng) % 2 == 0 then p else n
  | none => bufName argc b ng

def atomTx (argc : Nat) (ps : Array String) (ng : Nat := 0) (g : List (String × String) := []) : Atom → String
  | .par i => s!"{ps[i]!}.toNat"
  | .off i b k => if k == 0 then s!"({ps[i]!} - {liveName argc ng g b}).toNat" else s!"({ps[i]!} + {k}#64 - {liveName argc ng g b}).toNat"
  | .neg i => s!"(0#64 - {ps[i]!}).toNat"
  | .low i => s!"({ps[i]!}.setWidth 32).toNat"
  | .arg j => s!"{liveName argc ng g j}.toNat"

def linTx (argc : Nat) (ps : Array String) (l : Lin) (ng : Nat := 0) (g : List (String × String) := []) : String :=
  let ts := l.ts.map fun (k, a) => if k == 1 then atomTx argc ps ng g a else s!"{k} * {atomTx argc ps ng g a}"
  " + ".intercalate (ts ++ (if l.c != 0 || ts.isEmpty then [toString l.c] else []))

def factTx (argc : Nat) (ps : Array String) (ng : Nat := 0) (g : List (String × String) := []) : Fact → String
  | .eq l r => s!"{linTx argc ps l ng g} = {linTx argc ps r ng g}"
  | .le l r => s!"{linTx argc ps l ng g} ≤ {linTx argc ps r ng g}"
  | .mod l k c => s!"({linTx argc ps l ng g}) % {k} = {c}"
  | .null l r k => s!"({linTx argc ps l ng g} = 0 ∨ {linTx argc ps r ng g} = {k})"

def factsTx (ps : Array String) (fs : List Fact) (argc : Nat := 1000000) (ng : Nat := 0) (g : List (String × String) := []) : String :=
  " ∧ ".intercalate (fs.map (factTx argc ps ng g) ++ ["True"])

def lenTx (a : Arg) (nm : Nat → String := argName) : String :=
  match a.cnt with
  | .none => "0"
  | .lit n => toString (a.size * n)
  | .arg j => if a.size == 1 then s!"{nm j}.toNat" else s!"{a.size} * {nm j}.toNat"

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
  s!"(by intro p hp; simp only [{f}.fields, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with {" | ".intercalate (List.replicate n "rfl")} <;> assumption)"

structure Paper where
  f : String
  s : Study
  globs : List Nat := []
  gmap : List (Nat × Nat × Nat) := []
  tabs : List Nat := []
  words : List (Nat × Nat) := []

def Paper.src (p : Paper) (strange : List String) : String := Id.run do
  let f := p.f
  let s := p.s
  let u := s.l.o.u
  let strange := if strange.isEmpty && s.l.o.free then ["pointer"] else strange
  let origArgs := s.args.take u.sig.args.length
  let argc := origArgs.length
  let args := origArgs.zipIdx
  let fspecs := fieldSpecsOf origArgs
  let asks := s.l.blocks.any fun b => b.moves.any fun m => match m with | .ask .. => true | _ => false
  let deals := s.l.blocks.flatMap fun b => b.moves.filterMap fun m => match m with | .deal _ _ D _ _ => some D | _ => none
  let sites := sitesOf s.l
  let isLive := !sites.isEmpty || !p.tabs.isEmpty || !p.words.isEmpty
  let blocks0 := (List.range sites.length).map fun k => (s!"f{2 * k}", s!"f{2 * k + 1}")
  let useFields := !asks && !fspecs.isEmpty && !isLive
  let hasGlob := !p.globs.isEmpty
  let hasTls := !noTls u.code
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
  let nameAt (j : Nat) : String := if j < argc then argName j else s!"g{j - argc}"
  let lenOf (a : Arg) : String := lenTx a nameAt
  let solid := p.globs.zipIdx.filter fun (sz, _) => sz > 0
  let globBufs := solid.map fun (sz, m) => (s!"g{m}", toString sz)
  let bufs := (ptrs.map fun (a, j) => (argName j, lenOf a)) ++ fieldBufs ++ globBufs
  let hasTexts := args.any fun (a, _) => a.text
  let zeros := if asks || !(hasTexts || deals.any fun D => !D.strs.isEmpty) then [] else
    s.args.zipIdx.filterMap fun (a, j) => if a.text || a.cnt == .lit a.data.length && a.data.getLast? == some 0#8 then some (nameAt j, lenOf a) else none
  let useZeros := !zeros.isEmpty
  let asked := !strange.isEmpty || !dry s.l.blocks
  let consts := if isLive || useFields || useZeros || asked || !hasGlob then [] else
    s.args.zipIdx.filterMap fun (a, j) => if a.fix then some (nameAt j, a.data) else none
  let useConsts := !consts.isEmpty
  let argRoom := (ptrs.map fun (a, j) => s!"{argName j}.toNat + {lenOf a} < 2 ^ 64").zipIdx.map fun (r, i) => (s!"hb{i}", r)
  let fieldRoom := if useFields then fspecs.zipIdx.map fun ((_, _, fs), k) => (s!"hbf{k}", s!"f{k}.toNat + {fieldLenTx fs} < 2 ^ 64") else []
  let liveRoom := (args.filter fun (a, _) => a.live).map fun (_, j) => (s!"hnn{j}", s!"¬ {argName j} = 0#64")
  let textRoom := (args.filter fun (a, _) => a.text).map fun (a, j) => (s!"hzp{j}", s!"0 < {lenOf a}")
  let globRoom := solid.map fun (sz, m) => (s!"hbg{m}", s!"g{m}.toNat + {sz} < 2 ^ 64")
  let hasStores := deals.any (fun D => D.spans.any (·.wr)) || s.l.blocks.any fun b => b.moves.any fun m => match m with | .store .. => true | _ => false
  let beside := deals.any (fun D => !D.apart.isEmpty) || ((useZeros || !p.tabs.isEmpty || !p.words.isEmpty || useFields && !deals.isEmpty) && hasStores)
  let fixedBuf (a : String) : Bool := useConsts && hasStores && consts.any fun c => c.1 == a
  let apartRoom := (bufs.zipIdx.flatMap fun ((a, n), i) => ((bufs.drop (i + 1)).zipIdx.filter fun ((b, _), _) => beside || fixedBuf a || fixedBuf b).map fun ((b, m), j) =>
    (s!"hap{i}_{i + 1 + j}", s!"0 < {n} → 0 < {m} → {n} ≤ ({b} - {a}).toNat ∧ {m} ≤ ({a} - {b}).toNat"))
  let slotRoom := if useFields && hasStores then
    fspecs.zipIdx.map fun ((_, oi, fs), k) =>
      (s!"hsl{k}", s!"8 ≤ (f{k} - ({argName oi} + {fs.off}#64)).toNat ∧ {fieldLenTx fs} ≤ (({argName oi} + {fs.off}#64) - f{k}).toNat")
    else []
  let roomAll := argRoom ++ fieldRoom ++ globRoom ++ slotRoom ++ liveRoom ++ textRoom ++ apartRoom
  let roomH := String.join (roomAll.map fun (nm, r) => s!" ({nm} : {r})")
  let roomA := String.join (roomAll.map fun (nm, _) => s!" {nm}")
  let vs := "[" ++ ", ".intercalate (args.map fun (a, j) => s!"{wdTx a.wd} {argName j}") ++ "]"
  let allBinds := bind ++ fieldBinds ++ globBinds
  let allBinds' := String.join (args.map fun (a, j) => s!" \{{argName j} : {tyOf a.wd}}") ++ fieldBinds' ++ globBinds'
  let allApps := app ++ fieldApps ++ globApps
  let fieldsRef := if useFields then some s!"({f}.fields{app}{fieldApps})" else none
  let globFields := if hasGlob then s!"\n  globs := {ls toString p.globs}\n  gmap := {ls (fun (k, m, off) => s!"({k}, {m}, {off})") p.gmap}" else ""
  let dealsTx := if u.deals.isEmpty then "" else s!"\n    deals := {ls (fun (d : Nat × Deal) => s!"({keyS d.1}, {d.2.text})") u.deals}"
  let outs := if u.outs.isEmpty then "" else s!"\n    outs := {u.outs}"
  let zerosRef := if useZeros then s!" ({f}.zeros{allApps})" else ""
  let mut out := s!"def {f}.fn : OFn where\n  js := {ls toString s.l.o.js}\n  room := {s.l.o.room}{globFields}\n  u := \{\n    code := {wrapWords (u.code.map srcSlot)}\n    sig := {srcSig u.sig}\n    lo := {u.lo}\n    size := {u.size}\n    heads := [\n      {",\n      ".intercalate (u.heads.map srcHead)}]\n    callees := []\n    data := {ls (fun v => s!"0x{hex16 v}#64") u.data}{dealsTx}{outs} }\n\n"
  out := out ++ s!"def {f}.blocks : List Blk :=\n  [{",\n   ".intercalate (s.l.blocks.map blkS)}]\n\n"
  out := out ++ s!"theorem {f}.checked : {f}.fn.{if hasTls then "checkT" else if hasGlob then "checkG" else "check"} {f}.blocks = true := by kernel_rfl\n\n"
  if s.l.blocks.all plainB then
    out := out ++ s!"theorem {f}.whole : {f}.blocks.all A64Safe.plainB = true := by kernel_rfl\n\n"
  out := out ++ s!"def {f}.bufs{allBinds} : A64Safe.Bufs := {ls (fun (p : String × String) => s!"({p.1}, {p.2})") bufs}\n\n"
  if useFields then
    let fentries := fspecs.zipIdx.map fun ((_, oi, fs), k) => s!"({argName oi} + {fs.off}#64, f{k})"
    out := out ++ s!"def {f}.fields{bind}{fieldBinds} : A64Safe.Fields := [{", ".intercalate fentries}]\n\n"
  if useZeros then
    out := out ++ s!"def {f}.zeros{allBinds} : A64Safe.Zeros := {ls (fun (p : String × String) => s!"({p.1}, {p.2})") zeros}\n\n"
  if useConsts then
    out := out ++ s!"def {f}.consts{allBinds} : A64Safe.Consts := {ls (fun (p : String × List (BitVec 8)) => s!"({p.1}, {ls (fun b => s!"{b.toNat}#8") p.2})") consts}\n\n"
  if isLive then
    let tabBufs := globBufs.filter fun (n, _) => p.tabs.any fun j => n == s!"g{j}"
    out := out ++ s!"def {f}.tabs{allBinds} : A64Safe.Fix :=\n  ⟨{ls (fun (p : String × String) => s!"({p.1}, {p.2})") tabBufs}, {ls (fun (p : Nat × Nat) => s!"(g{p.1}, g{p.2})") p.words}⟩\n\n"
  let hs := List.range s.l.blocks.length
  let names (h : Nat) : List String :=
    if h == 0 then (args.map fun (_, j) => s!"y{j}") ++ (p.globs.zipIdx.map fun (_, m) => s!"yg{m}")
    else (s.l.names.toArray[h]!)
  let wids (h : Nat) : List Width :=
    if h == 0 then u.sig.args ++ List.replicate p.globs.length .x
    else (u.heads.toArray[h]!).params
  let allArgName (j : Nat) : String := if j < argc then argName j else s!"g{j - argc}"
  let zeroed (g : List (String × String)) : List String := if isLive then g.flatMap fun (x, n) => [s!"{x} = 0#64", s!"{n} = 0#64"] else []
  let firstOf (g : List (String × String)) (ps : List String) : String :=
    let rhs := (args.map fun (_, j) => argName j) ++ (p.globs.zipIdx.map fun (_, m) => s!"g{m}")
    " ∧ ".intercalate ((ps.zip rhs).map (fun (y, x) => s!"{y} = {x}") ++ zeroed g ++ ["True"])
  let factOf (h : Nat) (ps : List String) : String :=
    if h == 0 then firstOf blocks0 ps
    else factsTx ps.toArray s.facts[h]! argc p.globs.length blocks0
  let liveFacts (g : List (String × String)) (h : Nat) (ps : List String) : String :=
    if h == 0 then firstOf g ps else factsTx ps.toArray s.facts[h]! argc p.globs.length g
  let ptrs' (h : Nat) (ps : List String) : String :=
    if h == 0 then (if useFields || isLive then "  subst_vars\n" else "") else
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
  let livePat := ls (fun (p : String × String) => s!"({p.1}, {p.2})") blocks0
  let liveVars := blocks0.flatMap fun (p, n) => [p, n]
  let liveBinds := String.join (liveVars.map fun x => s!" \{{x} : BitVec 64}")
  out := out ++ s!"def {f}.inv{allBinds} : {if isLive then "A64Safe.Live → " else ""}Nat → List Val → Prop\n"
  for h in hs do out := out ++ s!"  | {if isLive then livePat ++ ", " else ""}{h}, {pat h} => {factOf h (names h)}\n"
  out := out ++ s!"  | {if isLive then "_, " else ""}_, _ => False\n\n"
  let t : Tx := ⟨bufs, factOf, fieldsRef, if useFields then fspecs.map (fun (_, oi, fs) => s!"({argName oi} + {fs.off}#64)") else [], zeros,
    if isLive then some blocks0 else none, sites, globBufs.filter fun (n, _) => p.tabs.any fun j => n == s!"g{j}", if useFields then fspecs.zipIdx.map (fun ((_, oi, fs), k) => (s!"({argName oi} + {fs.off}#64)", s!"f{k}")) else p.words.map fun (j, k) => (s!"g{j}", s!"g{k}"), liveFacts, consts⟩
  for h in hs do
    let ps := names h
    let ns : Names := (ps.zip (wids h)).zipIdx.map fun ((y, w), i) => (i, ⟨y, w, 2⟩)
    let b := s.l.blocks.toArray[h]!
    let hbs := String.join (((names h).zip (wids h)).map fun (y, w) => s!" \{{y} : {tyOf w}}")
    let nf := if h == 0 then args.length + p.globs.length + (zeroed blocks0).length else s.facts[h]!.length
    let hn := String.join ((List.range nf).map fun i => s!"h{i}, ")
    out := out ++ s!"theorem {f}.vc{h}{allBinds'}{roomH}{if isLive then liveBinds else ""}{hbs}{if isLive then s!" (hg : {KnowText.goodT bufs blocks0})" else ""} (h : {factOf h ps}) :\n  {movesTx t ns ps.length b.body b.moves} := by\n  obtain ⟨{hn}_⟩ := h\n{if isLive then proofL (ptrs' h ps) (offs h ps) else proof (ptrs' h ps) (offs h ps)}\n"
  let fieldArg := (if useFields then s!" ({f}.fields{app}{fieldApps})" else if useZeros then " []" else "") ++ zerosRef
  let siteList := ls (fun (p : Nat × Nat) => s!"({p.1}, {p.2})") sites.zipIdx
  let liveZ := if useZeros then s!"({f}.zeros{allApps})" else "[]"
  if isLive then
    out := out ++ s!"theorem {f}.stays{allBinds}{roomH} : ∀ γ h as, A64Safe.LiveOk ({f}.bufs{allApps}) γ → {f}.inv{allApps} γ h as → A64Safe.BlkL ({f}.bufs{allApps}) {liveZ} ({f}.tabs{allApps}) {siteList} ({f}.inv{allApps}) (blockAt {f}.blocks h) γ as := by\n  intro γ h as hg hi\n  unfold {f}.inv at hi\n  split at hi\n"
  else
    out := out ++ s!"theorem {f}.stays{allBinds}{roomH} : ∀ h as, {f}.inv{allApps} h as → A64Safe.{if useConsts then s!"BlkC ({f}.bufs{allApps}) ({f}.consts{allApps})" else s!"BlkP ({f}.bufs{allApps})"} ({f}.inv{allApps}) (blockAt {f}.blocks h) as{fieldArg} := by\n  intro h as hi\n  unfold {f}.inv at hi\n  split at hi\n"
  for h in hs do
    let ps := names h
    let baseNames := (args.map fun (p : Arg × Nat) => argName p.2) ++
      (if useFields then fspecs.zipIdx.map fun (_, k) => s!"f{k}" else []) ++
      (p.globs.zipIdx.map fun (_, m) => s!"g{m}") ++ (if isLive then liveVars else []) ++ ps
    let given := String.join (baseNames.map fun y => s!" ({y} := {y})")
    out := out ++ s!"  · {let all := (if isLive then liveVars else []) ++ ps; if all.isEmpty then "" else s!"rename_i{String.join (all.map fun y => " " ++ y)}\n    "}kernel_exact {f}.vc{h}{given}{roomA}{if isLive then " hg" else ""} hi\n"
  out := out ++ "  · exact hi.elim\n\n"
  let ty := s!"({ls (fun (p : String × String) => s!"({p.1}, {p.2})") bufs} : A64Safe.Bufs)"
  let fieldHyps := if useFields then String.join (fspecs.zipIdx.map fun ((_, oi, fs), k) => s!" (hf{k} : dwordAt M ({argName oi} + {fs.off}#64) = some f{k})") else if useConsts then s!" (hc : A64Safe.ConstsHold ({f}.consts{allApps}) M)" else ""
  let zeroHyp := if useZeros then s!" (hz : A64Safe.ZerosHold{zerosRef} M)" else ""
  let tabHyp := if p.tabs.isEmpty && p.words.isEmpty then "" else s!" (ht : A64Safe.Tables ({f}.tabs{allApps}) M) (hk : A64Safe.Kept ({f}.tabs{allApps}) s)"
  let mark := zeroHyp ++ tabHyp ++ if strange.isEmpty then "" else s!" (hs : Strange img base callee {f}.fn M s)"
  let gmapHyp := if hasGlob then s!" (hgmap : GMapOk {f}.fn {globList} data)" else ""
  let gmapHyp := if hasTls then s!"{gmapHyp} (htl : TlsAt {f}.fn.u {globList} {f}.fn.gmap s)" else gmapHyp
  let hplArg := if hasGlob then s!"⟨data, hl, hd, hgmap⟩" else s!"⟨data, hl, hd⟩"
  let fineTy := if hasGlob then s!"A64Safe.FineG {f}.fn {f}.blocks s {vs} {globList} M k" else s!"A64Safe.Fine {f}.fn {f}.blocks s {vs} M k"
  let h0Arg := s!"(show {firstOf (blocks0.map fun _ => ("(0#64 : BitVec 64)", "(0#64 : BitVec 64)")) ((args.map fun (_, j) => argName j) ++ (p.globs.zipIdx.map fun (_, m) => s!"g{m}"))} from {ands (args.length + p.globs.length + (zeroed blocks0).length)})"
  out := out ++ s!"theorem {f}.outside (img : Mem) (base : BitVec 64) (callee : Nat → BitVec 64) (data : Nat → BitVec 64)\n    (hl : Placed img base {f}.fn.u.code callee data) (hd : Holds img {f}.fn.u.data data) (s : State) (hp : Pre img base {u.sig.depth} s){allBinds}\n    (ha : ArgsAt s {vs} {ls toString u.sig.locs}){roomH}{gmapHyp} (M : Mem) (hM : Lends img {u.sig.depth} s M)\n    (hB : A64Safe.Covers {ty} M){fieldHyps}{mark} (k : Nat) :\n"
  let gTail := if hasGlob then "_g" else ""
  let hF := if useFields then fieldsProof f fspecs.length else "A64Safe.no_fields"
  let hs := if strange.isEmpty then "(A64Safe.no_calls (by kernel_rfl))" else "hs"
  if isLive then
    let hZ := if useZeros then "hz" else "A64Safe.no_zeros"
    out := out ++ s!"    ∃ ans, Heard {f}.fn.u base s ans ∧ {fineTy} ans := by\n  kernel_exact A64Safe.fine_live{gTail} {sites.length} {f}.checked (by kernel_rfl) {hplArg} hp rfl ha hM ({f}.stays{allApps}{roomA}) {h0Arg} hB {hZ} {if p.tabs.isEmpty && p.words.isEmpty then "A64Safe.no_tables A64Safe.kept_nil" else "ht hk"} {hs} k\n\n"
  else if hasTls then
    let hZ := if useZeros then "hz" else "A64Safe.no_zeros"
    if !asked then
      out := out ++ s!"    {fineTy} [] := by\n  kernel_exact A64Safe.fine_zeros_t {f}.checked (by kernel_rfl) (by kernel_rfl) {hplArg} hp rfl ha hM ({f}.stays{allApps}{roomA}) {h0Arg} hB {hF} {hZ} htl k\n\n"
    else
      out := out ++ s!"    ∃ ans, Heard {f}.fn.u base s ans ∧ {fineTy} ans := by\n  kernel_exact A64Safe.fine_deal_t {f}.checked (by kernel_rfl) {hplArg} hp rfl ha hM ({f}.stays{allApps}{roomA}) {h0Arg} hB {hF} {hZ} {hs} htl k\n\n"
  else if useZeros || useFields && asked then
    let hZ := if useZeros then "hz" else "A64Safe.no_zeros"
    if !asked then
      out := out ++ s!"    {fineTy} [] := by\n  kernel_exact A64Safe.fine_zeros{gTail} {f}.checked (by kernel_rfl) (by kernel_rfl) {hplArg} hp rfl ha hM ({f}.stays{allApps}{roomA}) {h0Arg} hB {hF} {hZ} k\n\n"
    else
      out := out ++ s!"    ∃ ans, Heard {f}.fn.u base s ans ∧ {fineTy} ans := by\n  kernel_exact A64Safe.fine_deal{gTail} {f}.checked (by kernel_rfl) {hplArg} hp rfl ha hM ({f}.stays{allApps}{roomA}) {h0Arg} hB {hF} {hZ} {hs} k\n\n"
  else if useFields then
    out := out ++ s!"    {fineTy} [] := by\n  kernel_exact A64Safe.{if hasGlob then "fine_plain_fields_g" else "fine_plain_fields"} {f}.checked (by kernel_rfl) (by kernel_rfl) {hplArg} hp rfl ha hM ({f}.stays{allApps}{roomA}) {h0Arg} hB {fieldsProof f fspecs.length} k\n\n"
  else if useConsts then
    out := out ++ s!"    {fineTy} [] := by\n  kernel_exact A64Safe.fine_const_g {f}.checked (by kernel_rfl) (by kernel_rfl) {hplArg} hp rfl ha hM ({f}.stays{allApps}{roomA}) {h0Arg} hB hc k\n\n"
  else if !asked then
    out := out ++ s!"    {fineTy} [] := by\n  kernel_exact A64Safe.{if hasGlob then "fine_plain_g" else "fine_plain"} {f}.checked (by kernel_rfl) (by kernel_rfl) {hplArg} hp rfl ha hM ({f}.stays{allApps}{roomA}) {h0Arg} hB k\n\n"
  else
    out := out ++ s!"    ∃ ans, Heard {f}.fn.u base s ans ∧ {fineTy} ans := by\n  kernel_exact A64Safe.{if hasGlob then "fine_ask_g" else "fine_ask"} {f}.checked (by kernel_rfl) {hplArg} hp rfl ha hM ({f}.stays{allApps}{roomA}) {h0Arg} hB {hs} k\n\n"
  out := out ++ s!"#print axioms {f}.outside\n\n"
  return out
where
  proofL (a b : String) : String :=
    if b == "" then s!"{a}  out_live\n"
    else s!"  first\n  |\n{a.replace "  out_" "    out_"}    out_live\n  |\n{b}    out_vo\n  |\n{b}    out_live\n"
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
