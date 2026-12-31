import A64Safe.HeapFact
import A64Safe.HeapTac

set_option autoImplicit false
set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false

namespace A64Safe.HeapRow

open A64 A64Run A64Run.Plan A64Run.OutPlan A64Run.Emit A64Run.Print A64Safe.Heap
open A64Safe.OutRow (tx cndTx wS mwS eS blkS newVar rhsTx keyS)
open A64Safe.KnowText (GTx askT sizeT pairT backT allT fitDeal)

structure Hushed where
  text : String
  pre : String
  wants : String

structure Tw where
  w : Want
  st : Study1
  strict : Bool
  mes : Option (Array (List Mes1))
  many : Bool := false
  drops : List (Nat × Nat) := []
  ns : List Nat := []
  base : List Blk := []
  hushed : Option Hushed := none

def Tw.d (t : Tw) : Nat := match t.mes with
  | some m => (m.foldl (fun n l => max n l.length) 0)
  | none => 0

def Tw.argc (t : Tw) : Nat := t.w.args.length

def Tw.baseN (t : Tw) (j : Nat) : String := if j < t.argc then s!"a{j}" else s!"g{j - t.argc}"

def Tw.cap (t : Tw) : String := s!"(top + 1208925819614629174706176{String.join ((List.range t.w.ghosts.length).map fun k => s!" + 4096 * n{k}")})"

def Tw.parN (t : Tw) (j : Nat) : String := if j < t.argc then s!"a{j}.toNat" else s!"n{j - t.argc}"

def refTx (t : Tw) (ns : Names) : Ref → String
  | .at e => tx ns .x e
  | .par j => t.baseN j
  | .gh i => s!"z{i}"
  | .cell j r => s!"(g {j} {refTx t ns r})"

def lenTx1 (t : Tw) (b : String) (l : Len) : String :=
  String.join ((l.ts.map fun p => s!"{p.1} * (g {p.2} {b}).toNat + (") ++ (l.ps.map fun p => s!"{p.1} * {t.parN p.2} + (")) ++ toString l.c ++
    String.join (List.replicate (l.ts.length + l.ps.length) ")")

def Tw.bufs (t : Tw) : List (String × String) := t.w.bufIds.map fun j => (t.baseN j, lenTx1 t "" (t.w.lenOf j))

def trapBT (o : Bin) (w : Width) (a b k : String) : String :=
  match o with
  | .udiv => s!"(¬ {b} = 0#{w.bits} ∧ {k})"
  | .sdiv => s!"(¬ {b} = 0#{w.bits} ∧ ¬ ({a} = {2 ^ (w.bits - 1)}#{w.bits} ∧ {b} = {2 ^ w.bits - 1}#{w.bits}) ∧ {k})"
  | .shl | .shr | .sar => s!"({b}.toNat < {w.bits} ∧ {k})"
  | _ => k

def trapET (ns : Names) : E → Width → String → String
  | .lit _, _, k | .var _ _, _, k => k
  | .bin o a b, w, k => trapET ns a w (trapET ns b w (trapBT o w (tx ns w a) (tx ns w b) k))
  | .shi _ a _, w, k | .not a, w, k | .bit _ a, w, k => trapET ns a w k
  | .low a, _, k | .sx a, _, k => trapET ns a .w k
  | .mulh _ a b, _, k => trapET ns a .x (trapET ns b .x k)

def trapCT (ns : Names) : Cnd → String → String
  | .tt, k | .ff, k => k
  | .cmp _ w a b, k | .carry w a b, k | .addOv w a b, k | .subOv w a b, k => trapET ns a w (trapET ns b w k)
  | .bit w a _, k => trapET ns a w k
  | .not c, k => trapCT ns c k
  | .and a b, k | .or a b, k => trapCT ns a (trapCT ns b k)

def trapRT (ns : Names) (w : Width) : Rhs → String → String
  | .val e, k => trapET ns e w k
  | .sel c a b, k => trapCT ns c (trapET ns a w (trapET ns b w k))

def trapLT (ns : Names) : List (Width × E) → String → String
  | [], k => k
  | (w, e) :: t, k => trapET ns e w (trapLT ns t k)

def strictT (t : Tw) (f : String → String) (k : String) : String := if t.strict then f k else k

def Tw.shape (t : Tw) (u : Nat) : Shape := shapeAt t.w.shapes u

def atT (t : Tw) (ns : Names) (A N : String) (k : String) (a : String) : Note → String
  | .buf i => let (p, n) := t.bufs.getD i ("0#64", "0"); s!"({a} - {p}).toNat + {k} ≤ {n}"
  | .obj u b _ => let r := refTx t ns b; s!"((T {u} {r} ∧ rk {r} < {A}) ∧ ({a} - {r}).toNat + {k} ≤ {(t.shape u).size})"
  | .far u i b =>
    let r := refTx t ns b
    let f := (t.shape u).bufs.getD i ⟨0, false, ⟨0, [], []⟩⟩
    let room := s!"({a} - g {f.j} {r}).toNat + {k} ≤ {lenTx1 t r f.len}"
    s!"((T {u} {r} ∧ rk {r} < {A}) ∧ {if f.null then s!"¬ g {f.j} {r} = 0#64 ∧ {room}" else room})"
  | .any u b _ _ _ _ => let r := refTx t ns b; s!"((T {u} {r} ∧ rk {r} < {A}) ∧ ({a} - {r}).toNat + {k} ≤ {(t.shape u).size})"
  | .new b => let r := refTx t ns b; s!"(∃ n : Nat, {N} {r} n ∧ ({a} - {r}).toNat + {k} ≤ n)"

def anyT (t : Tw) (u : Nat) (a r : String) : List Nat → String
  | [] => "False"
  | c :: cs => match (t.shape u).cells[c]? with
    | some (o, .link ..) => s!"({a} = {r} + {o}#64 ∨ {anyT t u a r cs})"
    | _ => "False"

def wideTx (l : Pull) (w : Width) (x : String) : String :=
  let y := match l.sg, l.mw with
    | true, .w => s!"(({x}.setWidth 32).signExtend 64)"
    | true, .h => s!"(({x}.setWidth 16).signExtend 64)"
    | true, .b => s!"(({x}.setWidth 8).signExtend 64)"
    | _, _ => x
  match w with
  | .w => s!"({y}.setWidth 32)"
  | .x => if y != x && l.wd == .w then s!"(({y}.setWidth 32).setWidth 64)" else y

def gotT (t : Tw) (ns : Names) (L : String) (l : Pull) (w : Width) (a v k : String) : Note → String
  | .obj u b (some c) =>
    let r := refTx t ns b
    let known (o : Nat) (k : String) := s!"((rk {r} < {L} ∧ {a} = {r} + {o}#64) ∧\n  ({k}))"
    match (t.shape u).cells[c]? with
    | some (o, .link u' null chain g) =>
      if l.mw == .x && w == .x then
        let k := if null then k else s!"¬ {v} = 0#64 → {k}"
        let k := s!"rk {v} < {if chain then s!"rk {r}" else "top"} → (¬ {v} = 0#64 → T {u'} {v}) → {k}"
        known o (match g with | some j => s!"{v} = g {j} {r} → {k}" | none => k)
      else "False"
    | some (o, .val mw j) =>
      if l.mw == mw then known o s!"{v} = {wideTx l w s!"(g {j} {r})"} → (g {j} {r}).toNat < {2 ^ (8 * mw.bytes)} → {k}" else "False"
    | none => "False"
  | .any u b u' null chain cs =>
    let r := refTx t ns b
    let k := if null then k else s!"¬ {v} = 0#64 → {k}"
    s!"((rk {r} < {L} ∧ {anyT t u a r cs}) ∧\n  (rk {v} < {if chain then s!"rk {r}" else "top"} → (¬ {v} = 0#64 → T {u'} {v}) → {k}))"
  | _ => k

def fitT (l : Pull) (v k : String) : String := if l.sg then k else s!"{v}.toNat < {2 ^ (8 * l.mw.bytes)} → {k}"

def givenT (ns : Names) (as : List Given) : List GTx := as.map fun a => match a with | .val w e => .val w (tx ns w e) | .own _ _ => .own

def trapGT (ns : Names) : List Given → String → String
  | [], k => k
  | .val w e :: t, k => trapET ns e w (trapGT ns t k)
  | .own _ e :: t, k => trapET ns e .x (trapGT ns t k)

def spansT (t : Tw) (ns : Names) (id : Nat) (A N : String) (gs : List GTx) (note : Nat → Note × Keep) (k : String → String) : List Span → Nat → String → String
  | [], _, L => k L
  | p :: ps, j, L =>
    let (nt, how) := note j
    let next (L : String) := spansT t ns id A N gs note k ps (j + 1) L
    let rest := if !p.wr then next L else match nt, how with
      | .obj u b _, .safe =>
        let r := refTx t ns b
        let clr := askT gs [] p fun a n => (t.shape u).cells.foldr (fun (o, c) k => s!"(({a} - {r}).toNat + {n} ≤ {o} ∨ {o + c.bytes} ≤ ({a} - {r}).toNat) ∧ {k}") "True"
        s!"({clr} ∧ {next L})"
      | .any .., _ => "False"
      | _, .safe => next L
      | .obj _ b _, .drop =>
        let r := refTx t ns b
        let L' := s!"L{id}_{j}"
        s!"(∀ {L'} : Nat, ({L'} = {L} ∨ {L'} = rk {r}) → {L'} ≤ {L} → {L'} ≤ rk {r} →\n  {next L'})"
      | _, _ => "False"
    s!"({askT gs [] p fun a n => atT t ns A N n a nt} ∧\n  {rest})"

def dealT1 (t : Tw) (ns : Names) (id : Nat) (v d L A N : String) (D : Deal) (gs : List GTx) (note : Nat → Note × Keep) (k : String → String → String → String) : String :=
  if !fitDeal D gs || !D.strs.isEmpty || !D.cells.isEmpty then "False" else
  spansT t ns id A N gs note (fun L =>
    let after (L A N : String) : String :=
      let L := if D.tidy then L else "0"
      if D.gone then "True" else match D.back with
        | .fresh s =>
          let N' := s!"N{id}"
          let n := sizeT gs [] s
          s!"(∀ {v} {d} : BitVec 64, ∀ {N'} : Blocks1, (∀ (b : BitVec 64) (n : Nat), 0 < n → {N} b n → {N'} b n) → (¬ {v} = 0#64 → {N'} {v} ({n})) →\n  (¬ {v} = 0#64 → {v}.toNat + {n} < 18446744073709551616) → (∀ (b : BitVec 64) (n : Nat), {N} b n → 0 < n → 0 < {n} → ¬ b = {v}) →\n  {k L A N'})"
        | b => s!"(∀ {v} {d} : BitVec 64, {backT gs [] v b}{k L A N})"
    let clears := allT (D.apart.map fun (i, j) => if parted (note i).1 (note j).1 then "True" else pairT gs [] D.spans (i, j))
    let frees := match D.frees with
      | none => after L A N
      | some i => match KnowText.argT gs i, (note D.spans.length).1 with
        | .val .x p, .obj u _ _ =>
          let L' := s!"L{id}_{D.spans.length}"
          let N' := s!"M{id}"
          if !(t.shape u).heap then "False" else
          s!"((true = true ∧ (¬ {p} = 0#64 → T {u} {p} ∧ rk {p} < {A})) ∧\n  (∀ {L'} : Nat, ({L'} = {L} ∨ {L'} = rk {p}) → {L'} ≤ {L} → {L'} ≤ rk {p} → ∀ {N'} : Blocks1, (∀ (b : BitVec 64) (n : Nat), 0 < n → {N} b n → {N'} b n) →\n  {after L' s!"(rk {p})" N'}))"
        | .val .x p, .new _ =>
          let N' := s!"M{id}"
          let need := if noHeap t.w.shapes then s!"(¬ {p} = 0#64 → ∃ n : Nat, {N} {p} n)" else s!"(¬ {p} = 0#64 → ∃ n : Nat, {N} {p} n ∧ 0 < n)"
          s!"({need} ∧\n  (∀ {N'} : Blocks1, (∀ (b : BitVec 64) (n : Nat), ¬ b = {p} → {N} b n → {N'} b n) →\n  {after L A N'}))"
        | _, _ => "False"
    s!"(({clears}) ∧\n  {frees})") D.spans 0 L

def putT (t : Tw) (ns : Names) (L : String) (n : Nat) (mw : MemWidth) (a v : String) (k : String → String) : Note → Keep → String
  | .obj u b _, .safe =>
    let r := refTx t ns b
    (t.shape u).cells.foldr (fun (o, c) k => s!"(({a} - {r}).toNat + {mw.bytes} ≤ {o} ∨ {o + c.bytes} ≤ ({a} - {r}).toNat) ∧ {k}") (k L)
  | .obj _ b _, .drop =>
    let r := refTx t ns b
    let L' := s!"L{n}_"
    s!"(∀ {L'} : Nat, ({L'} = {L} ∨ {L'} = rk {r}) → {L'} ≤ {L} → {L'} ≤ rk {r} → {k L'})"
  | .obj u b (some c), .put =>
    let r := refTx t ns b
    match (t.shape u).cells[c]? with
    | some (o, .link u' null chain _) =>
      let k := s!"rk {v} < {if chain then s!"rk {r}" else "top"} ∧ (¬ {v} = 0#64 → T {u'} {v}) ∧ {k L}"
      s!"{a} = {r} + {o}#64 ∧ {if null then s!"({k})" else s!"¬ {v} = 0#64 ∧ {k}"}"
    | _ => "False"
  | _, _ => k L

def atom1Tx (t : Tw) (ns : Names) (ps : Array String) : Atom1 → String
  | .par i => s!"{ps[i]!}.toNat"
  | .off i g k => s!"({if k == 0 then ps[i]! else s!"{ps[i]!} + {k}#64"} - {regTx g}).toNat"
  | .neg i => s!"(0#64 - {ps[i]!}).toNat"
  | .up i k => s!"({ps[i]!} + {k}#64).toNat"
  | .src j => t.parN j
  | .mul i j => s!"({ps[i]!}.toNat * {t.parN j})"
  | .gv j r => s!"(g {j} {refTx t ns r}).toNat"
  | .size g => match g with
    | .buf i => s!"({lenTx1 t "" (t.w.lenOf i)})"
    | .obj u _ => toString (t.shape u).size
    | .blk _ => "0"
    | .far u i r => s!"({lenTx1 t (refTx t ns r) ((t.shape u).bufs.getD i ⟨0, false, ⟨0, [], []⟩⟩).len})"
where
  regTx : Reg1 → String
    | .buf i => t.baseN i
    | .obj _ r | .blk r => refTx t ns r
    | .far u i r => s!"g {((t.shape u).bufs.getD i ⟨0, false, ⟨0, [], []⟩⟩).j} {refTx t ns r}"

def lin1Tx (t : Tw) (ns : Names) (ps : Array String) (l : Lin1) : String :=
  let ts := l.ts.map fun (k, a) => if k == 1 then atom1Tx t ns ps a else s!"{k} * {atom1Tx t ns ps a}"
  " + ".intercalate (ts ++ (if l.c != 0 || ts.isEmpty then [toString l.c] else []))

def fact1Tx (t : Tw) (ns : Names) (ps : Array String) (L A N : String) : Fact1 → List String
  | .eq l r => [s!"{lin1Tx t ns ps l} = {lin1Tx t ns ps r}"]
  | .le l r => [s!"{lin1Tx t ns ps l} ≤ {lin1Tx t ns ps r}"]
  | .mod l k c => [s!"({lin1Tx t ns ps l}) % {k} = {c}"]
  | .own r u null lv =>
    let x := refTx t ns r
    [if null then s!"(¬ {x} = 0#64 → T {u} {x})" else s!"T {u} {x}", s!"rk {x} < {if lv == 2 then L else if lv == 1 then A else "top"}"]
  | .blk r null n pos =>
    let x := refTx t ns r
    let live := if null then s!"¬ {x} = 0#64 → " else ""
    let m := lin1Tx t ns ps n
    let some_ := match r with | .at _ => !null && !pos | _ => false
    [s!"({live}{if pos then s!"0 < {m} → " else ""}{N} {x} ({m}))", s!"({live}{x}.toNat + {m} < 18446744073709551616)"] ++ if some_ then [s!"0 < {x}.toNat"] else []
  | .alive => []
  | .is i j => [s!"{t.baseN j} = {ps[i]!}"]
  | .less a b => [s!"rk {refTx t ns a} < rk {refTx t ns b}"]
  | .twin i j => [s!"{ps[i]!}.toNat = {ps[j]!}.toNat"]
  | .apart i j => [s!"(¬ (0 < {ps[i]!}.toNat ∧ {ps[i]!}.toNat ≤ {ps[j]!}.toNat ∧ {ps[j]!}.toNat ≤ {ps[i]!}.toNat))"]
  | .there j => [s!"¬ {t.baseN j} = 0#64"]
  | .full => [s!"{L} = top"]

def nsOf (ps : List String) (ws : List Width) : Names := (ps.zip ws).zipIdx.map fun ((y, w), i) => (i, ⟨y, w, 2⟩)

def Tw.wids (t : Tw) (h : Nat) : List Width :=
  if h == 0 then t.st.l.o.u.sig.args ++ List.replicate t.w.globs.length .x else ((t.st.l.o.u.heads.toArray)[h]!).params

def Tw.names (t : Tw) (h : Nat) : List String :=
  if h == 0 then (List.range t.argc).map (s!"y{·}") ++ (List.range t.w.globs.length).map (s!"yg{·}") else (t.st.l.names.toArray)[h]!

def Tw.alive (t : Tw) (h : Nat) : Bool := (t.st.facts[h]!).contains .alive

def Tw.given (t : Tw) : List (Nat × Bool × String) := (t.w.args.zipIdx).filterMap fun ((_, k), j) => match k with
  | .blk _ null => some (j, null, lenTx1 t "" (t.w.lenOf j))
  | _ => none

def factK (t : Tw) (h : Nat) (ps : List String) (L A N : String) : List (Option Nat × String) :=
  if h == 0 then ((ps.zip ((List.range ps.length).map t.baseN)).map fun (y, x) => (none, s!"{y} = {x}")) ++ [(none, s!"{L} = top"), (none, s!"{A} = top")] ++
    t.given.map fun (j, null, n) => (none, s!"({if null then s!"¬ {t.baseN j} = 0#64 → " else ""}{N} {t.baseN j} ({n}))")
  else (if t.alive h then [(none, s!"{A} = top"), (none, s!"{L} ≤ top")] else [(none, s!"{A} ≤ top"), (none, s!"{L} ≤ {A}")]) ++
    (t.st.facts[h]!).zipIdx.flatMap fun (f, k) => if t.drops.contains (h, k) then [] else (fact1Tx t (nsOf ps (t.wids h)) ps.toArray L A N f).map (some k, ·)

def factL (t : Tw) (h : Nat) (ps : List String) (L A N : String) : List String := (factK t h ps L A N).map (·.2)

def factG (t : Tw) (h : Nat) (ps : List String) (L A N : String) : String :=
  " ∧ ".intercalate ((factK t h ps L A N).map (fun (k, s) => match k with | some k => s!"A64Safe.Tag {h} {k} ({s})" | none => s) ++ ["True"])

def factT (t : Tw) (h : Nat) (ps : List String) (L A N : String) : String := " ∧ ".intercalate (factL t h ps L A N ++ ["True"])

def mesL (t : Tw) (h : Nat) (ps : List String) : List String :=
  match t.mes with
  | none => []
  | some m => (m[h]!).map fun x => match x with
    | .const n => toString n
    | .diff a b => s!"({lin1Tx t (nsOf ps (t.wids h)) ps.toArray a} - ({lin1Tx t (nsOf ps (t.wids h)) ps.toArray b}))"
    | .rank r => s!"rk {refTx t (nsOf ps (t.wids h)) r}"

def lxT : Nat → List String → List String → String
  | 0, _, _ => "False"
  | d + 1, xs, ys => s!"({xs.headD "0"} < {ys.headD "0"} ∨ {xs.headD "0"} = {ys.headD "0"} ∧ {lxT d xs.tail ys.tail})"

def smallT (cap : String) : Nat → List String → String
  | 0, _ => "True"
  | d + 1, xs => s!"({xs.headD "0"} < {cap} ∧ {smallT cap d xs.tail})"

def noteAt (t : Tw) (id : Nat) : Note × Keep := (t.st.notes[id]?).getD (.buf 0, .safe)

def bodyT (t : Tw) (h : Nat) (cur : List String) (ns : Names) (n i : Nat) (L A N : String) : Prog → String
  | .ret e => strictT t (trapET ns e t.st.l.o.u.sig.ret) "True"
  | .bind w r k =>
    let (ns', v) := newVar ns n w
    strictT t (trapRT ns w r) s!"∀ {v} : {tyOf w}, {rhsTx ns w v r}{bodyT t h cur ns' (n + 1) i L A N k}"
  | .ite c a b => strictT t (trapCT ns c) s!"(({cndTx ns c} → {bodyT t h cur ns n (i + 1) L A N a}) ∧\n  (¬ ({cndTx ns c}) → {bodyT t h cur ns n (i + 1 + nodes a) L A N b}))"
  | .jump h' as =>
    let xs := as.map fun (w, e) => tx ns w e
    let I := factG t h' xs L A N
    strictT t (trapLT ns as) (match t.d with | 0 => I | d => s!"(({I}) ∧ {lxT d (mesL t h' xs) cur} ∧ {if t.many then smallT t.cap d (mesL t h' xs) else "True"})")
  | .callT w _ as k =>
    let (ns', v) := newVar ns n w
    strictT t (trapLT ns as) s!"∀ {v} : {tyOf w}, {bodyT t h cur ns' (n + 1) i L A N k}"
  | .callP w g as k =>
    if g < outBase then "False" else
    match as with
    | (.x, a) :: _ =>
      let l := pullOf w (g - outBase)
      let (ns', v) := newVar ns n w
      let nt := (noteAt t (h * 1000 + i)).1
      strictT t (trapET ns a .x) s!"({atT t ns A N (toString l.mw.bytes) (tx ns .x a) nt} ∧ (∀ {v} : {tyOf w}, {gotT t ns L l w (tx ns .x a) v (fitT l v (bodyT t h cur ns' (n + 1) (i + 1) L A N k)) nt}))"
    | _ => "False"
  | .load w _ k =>
    let (ns', v) := newVar ns n w
    s!"∀ {v} : {tyOf w}, {bodyT t h cur ns' (n + 1) i L A N k}"
  | .store _ _ _ _ k => bodyT t h cur ns n i L A N k
  | .loadN h1 _ k =>
    let (ns', v) := newVar ns n .w
    s!"∀ {v} : {tyOf .w}, {v}.toNat < {2 ^ (8 * nBytes h1)} → {bodyT t h cur ns' (n + 1) i L A N k}"
  | .storeN _ _ _ _ k => bodyT t h cur ns n i L A N k

def movesT (t : Tw) (h : Nat) (cur : List String) (p : Prog) : List Move → Names → Nat → Nat → String → String → String → String
  | [], ns, n, i, L, A, N => bodyT t h cur ns n i L A N p
  | .bind w r :: u, ns, n, i, L, A, N =>
    let (ns', v) := newVar ns n w
    strictT t (trapRT ns w r) s!"∀ {v} : {tyOf w}, {rhsTx ns w v r}{movesT t h cur p u ns' (n + 1) (i + 1) L A N}"
  | .load _ l a :: u, ns, n, i, L, A, N =>
    let (ns', v) := newVar ns n l.wd
    let nt := (noteAt t (h * 1000 + i)).1
    strictT t (trapET ns a .x) s!"({atT t ns A N (toString l.mw.bytes) (tx ns .x a) nt} ∧ (∀ {v} : {tyOf l.wd}, {gotT t ns L l l.wd (tx ns .x a) v (fitT l v ("\n  " ++ movesT t h cur p u ns' (n + 1) (i + 1) L A N)) nt}))"
  | .store _ mw a w v :: u, ns, n, i, L, A, N =>
    let (nt, how) := noteAt t (h * 1000 + i)
    let x := match w with | .x => tx ns .x v | .w => s!"({tx ns .w v}.setWidth 64)"
    strictT t (fun k => trapET ns a .x (trapET ns v w k)) s!"({atT t ns A N (toString mw.bytes) (tx ns .x a) nt} ∧ ({putT t ns L i mw (tx ns .x a) x (fun L' => "\n  " ++ movesT t h cur p u ns n (i + 1) L' A N) nt how}))"
  | .ask _ _ :: u, ns, n, i, L, A, N =>
    let (ns', v) := newVar ns n .x
    let (ns', d) := newVar ns' (n + 1) .x
    let N' := s!"K{h}_{i}"
    if still t.w.shapes then s!"∀ {v} {d} : BitVec 64, ∀ {N'} : Blocks1, {movesT t h cur p u ns' (n + 2) (i + 1) "0" A N'}" else
    let A' := s!"A{h}_{i}"
    s!"∀ {v} {d} : BitVec 64, ∀ {N'} : Blocks1, ∀ {A'} : Nat, {A'} ≤ {A} → {movesT t h cur p u ns' (n + 2) (i + 1) "0" A' N'}"
  | .deal _ _ D _ as :: u, ns, n, i, L, A, N =>
    let (ns', v) := newVar ns n .x
    let (ns', d) := newVar ns' (n + 1) .x
    strictT t (trapGT ns as) (dealT1 t ns i v d L A N D (givenT ns as) (fun j => noteAt t (subId (h * 1000 + i) j)) fun L A N => movesT t h cur p u ns' (n + 2) (i + 1) L A N)
  | .live _ a :: u, ns, n, i, L, A, N => strictT t (trapET ns a .x) s!"(¬ {tx ns .x a} = 0#64 ∧ {movesT t h cur p u ns n (i + 1) L A N})"
  | .fop w _ as :: u, ns, n, i, L, A, N =>
    let (ns', v) := newVar ns n w
    strictT t (trapLT ns as) s!"∀ {v} : {tyOf w}, {movesT t h cur p u ns' (n + 1) (i + 1) L A N}"
  | .free :: u, ns, n, i, L, A, N =>
    let (ns', v) := newVar ns n .x
    s!"∀ {v} : BitVec 64, {movesT t h cur p u ns' (n + 1) (i + 1) L A N}"

def refS : Ref → String
  | .at e => s!"(.at {eS e})"
  | .par j => s!"(.par {j})"
  | .gh i => s!"(.gh {i})"
  | .cell j r => s!"(.cell {j} {refS r})"

def optS (o : Option Nat) : String := match o with | none => "none" | some n => s!"(some {n})"

def pairsS (l : List (Nat × Nat)) : String := ls (fun p => s!"({p.1}, {p.2})") l

def lenS (l : Len) : String := s!"⟨{l.c}, {pairsS l.ts}, {pairsS l.ps}⟩"

def noteS : Note → String
  | .buf i => s!"(.buf {i})"
  | .obj t b c => s!"(.obj {t} {refS b} {optS c})"
  | .far t i b => s!"(.far {t} {i} {refS b})"
  | .new b => s!"(.new {refS b})"
  | .any t b u n c cs => s!"(.any {t} {refS b} {u} {n} {c} {ls toString cs})"

def keepS : Keep → String
  | .safe => ".safe"
  | .drop => ".drop"
  | .put => ".put"

def cellS : Heap.Cell → String
  | .link t null chain g => s!"(.link {t} {null} {chain} {optS g})"
  | .val mw j => s!"(.val {mwS mw} {j})"

def shapeS (s : Shape) : String := s!"⟨{s.size}, {ls (fun p => s!"({p.1}, {cellS p.2})") s.cells}, {ls (fun f => s!"⟨{f.j}, {f.null}, {lenS f.len}⟩") s.bufs}, {s.heap}, {s.loose}⟩"

def treeS (t : Tw) (h : Nat) : Prog → Nat → String
  | .ret _, _ => ".nil"
  | .bind _ _ k, i | .callT _ _ _ k, i | .load _ _ k, i | .store _ _ _ _ k, i | .loadN _ _ k, i | .storeN _ _ _ _ k, i => treeS t h k i
  | .ite _ a b, i => s!"(.two {treeS t h a (i + 1)} {treeS t h b (i + 1 + nodes a)})"
  | .jump _ _, _ => "(.land [])"
  | .callP _ _ _ k, i => s!"(.one {noteS (noteAt t (h * 1000 + i)).1} .safe {treeS t h k (i + 1)})"

def hintS (t : Tw) (h : Nat) (b : Blk) : String :=
  let one (id : Nat) : String := let (n, k) := noteAt t id; s!"({noteS n}, {keepS k})"
  let l := b.moves.zipIdx.flatMap fun (m, i) => match m with
    | .load .. | .store .. => [one (h * 1000 + i)]
    | .deal _ _ D _ _ => (List.range (D.spans.length + (if D.frees.isSome then 1 else 0))).map fun j => one (subId (h * 1000 + i) j)
    | .bind .. | .ask .. | .live .. | .fop .. | .free => []
  s!"([{", ".intercalate l}], {treeS t h b.body b.moves.length})"

def tieTx (t : Tw) : List (String × String) :=
  t.w.ghosts.zipIdx.flatMap fun (j, k) =>
    match t.w.args[j]?.map (·.2) with
    | none => []
    | some kd =>
      let l := kd.len?.getD {}
      let null := match kd with | .buf _ true | .blk _ true => true | _ => false
      let sgns := l.as.filter (·.2)
      let half (i : Nat) : Nat := match t.w.args[i]? with | some (.w, _) => 2 ^ 31 | _ => 2 ^ 63
      let live := if null then s!"¬ a{j} = 0#64 → " else ""
      let sum := if l.as.isEmpty then toString l.c else s!"{l.m} * ({" * ".intercalate (l.as.map fun a => s!"a{a.1}.toNat")}) + {l.c}"
      [(s!"ht{k}", s!"{live}{String.join (sgns.map fun a => s!"a{a.1}.toNat < {half a.1} → ")}n{k} = {sum}")] ++
        (if null then [(s!"hz{k}", s!"a{j} = 0#64 → n{k} = 0")] else []) ++
        sgns.map fun a => (s!"hs{k}_{a.1}", s!"{live}{half a.1} ≤ a{a.1}.toNat → n{k} = {l.c}")

def lawTx (t : Tw) : List (String × String × String) :=
  let pairs := (t.w.args.filterMap fun (_, k) => match k.len? with | some ⟨_, [(a, _), (b, _)], _⟩ => some (a, b) | _ => none).eraseDups
  pairs.flatMap (fun (a, b) =>
    (s!"hc{a}_{b}", s!"a{b}.toNat * a{a}.toNat = a{a}.toNat * a{b}.toNat", "(Nat.mul_comm _ _)") ::
      (match t.w.args[a]?, t.w.args[b]? with
        | some (.w, _), some (.w, _) => [(s!"hm{a}_{b}", s!"a{a}.toNat * a{b}.toNat < 2 ^ 64", s!"(A64Safe.mul_w a{a} a{b})")]
        | _, _ => [])) ++
  (t.w.shapes.zipIdx.flatMap fun (s, u) => s.cells.filterMap fun (o, c) => match c with
    | .val mw j => if mw == .x then none else
      some (s!"hv{u}_{j}", s!"∀ x : BitVec 64, T {u} x → (g {j} x).toNat < {2 ^ (8 * mw.bytes)}", s!"(hS.val_lt {u} {o} {j} {mwS mw} rfl)")
    | _ => none) ++
  [("hZ", "rk 0#64 = 0", "hS.fixed.zero"), ("hT", "∀ (t : Nat) (x : BitVec 64), T t x → rk x < top", "(fun t x h => hS.fixed.rank t x h)"), ("hN", "∀ (t : Nat) (x : BitVec 64), T t x → 0 < rk x", "(fun t x h => hS.fixed.pos t x h)")]

def roomTx (t : Tw) : List (String × String) :=
  let args := t.w.args.zipIdx.flatMap fun ((_, k), j) =>
    let n := lenTx1 t "" (t.w.lenOf j)
    match k with
    | .buf _ _ | .blk _ _ => [(s!"hb{j}", s!"a{j}.toNat + {n} < 2 ^ 64")]
    | .obj u null => [(s!"ha{j}", if null then s!"¬ a{j} = 0#64 → T {u} a{j}" else s!"T {u} a{j}"), (s!"hr{j}", s!"rk a{j} < top")]
    | .arr u _ => [(s!"hb{j}", s!"a{j}.toNat + {n} < 2 ^ 64"),
        (s!"ha{j}", s!"∀ x : BitVec 64, (x - a{j}).toNat % {(t.shape u).size} = 0 → (x - a{j}).toNat < {n} → T {u} x")]
    | _ => []
  let globs := t.w.globs.zipIdx.map fun (sz, m) => (s!"hbg{m}", s!"g{m}.toNat + {sz} < 2 ^ 64")
  let fars := t.w.shapes.zipIdx.flatMap fun (s, u) => s.bufs.zipIdx.map fun (f, i) =>
    (s!"hw{u}_{i}", s!"∀ x : BitVec 64, T {u} x → {if f.null then s!"¬ g {f.j} x = 0#64 → " else ""}(g {f.j} x).toNat + ({lenTx1 t "x" f.len}) < 2 ^ 64")
  let full := t.w.shapes.zipIdx.flatMap fun (s, u) => s.bufs.zipIdx.filterMap fun (f, i) =>
    if f.null && !(f.len.ts.isEmpty && f.len.ps.isEmpty) && f.len.c == 0 then some (s!"hn{u}_{i}", s!"∀ x : BitVec 64, T {u} x → 0 < {lenTx1 t "x" f.len} → ¬ g {f.j} x = 0#64") else none
  tieTx t ++ args ++ globs ++ fars ++ full ++ [("hP", "0 < top")]

def offsT (t : Tw) (h : Nat) (ps : List String) : String :=
  if h == 0 then "" else
  let is := (t.st.facts[h]!).filterMap fun f => match f with | .is i j => some (i, t.baseN j) | _ => none
  let ps := ps.zipIdx.map fun (p, i) => (is.lookup i).getD p
  let facts := (t.st.facts[h]!).flatMap fun f => match f with | .eq l r | .le l r => (l.ts ++ r.ts).map (·.2) | .mod l _ _ => l.ts.map (·.2) | _ => []
  let uses (g : Reg1) (i : Nat) : Bool := match g with | .buf _ => false | .obj _ r | .far _ _ r | .blk r => Ref.uses i r
  let l := (facts.filterMap fun a => match a with | .off i g _ => some (i, g) | _ => none).eraseDups
  let l := (l.map (·.1)).eraseDups.filterMap fun i => (l.find? (·.1 == i)).map fun (_, g) => (i, g)
  String.join (l.map fun (i, g) => if uses g i then "" else s!"  heap_off {ps.toArray[i]!} ({regS ps g})\n")
where
  regS (ps : List String) : Reg1 → String
    | .buf i => t.baseN i
    | .obj _ r | .blk r => refTx t (nsOf ps (t.wids h)) r
    | .far u i r => s!"g {((t.shape u).bufs.getD i ⟨0, false, ⟨0, [], []⟩⟩).j} {refTx t (nsOf ps (t.wids h)) r}"

def srcT (f : String) (t : Tw) (gmap : List (Nat × Nat × Nat)) (strange : Bool) : String := Id.run do
  let u := t.st.l.o.u
  let blocks := t.st.l.blocks
  let wdTx (w : Width) : String := wS w
  let args := u.sig.args.zipIdx
  let world := [("T", "Nat → BitVec 64 → Prop"), ("g", "Nat → BitVec 64 → BitVec 64"), ("rk", "BitVec 64 → Nat"), ("top", "Nat")]
  let vars := world ++ (args.map fun (w, j) => (s!"a{j}", tyOf w)) ++ (List.range t.w.globs.length).map (fun m => (s!"g{m}", "BitVec 64")) ++ (List.range t.w.ghosts.length).map fun k => (s!"n{k}", "Nat")
  let binds := String.join (vars.map fun (n, ty) => s!" ({n} : {ty})")
  let binds' := String.join (vars.map fun (n, ty) => s!" \{{n} : {ty}}")
  let app := String.join (vars.map fun (n, _) => " " ++ n)
  let rooms := roomTx t
  let roomH := String.join (rooms.map fun (n, r) => s!"\n    ({n} : {r})")
  let laws := lawTx t
  let lawH := String.join (laws.map fun (n, r, _) => s!"\n    ({n} : {r})")
  let roomA := String.join (rooms.map fun (n, _) => " " ++ n)
  let lawA := String.join (laws.map fun (n, _, _) => " " ++ n)
  let lawP := String.join (laws.map fun (_, _, p) => " " ++ p)
  let globList := ls (fun m => s!"g{m}") (List.range t.w.globs.length)
  let hasGlob := !t.w.globs.isEmpty
  let globFields := if hasGlob then s!"\n  globs := {ls toString t.w.globs}\n  gmap := {ls (fun (k, m, off) => s!"({k}, {m}, {off})") gmap}" else ""
  let dealsTx := if u.deals.isEmpty then "" else s!"\n    deals := {ls (fun (d : Nat × Deal) => s!"({keyS d.1}, {d.2.text})") u.deals}"
  let once_ := !t.ns.isEmpty
  let still := if t.hushed.isSome then s!"(A64Safe.Chk.hush {f}.blocks)" else s!"{f}.blocks"
  let run := if once_ then s!"(A64Safe.Chk.onces {ls toString t.ns} {still})" else still
  let outs := if u.outs.isEmpty then "" else s!"\n    outs := {u.outs}"
  let mut out := s!"def {f}.fn : OFn where\n  js := {ls toString t.st.l.o.js}\n  room := {t.st.l.o.room}{globFields}\n  u := \{\n    code := {wrapWords (u.code.map srcSlot)}\n    sig := {srcSig u.sig}\n    lo := {u.lo}\n    size := {u.size}\n    heads := [\n      {",\n      ".intercalate (u.heads.map srcHead)}]\n    callees := []\n    data := {ls (fun v => s!"0x{hex16 v}#64") u.data}{dealsTx}{outs} }\n\n"
  out := out ++ s!"def {f}.blocks : List Blk :=\n  [{",\n   ".intercalate ((if once_ || t.hushed.isSome then t.base else blocks).map blkS)}]\n\n"
  out := out ++ s!"theorem {f}.checked : {f}.fn.checkG {f}.blocks = true := by kernel_rfl\n\n"
  out := out ++ s!"def {f}.shapes : List Shape :=\n  [{",\n   ".intercalate (t.w.shapes.map shapeS)}]\n\n"
  out := out ++ s!"def {f}.hints : Hints :=\n  [{",\n   ".intercalate (blocks.zipIdx.map fun (b, h) => hintS t h b)}]\n\n"
  let par := (List.range t.argc).map (fun j => s!"a{j}.toNat") ++ (List.range t.w.ghosts.length).map fun k => s!"n{k}"
  let bases := (args.map fun ((w, j) : Width × Nat) => if w == .x then s!"a{j}" else "0#64") ++ (List.range t.w.globs.length).map fun m => s!"g{m}"
  let bufL := ", ".intercalate (t.bufs.map fun (p, n) => s!"({p}, {n})")
  out := out ++ s!"def {f}.env{binds} : Env1 :=\n  ⟨[{bufL}], {f}.shapes, T, g, rk, top, [{", ".intercalate par}], [{", ".intercalate bases}]⟩\n\n"
  let hs := List.range blocks.length
  let pat (h : Nat) : String := "[" ++ ", ".intercalate ((t.names h).zip (t.wids h) |>.map fun (y, w) => s!"{wdTx w} {y}") ++ "]"
  out := out ++ s!"def {f}.inv{binds} (h : Nat) (as : List Val) (_ : List (BitVec 64)) (L A : Nat) (N : Blocks1) : Prop :=\n  match h, as with\n"
  for h in hs do out := out ++ s!"  | {h}, {pat h} => {factT t h (t.names h) "L" "A" "N"}\n"
  out := out ++ "  | _, _ => False\n\n"
  if t.d > 0 then
    out := out ++ s!"def {f}.mes{binds} (h : Nat) (as : List Val) (_ : List (BitVec 64)) : List Nat :=\n  match h, as with\n"
    for h in hs do out := out ++ s!"  | {h}, {pat h} => [{", ".intercalate (mesL t h (t.names h))}]\n"
    out := out ++ "  | _, _ => []\n\n"
  out := out ++ s!"def {f}.plan{binds} : Plan :=\n  ⟨{f}.env{app}, {f}.inv{app}, {t.strict}, {wS u.sig.ret}, {t.d}, {if t.d > 0 then s!"{f}.mes{app}" else "fun _ _ _ => []"}, {t.many}, {if t.many then t.cap else "0"}⟩\n\n"
  for h in hs do
    let ps := t.names h
    let b := blocks.toArray[h]!
    let fs := factL t h ps "L" "A" "N"
    let hbs := String.join ((ps.zip (t.wids h)).map fun (y, w) => s!" \{{y} : {tyOf w}}")
    let eqs := if h == 0 then ps.length + 2 else if t.alive h then 1 else 0
    let hn := String.join ((List.range fs.length).map fun i => if i < eqs || ((fs.toArray[i]!).splitOn " " |>.length) == 3 && ps.any fun p => fs.toArray[i]!.endsWith (" = " ++ p) then "rfl, " else s!"h{i}, ")
    out := out ++ s!"theorem {f}.vc{h}{binds'}{roomH}{lawH}{hbs} \{L A : Nat} \{N : Blocks1}\n    (h : {factT t h ps "L" "A" "N"}) :\n  {movesT t h (mesL t h ps) b.body b.moves (nsOf ps (t.wids h)) ps.length 0 "L" "A" "N"} := by\n  obtain ⟨{hn}_⟩ := h\n{offsT t h ps}  heap_vc\n\n"
  out := out ++ s!"theorem {f}.stays{binds}{roomH}{lawH} : ∀ h as Z L A N, {f}.inv{app} h as Z L A N →\n    BlkH ({f}.plan{app}) (blockAt {run} h) (hintAt {f}.hints h) h as Z L A N := by\n  intro h as Z L A N hi\n  unfold {f}.inv at hi\n  split at hi\n"
  for h in hs do
    let ps := t.names h
    let given := String.join (((vars.map (·.1)) ++ ps ++ ["L", "A", "N"]).map fun y => s!" ({y} := {y})")
    out := out ++ s!"  · {if ps.isEmpty then "" else s!"rename_i{String.join (ps.map fun y => " " ++ y)}\n    "}kernel_exact {f}.vc{h}{given}{roomA}{lawA} hi\n"
  out := out ++ "  · exact hi.elim\n\n"
  let vs := "[" ++ ", ".intercalate (args.map fun (w, j) => s!"{wdTx w} a{j}") ++ "]"
  let heapy := !noHeap t.w.shapes || !t.given.isEmpty
  let own0 := if t.given.isEmpty then "(fun _ _ => False)" else s!"(fun b n => {" ∨ ".intercalate (t.given.map fun (j, null, n) => s!"({if null then s!"¬ a{j} = 0#64 ∧ " else ""}b = a{j} ∧ n = {n})")})"
  let at0 := t.given.zipIdx.map fun ((_, null, _), k) =>
    let core := if null then "⟨h0, rfl, rfl⟩" else "⟨rfl, rfl⟩"
    let core := if k + 1 == t.given.length then core else s!"(Or.inl {core})"
    let core := (List.range k).foldl (fun c _ => s!"(Or.inr {c})") core
    if null then s!"(fun h0 => {core})" else core
  let top := s!" (img : Mem) (base : BitVec 64) (callee : Nat → BitVec 64) (data : Nat → BitVec 64)\n    (hl : Placed img base {f}.fn.u.code callee data) (hd : Holds img {f}.fn.u.data data) (s : State) (hp : Pre img base {u.sig.depth} s)\n   {binds}{roomH}\n    (ha : ArgsAt s {vs} {ls toString u.sig.locs}){if hasGlob then s!" (hgmap : GMapOk {f}.fn {globList} data)" else ""} (M : Mem) (hM : Lends img {u.sig.depth} s M){if heapy then " (H : HeapB)" else ""}\n    (hS : Shaped ({f}.env{app}) {own0} M {if heapy then "H" else "[]"})"
  let gm := if hasGlob then "hgmap" else s!"(no_globs (o := {f}.fn) (data := data) rfl rfl)"
  let zero := (List.replicate (t.argc + t.w.globs.length + 2) "rfl") ++ at0
  let h0 := s!"(show {factT t 0 ((List.range (t.argc + t.w.globs.length)).map t.baseN) "top" "top" own0} from {String.join (zero.map fun p => s!"⟨{p}, ")}True.intro{String.join (zero.map fun _ => "⟩")})"
  let same := s!"(P := {f}.plan{app}) (N := {own0}) {f}.checked"
  if let some q := t.hushed then
    let H := if heapy then "H" else "[]"
    let all := if hasGlob then s!"({vs} ++ {globList}.map Val.x)" else vs
    let preTx := s!"\n    (hpre : A64Safe.meets {all} {q.pre} = true)"
    let same := s!"(o := {f}.fn) (as := {vs}) (gs := {globList}) (P := {f}.plan{app}) (N := {own0}) {f}.hushed {f}.silent rfl hpre {f}.checked"
    out := out ++ q.text ++ s!"theorem {f}.hushed : Hushes {f}.fn.u.sig.ret {t.argc + t.w.globs.length} {run} {f}.blocks := {if once_ then "hushes_once (by kernel_rfl) rfl" else "hushes"}\n\n"
    if strange then
      let strangeTx := s!" (hs : Strange img base callee {f}.fn M s{if heapy then " H" else ""})"
      if t.d > 0 && t.strict && t.many then
        out := out ++ s!"theorem {f}.settled{top}{strangeTx}{preTx} :\n    WholeC base {f}.fn {f}.blocks {q.wants} s {vs} {globList} M {H} := by\n  kernel_exact whole_ask_calm_h {same} rfl ⟨data, hl, hd, {gm}⟩ hp rfl ha hM rfl (Nat.succ_ne_zero _) rfl rfl (by kernel_rfl) ({f}.stays{app}{roomA}{lawP}) {h0} hS hs\n\n#print axioms {f}.settled\n\n"
      return out ++ s!"theorem {f}.outside{top}{strangeTx}{preTx} (k : Nat) :\n    ∃ ans, Heard {f}.fn.u base s ans ∧ FineC {f}.fn {f}.blocks {q.wants} s {vs} {globList} M {H} k ans := by\n  kernel_exact outside_ask_calm_h {same} rfl ⟨data, hl, hd, {gm}⟩ hp rfl ha hM rfl ({f}.stays{app}{roomA}{lawP}) {h0} hS hs k\n\n#print axioms {f}.outside\n\n"
    out := out ++ s!"theorem {f}.outside{top}{preTx} (k : Nat) :\n    A64Safe.FineG {f}.fn {f}.blocks s {vs} {globList} M k [] := by\n  kernel_exact outside_calm_h {same} rfl rfl ⟨data, hl, hd, {gm}⟩ hp rfl ha hM rfl ({f}.stays{app}{roomA}{lawP}) {h0} hS k\n\n#print axioms {f}.outside\n\n"
    if t.d > 0 && t.strict then
      out := out ++ s!"theorem {f}.settled{top}{preTx} :\n    Whole {f}.fn {f}.blocks s {vs} {globList} M := by\n  kernel_exact whole_calm_h {same} rfl rfl ⟨data, hl, hd, {gm}⟩ hp rfl ha hM rfl (Nat.succ_ne_zero _) rfl (by kernel_rfl) ({f}.stays{app}{roomA}{lawP}) {h0} hS\n\n#print axioms {f}.settled\n\n"
    return out
  if strange then
    let fine := if heapy then s!"A64Safe.Heap.FineH {f}.fn {f}.blocks s {vs} {globList} M H" else s!"A64Safe.FineG {f}.fn {f}.blocks s {vs} {globList} M"
    let strangeTx := s!" (hs : Strange img base callee {f}.fn M s{if heapy then " H" else ""})"
    if t.d > 0 && t.strict && t.many then
      out := out ++ s!"theorem {f}.settled{top}{strangeTx} :\n    WholeAsk base {f}.fn {f}.blocks s {vs} {globList} M {if heapy then "H" else "[]"} := by\n  kernel_exact {if once_ then "whole_ask_once_h" else "whole_ask_h"} {same} rfl ⟨data, hl, hd, {gm}⟩ hp rfl ha hM rfl (Nat.succ_ne_zero _) rfl rfl (by kernel_rfl) ({f}.stays{app}{roomA}{lawP}) {h0} hS hs\n\n#print axioms {f}.settled\n\n"
    out := out ++ s!"theorem {f}.outside{top}{strangeTx} (k : Nat) :\n    ∃ ans, Heard {f}.fn.u base s ans ∧ {fine} k ans := by\n  kernel_exact {if once_ then "outside_ask_once_h" else "outside_ask_h"} {same} rfl ⟨data, hl, hd, {gm}⟩ hp rfl ha hM rfl ({f}.stays{app}{roomA}{lawP}) {h0} hS hs k\n\n#print axioms {f}.outside\n\n"
  else
    out := out ++ s!"theorem {f}.outside{top} (k : Nat) :\n    A64Safe.FineG {f}.fn {f}.blocks s {vs} {globList} M k [] := by\n  kernel_exact {if once_ then "outside_once_h" else "outside_h"} {same} rfl rfl ⟨data, hl, hd, {gm}⟩ hp rfl ha hM rfl ({f}.stays{app}{roomA}{lawP}) {h0} hS k\n\n#print axioms {f}.outside\n\n"
    if t.d > 0 && t.strict then
      out := out ++ s!"theorem {f}.settled{top} :\n    Whole {f}.fn {f}.blocks s {vs} {globList} M := by\n  kernel_exact {if once_ then "whole_once_h" else "whole_h"} {same} rfl rfl ⟨data, hl, hd, {gm}⟩ hp rfl ha hM rfl (Nat.succ_ne_zero _) rfl (by kernel_rfl) ({f}.stays{app}{roomA}{lawP}) {h0} hS\n\n#print axioms {f}.settled\n\n"
  return out

end A64Safe.HeapRow
