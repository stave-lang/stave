import A64Safe.GiveVc
import A64Safe.PassText

set_option autoImplicit false

namespace A64Safe.Give

open A64 A64Run A64Run.Plan A64Run.OutPlan A64Run.Emit A64Run.Print A64Safe.OutRow A64Safe.Pass

def tmS : Need.Tm → String
  | .lit n => s!"(.lit {n})"
  | .arg i => s!"(.arg {i})"
  | .mul a b => s!"(.mul {tmS a} {tmS b})"
  | .sub a b => s!"(.sub {tmS a} {tmS b})"
  | _ => "(.lit 0)"

def tmT : Need.Tm → String
  | .lit n => toString n
  | .arg i => s!"a{i}.toNat"
  | .mul a b => s!"({tmT a} * {tmT b})"
  | .sub a b => s!"({tmT a} - {tmT b})"
  | _ => "0"

def tmN (c : Cx) : Need.Tm → Nat
  | .lit n => n
  | .arg i => natOf (c.as.getD i default)
  | .mul a b => tmN c a * tmN c b
  | .sub a b => tmN c a - tmN c b
  | _ => 0

def retS : Need.Ret → String
  | .num lo hi => s!"(.num {tmS lo} {tmS hi})"
  | .into p lo hi null => s!"(.into {p} {tmS lo} {tmS hi} {null})"
  | _ => ".any"

def baseN (argc : Nat) (l : Lens) : Nat := match l.base with
  | .arg i => i
  | .glob k => argc + k
  | _ => 0

def baseT (l : Lens) : String := match l.base with
  | .arg i => s!"a{i}"
  | .glob k => s!"g{k}"
  | _ => "a0"

def claimT (ls : List Lens) (q : Need.Ret) (r : String) : String :=
  match q with
  | .num lo hi => s!"({tmT lo} ≤ {r}.toNat ∧ {r}.toNat ≤ {tmT hi})"
  | .into p lo hi null =>
    let d := s!"({r} - {baseT (nthL ls p)}).toNat"
    let t := s!"({tmT lo} ≤ {d} ∧ {d} ≤ {tmT hi})"
    if null then s!"({r} = 0#64 ∨ {t})" else t
  | _ => "True"

def says (argc : Nat) (ls : List Lens) (q : Need.Ret) (c : Cx) (r : Nat) : Bool :=
  match q with
  | .num lo hi => tmN c lo ≤ r && r ≤ tmN c hi
  | .into p lo hi null =>
    let d := (BitVec.ofNat 64 r - BitVec.ofNat 64 (natOf (c.as.getD (baseN argc (nthL ls p)) default))).toNat
    (null && r == 0) || (tmN c lo ≤ d && d ≤ tmN c hi)
  | _ => true

def zxT (ns : Names) (rw : Width) (e : E) : String := match rw with
  | .w => s!"({tx ns .w e}.setWidth 64)"
  | .x => tx ns .x e

def tellTx (rw : Width) (inv : Nat → List String → String) (cl : String → String) : Prog → Names → Nat → String
  | .ret e, ns, _ => cl (zxT ns rw e)
  | .bind w r k, ns, n =>
    let (ns', v) := newVar ns n w
    s!"∀ {v} : {tyOf w}, {rhsTx ns w v r}{tellTx rw inv cl k ns' (n + 1)}"
  | .ite c a b, ns, n => s!"(({cndTx ns c} → {tellTx rw inv cl a ns n}) ∧\n  (¬ ({cndTx ns c}) → {tellTx rw inv cl b ns n}))"
  | .jump h as, ns, _ => inv h (as.map fun (w, e) => tx ns w e)
  | .callT w _ _ k, ns, n | .load w _ k, ns, n =>
    let (ns', v) := newVar ns n w
    s!"∀ {v} : {tyOf w}, {tellTx rw inv cl k ns' (n + 1)}"
  | .callP w g _ k, ns, n =>
    let (ns', v) := newVar ns n w
    let fit := if g < outBase then "" else fitT (pullOf w (g - outBase)) v
    s!"∀ {v} : {tyOf w}, {fit}{tellTx rw inv cl k ns' (n + 1)}"
  | .store _ _ _ _ k, ns, n | .storeN _ _ _ _ k, ns, n => tellTx rw inv cl k ns n
  | .loadN h _ k, ns, n =>
    let (ns', v) := newVar ns n .w
    s!"∀ {v} : {tyOf .w}, {v}.toNat < {2 ^ (8 * nBytes h)} → {tellTx rw inv cl k ns' (n + 1)}"
where
  fitT (l : Pull) (v : String) : String := if l.sg then "" else s!"{v}.toNat < {2 ^ (8 * l.mw.bytes)} → "

def afterTx (k : Names → Nat → String) : List Move → Names → Nat → String
  | [], ns, n => k ns n
  | .bind w r :: u, ns, n =>
    let (ns', v) := newVar ns n w
    s!"∀ {v} : {tyOf w}, {rhsTx ns w v r}{afterTx k u ns' (n + 1)}"
  | .load _ l _ :: u, ns, n =>
    let (ns', v) := newVar ns n l.wd
    s!"∀ {v} : {tyOf l.wd}, {tellTx.fitT l v}{afterTx k u ns' (n + 1)}"
  | .store .. :: u, ns, n | .live .. :: u, ns, n => afterTx k u ns n
  | .ask .. :: u, ns, n =>
    let (ns', v) := newVar ns n .x
    let (ns', d) := newVar ns' (n + 1) .x
    s!"∀ {v} {d} : BitVec 64, {afterTx k u ns' (n + 2)}"
  | .deal _ _ D _ as :: u, ns, n =>
    let (ns', v) := newVar ns n .x
    let (ns', d) := newVar ns' (n + 1) .x
    let gs := as.map fun a => match a with | .val w e => KnowText.GTx.val w (tx ns w e) | .own _ _ => .own
    let said := if D.strs.isEmpty && D.cells.isEmpty && KnowText.fitDeal D gs then KnowText.backT gs [] v D.back else ""
    s!"∀ {v} {d} : BitVec 64, {said}{afterTx k u ns' (n + 2)}"
  | .fop w _ _ :: u, ns, n =>
    let (ns', v) := newVar ns n w
    s!"∀ {v} : {tyOf w}, {afterTx k u ns' (n + 1)}"
  | .free :: u, ns, n =>
    let (ns', v) := newVar ns n .x
    s!"∀ {v} : BitVec 64, {afterTx k u ns' (n + 1)}"

inductive Seen1 where
  | none
  | lost
  | jump
  | ret (c : Cx) (r : Nat)

def try1 (s : Study) (facts : Array (List OutRow.Fact)) (h : Nat) (fs : List OutRow.Fact) : R Seen1 := do
  let some (c, as) ← gen s h fs | return .none
  let ps := if h == 0 then c.provs.take c.bArg else provsOfAtoms s.atoms[h]!
  let q0 := aimAt s (← OutRow.below 4) (startMach c (← rnd) false)
  let (x, q) ← goBlk true s.l.o.u.sig.ret s.l.blocks.toArray[h]! as.toList q0 ps
  if q.halt.isSome then return .none
  match x with
  | .jump h' as' _ => return if facts[h']!.all fun f => f.holds c as'.toArray then .jump else .lost
  | .ret r => return .ret c r
  | .stuck _ => return .none

def real (s : Study) (tries : Nat) : R (Array (Cx × Nat)) := do
  let bs := s.l.blocks.toArray
  let mut out := #[]
  if s.seen[0]!.isEmpty then return out
  for _ in [0:tries] do
    let some (c, _) ← gen s 0 [] | continue
    let mut q := startMach c (← rnd)
    let mut h := 0
    let mut as := c.as.take c.bArg
    let mut ps := c.provs.take c.bArg
    for _ in [0:200] do
      let (x, q') ← goBlk false s.l.o.u.sig.ret bs[h]! as { q with tr := #[] } ps
      q := q'
      if q.halt.isSome then break
      match x with
      | .ret r =>
        out := out.push (c, r)
        break
      | .stuck _ => break
      | .jump h' as' ps' =>
        h := h'
        as := as'
        ps := ps'
  return out

def off1 (argc : Nat) (l : Lens) (c : Cx) (r : Nat) : Nat := (BitVec.ofNat 64 r - BitVec.ofNat 64 (natOf (c.as.getD (baseN argc l) default))).toNat

def strictly (d : Nat) (H : Need.Tm) (p : Nat) (null : Bool) : Need.Ret :=
  if d == 0 then .into p (.lit 0) H null else .into p (.sub (.lit d) H) (.sub H (.lit d)) null

def cands (argc : Nat) (ls : List Lens) (nums : List Nat) (rw : Width) (xs : Array (Cx × Nat)) : List Need.Ret := Id.run do
  if xs.size < 8 then return []
  let mut out : List Need.Ret := []
  let nz := xs.filter fun (_, r) => r != 0
  if rw == .x && nz.size ≥ 4 then
    for (l, p) in ls.zipIdx do
      let ds := nz.map fun (c, r) => off1 argc l c r
      let null := xs.any fun (c, r) => r == 0 && natOf (c.as.getD (baseN argc l) default) != 0
      if ds.all (· < 2 ^ 27) && nz.any fun (c, _) => natOf (c.as.getD (baseN argc l) default) != 0 then
        let hi := ds.foldl max 0
        match l.len with
        | .lit _ => out := out ++ [.into p (.lit 0) (.lit hi) null]
        | H =>
          if hi ≤ 64 then out := out ++ [.into p (.lit 0) (.lit hi) null]
          let left : Array Int := (nz.zip ds).map fun ((c, _), d) => ((tmN c H : Nat) : Int) - (d : Int)
          let lo : Int := left.foldl min 4096
          if lo ≥ 0 then out := out ++ [strictly lo.toNat H p null]
    if !out.isEmpty then return out
  for k in nums do
    if xs.all fun (c, r) => r == tmN c (.arg k) then return [.num (.arg k) (.arg k)]
  let hi := xs.foldl (fun n (_, r) => max n r) 0
  let lo := xs.foldl (fun n (_, r) => min n r) (2 ^ 64)
  let loTm : Need.Tm := if lo ≥ 1 then .lit lo else .lit 0
  for k in nums do
    if xs.all fun (c, r) => r ≤ tmN c (.arg k) then
      let hiTm := if xs.all fun (c, r) => r < tmN c (.arg k) || r == 0 then Need.Tm.sub (.arg k) (.lit 1) else .arg k
      out := out ++ [.num loTm hiTm]
      if lo ≥ 1 then out := out ++ [.num (.lit 0) hiTm]
  if hi ≤ 65536 then
    out := out ++ [.num loTm (.lit hi)]
    if lo ≥ 1 then out := out ++ [.num (.lit 0) (.lit hi)]
  return out

def loose1 (argc : Nat) (ls : List Lens) (q : Need.Ret) (c : Cx) (r : Nat) : Option Need.Ret :=
  match q with
  | .into p lo hi null =>
    let l := nthL ls p
    if r == 0 && !null then some (.into p lo hi true) else
    let d := off1 argc l c r
    match hi with
    | .lit k => if d ≤ 4 * k + 4096 then some (.into p lo (.lit d) null) else none
    | .sub H (.lit _) => if d ≤ tmN c H then some (strictly (tmN c H - d) H p null) else none
    | _ => none
  | .num (.lit a) (.sub (.arg k) _) => if r ≤ tmN c (.arg k) then some (.num (.lit (min a r)) (.arg k)) else none
  | .num (.lit a) (.arg k) => if r ≤ tmN c (.arg k) then some (.num (.lit (min a r)) (.arg k)) else none
  | .num (.lit a) (.lit k) => if r ≤ 4 * k + 4096 && r ≤ 65536 then some (.num (.lit (min a r)) (.lit (max k r))) else none
  | .num lo (.sub (.arg k) _) => if r ≤ tmN c (.arg k) then some (.num lo (.arg k)) else none
  | .num lo (.lit k) => if r ≤ 4 * k + 4096 && r ≤ 65536 then some (.num lo (.lit (max k r))) else none
  | _ => none

def holds1 (argc : Nat) (ls : List Lens) (s : Study) (facts : Array (List OutRow.Fact)) (h : Nat) (fs : List OutRow.Fact) (q : Need.Ret) (n : Nat) : R Bool := do
  for _ in [0:n] do
    match ← try1 s facts h fs with
    | .lost => return false
    | .ret c r => if !says argc ls q c r then return false
    | _ => pure ()
  return true

def firmly (argc : Nat) (ls : List Lens) (s : Study) (q : Need.Ret) : R (Option Need.Ret) := do
  let hs := List.range s.l.blocks.length
  let mut q := q
  for _ in [0:24] do
    let mut again := false
    for h in hs do
      for _ in [0:1500] do
        match ← try1 s s.facts h s.facts[h]! with
        | .lost => return none
        | .ret c r =>
          if !says argc ls q c r then
            match loose1 argc ls q c r with
            | none => return none
            | some q' =>
              q := q'
              again := true
        | _ => pure ()
    if !again then return some q
  return none

def thin (argc : Nat) (ls : List Lens) (s : Study) (q : Need.Ret) : R Study := do
  let mut s := s
  for r in [0:8] do
    for h in List.range s.l.blocks.length do
      if h != 0 && !(s.seen[h]!).isEmpty then
        for f in s.facts[h]! do
          if rank f == r then
            let fs := s.facts[h]!.filter (· != f)
            if ← holds1 argc ls s (s.facts.set! h fs) h fs q 800 then s := { s with facts := s.facts.set! h fs }
  return s

def factorOf (M k : Nat) : Option Nat :=
  if M == 0 || 2 ^ 32 ≤ M then none else
  let d := (2 ^ k + M - 1) / M
  if d > 1 && 2 ^ k ≤ M * d && (M * d - 2 ^ k) * 2 ^ 32 ≤ 2 ^ k then some d else none

abbrev Muls := List (Nat × Nat × Nat × Bool)

def mulAt (np : Nat) (m : Muls) : E → Option (Nat × Nat × Bool)
  | .bin .mul (.var .w i) (.lit M) => if i < np then some (i, M, true) else none
  | .bin .mul (.lit M) (.var .w i) => if i < np then some (i, M, false) else none
  | .var .x i => m.lookup i
  | _ => none

abbrev Quots := List (Nat × Nat × Bool × Nat)

def seeBind (np n : Nat) (m : Muls) : Rhs → Muls × Quots
  | .val (.shi .lsr e k) => (m, match mulAt np m e with | some (i, M, b) => [(i, M, b, k)] | none => [])
  | .val e => (match mulAt np m e with | some p => (n, p) :: m | none => m, [])
  | _ => (m, [])

def magicB (np : Nat) (m : Muls) : Prog → Nat → Quots
  | .bind _ r k, n => let (m, l) := seeBind np n m r; l ++ magicB np m k (n + 1)
  | .ite _ a b, n => magicB np m a n ++ magicB np m b n
  | .callT _ _ _ k, n | .callP _ _ _ k, n | .load _ _ k, n | .loadN _ _ k, n => magicB np m k (n + 1)
  | .store _ _ _ _ k, n | .storeN _ _ _ _ k, n => magicB np m k n
  | _, _ => []

def magicM (np : Nat) (p : Prog) : Muls → List Move → Nat → Quots
  | m, [], n => magicB np m p n
  | m, .bind _ r :: t, n => let (m, l) := seeBind np n m r; l ++ magicM np p m t (n + 1)
  | m, .store .. :: t, n | m, .live .. :: t, n => magicM np p m t n
  | m, .ask .. :: t, n | m, .deal .. :: t, n => magicM np p m t (n + 2)
  | m, _ :: t, n => magicM np p m t (n + 1)

def magicT (ps : List String) (b : Blk) : String :=
  String.join ((magicM ps.length b.body [] b.moves ps.length).eraseDups.zipIdx.filterMap fun ((i, M, l, k), j) => (factorOf M k).map fun d =>
    s!"  have hm{j} := A64Safe.Give.magic{if l then "L" else "R"} {ps.toArray[i]!} {M}#64 {k} {d} (by decide)\n")

structure Sheet where
  s : Shape
  st : Study
  q : Need.Ret

def Sheet.src (z : Sheet) : String := Id.run do
  let f := z.s.name
  let s := z.st
  let u := s.l.o.u
  let args := z.s.args.zipIdx
  let argc := args.length
  let ng := z.s.globs.length
  let binds := String.join (args.map fun (a, j) => s!" (a{j} : {tyOf a.wd})") ++ gsBind "g" ng
  let binds' := (binds.replace "(" "{").replace ")" "}"
  let apps := String.join (args.map fun (_, j) => s!" a{j}") ++ gsApp "g" ng
  let xs := args.filter fun (a, _) => a.size > 0
  let rooms := (xs.zipIdx.map fun ((a, j), i) => (s!"hb{i}", s!"a{j}.toNat + {lenTx a} < 2 ^ 64")) ++ z.s.globs.zipIdx.map fun (n, m) => (s!"hbg{m}", s!"g{m}.toNat + {n} < 2 ^ 64")
  let roomH := String.join (rooms.map fun (n, t) => s!" ({n} : {t})")
  let roomA := String.join (rooms.map fun (n, _) => s!" {n}")
  let names (h : Nat) : List String := if h == 0 then (args.map fun (_, j) => s!"y{j}") ++ (List.range ng).map fun m => s!"yg{m}" else s.l.names.toArray[h]!
  let wids (h : Nat) : List Width := if h == 0 then u.sig.args ++ List.replicate ng .x else (u.heads.toArray[h]!).params
  let inv (h : Nat) (ps : List String) : String :=
    if h == 0 then " ∧ ".intercalate ((ps.zip ((args.map fun (_, j) => s!"a{j}") ++ (List.range ng).map fun m => s!"g{m}")).map (fun (y, x) => s!"{y} = {x}") ++ ["True"])
    else factsTx ps.toArray s.facts[h]! argc ng
  let wS1 (w : Width) : String := if w == .w then ".w" else ".x"
  let pat (h : Nat) : String := "[" ++ ", ".intercalate ((names h).zip (wids h) |>.map fun (y, w) => s!"{wS1 w} {y}") ++ "]"
  let base (b : Nat) : String := if b < argc then s!"a{b}" else s!"g{b - argc}"
  let same (h : Nat) : List (Nat × Nat) := s.facts[h]!.zipIdx.filterMap fun (f, k) => match f with
    | .eq ⟨[(1, .off i _ 0)], 0⟩ ⟨[], 0⟩ => some (i, k)
    | _ => none
  let hint (word : String) (h : Nat) (ps : List String) : List String := if h == 0 then [] else
    let more := (s.atoms[h]!).toList.filterMap fun a => match a with
      | .off i b 0 => if (same h).any (·.1 == i) then none else some s!"    {word} {ps.toArray[i]!} {base b}\n"
      | _ => none
    if word == "out_off" && more.isEmpty then [] else (same h).map (fun (_, k) => s!"    out_same h{k}\n") ++ more
  let mut out := s!"def {f}.tinv{binds} : Nat → List Val → Prop\n"
  let hs := List.range s.l.blocks.length
  for h in hs do out := out ++ s!"  | {h}, {pat h} => {inv h (names h)}\n"
  out := out ++ "  | _, _ => False\n\n"
  for h in hs do
    let ps := names h
    let ns : Names := (ps.zip (wids h)).zipIdx.map fun ((y, w), i) => (i, ⟨y, w, 2⟩)
    let b := s.l.blocks.toArray[h]!
    let hbs := String.join ((ps.zip (wids h)).map fun (y, w) => s!" \{{y} : {tyOf w}}")
    let k := if h == 0 then argc + ng else s.facts[h]!.length
    let hn := String.join ((List.range k).map fun i => s!"h{i}, ")
    let goal := afterTx (tellTx u.sig.ret inv (claimT z.s.lens z.q) b.body) b.moves ns ps.length
    let one := String.join (hint "out_ptr" h ps) ++ "    out_vc\n"
    let two := "  |\n" ++ (if h == 0 then String.join ((List.range k).map fun i => s!"    subst h{i}\n") else String.join (hint "out_off" h ps)) ++ "    give_vo\n"
    out := out ++ s!"theorem {f}.tc{h}{binds'}{roomH}{hbs} (h : {inv h ps}) :\n  {goal} := by\n  obtain ⟨{hn}_⟩ := h\n{magicT ps b}  first\n  |\n{one}{two}\n"
  let vs := "[" ++ ", ".intercalate (args.map fun (a, j) => s!"{wS1 a.wd} a{j}") ++ "]"
  let lens := ls (fun (l : Lens) => s!"⟨{Pass.baseSrc l.base}, {tmSrc l.len}⟩") z.s.lens
  let gl := ls (fun m => s!"g{m}") (List.range ng)
  out := out ++ s!"theorem {f}.tells{binds}{roomH} : ∀ h as, {f}.tinv{apps} h as → A64Safe.Give.BlkT {wS1 u.sig.ret} ({f}.tinv{apps}) (A64Safe.Give.RetQ {vs} {gl} {lens} {retS z.q}) (blockAt {f}.blocks h) as := by\n  intro h as hi\n  unfold {f}.tinv at hi\n  split at hi\n"
  for h in hs do
    let ps := names h
    let rn := if ps.isEmpty then "" else s!"rename_i {" ".intercalate ps}\n    "
    let given := String.join ((args.map (fun (p : OutRow.Arg × Nat) => s!"a{p.2}") ++ (List.range ng).map (fun m => s!"g{m}") ++ ps).map fun y => s!" ({y} := {y})")
    out := out ++ s!"  · {rn}kernel_exact {f}.tc{h}{given}{roomA} hi\n"
  return out ++ "  · exact hi.elim\n\n"

def cut2 (s a : String) : Option (String × String) := match s.splitOn a with
  | [x, y] => some (x, y)
  | _ => none

def getsOf (s : Shape) (said : String) (ts : List Tie) (q : Need.Ret) : Option String := do
  let f := s.name
  let ng := s.globs.length
  let xs := s.args.filter fun a => a.size > 0
  let apps := String.join ((List.range s.args.length).map fun j => s!" a{j}") ++ gsApp "g" ng
  let rooms := String.join ((List.range xs.length).map fun i => s!" hb{i}") ++ String.join ((List.range ng).map fun m => s!" hbg{m}")
  let nh := s.args.length + ng
  let init := String.join (List.replicate nh "⟨rfl, ") ++ "True.intro" ++ String.join (List.replicate nh "⟩")
  let tell := s!"(by kernel_rfl) ({f}.tells{apps}{rooms}) (show {f}.tinv{apps} 0 _ from {init}) "
  let gs := ls (fun m => s!"g{m}") (List.range ng)
  let (a, b) ← cut2 (s.getsSrc said ts) "hw0 ha hM hH\n"
  let head := a ++ s!"hw0 ha hM hH\n  have hH : {f}.plain.GivenAt ⟨as0, ps, zs, {gs}, M⟩ := hH\n"
  let give := s!"(q := {retS q}) (J := {f}.tinv{apps}) "
  if ts.isEmpty then
    let (x, y) ← cut2 b s!"  kernel_exact A64Safe.Pass.gets_lens (bs' := {f}.blocks) hH rfl rfl hp hM hs.1 (by kernel_rfl) (by kernel_rfl) rfl "
    some (head ++ x ++ s!"  kernel_exact A64Safe.Give.gets_told {give}(bs' := {f}.blocks) hH rfl rfl hp hM hs.1 (by kernel_rfl) (by kernel_rfl) rfl {tell}{y}")
  else
    let (x, y) ← cut2 b "  kernel_exact A64Safe.Pass.gets_nest "
    let (u, v) ← cut2 y s!" hs rfl ({f}.stays"
    some (head ++ x ++ s!"  kernel_exact A64Safe.Give.nest_told {give}{u} hs rfl {tell}({f}.stays{v}")

def withKeeps (l : OLifted) (D : Deal) : Deal :=
  { D with keeps := l.o.u.sig.keep.filter fun r => !A64Run.strangers.contains r && ((1 ≤ r && r ≤ 15) || r == 18 || 64 ≤ r) }

def dealOf1 (s : Shape) (ts : List Tie) (q : Need.Ret) : Option (Deal × String) := do
  let f := s.name
  let D ← dealOf (told s.contract q) s.l.o.u.sig.ret
  if D.back == .any then none else
  let D := withKeeps s.l D
  let t := ((s.dealSrc D ts).replace s!"def {f}.contract : A64Safe.Need.Contract := " s!"def {f}.plain : A64Safe.Need.Contract := ").replace
    s!"def {f}.deal : A64Run.Deal := " s!"def {f}.contract : A64Safe.Need.Contract := A64Safe.Give.told {f}.plain {retS q}\n\ndef {f}.deal : A64Run.Deal := "
  some (D, t)

def tells (r : Req) (s : Shape) (said : String) (ts : List Tie) : List (Deal × String) :=
  let l := s.l
  let args := allArgsL r l
  if !(sitesOf l).isEmpty || !r.tabs.isEmpty || !r.ghosts.isEmpty then [] else
  ((do
    let seen ← drive l args lvls 14 160
    let (_, st, _) ← study l args seen
    let argc := s.args.length
    let nums := ((List.range argc).filter fun i => (s.args[i]?).any fun a => a.size == 0 && !a.fl)
    let xs ← real st 1500
    let mut out : List (Deal × String) := []
    for q in (cands argc s.lens nums l.o.u.sig.ret xs).take 3 do
      if let some q ← firmly argc s.lens st q then
        if let some (D, t) := dealOf1 s ts q then
          if !out.any (·.1 == D) then
            let st' ← thin argc s.lens st q
            if let some g := getsOf s said ts q then
              out := out ++ [(D, t ++ (Sheet.mk s st' q).src ++ g)]
    return out : R (List (Deal × String))).run 0x51f15e5).1

end A64Safe.Give
