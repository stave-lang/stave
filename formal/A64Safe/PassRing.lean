import A64Safe.PassText
import A64Safe.PassLoop

set_option autoImplicit false

namespace A64Safe.Pass

open A64 A64Run A64Run.Emit A64Run.OutPlan A64Safe.OutRow A64Run.Print

inductive Form where
  | arg (i : Nat)
  | from_ (c i : Nat)
  deriving DecidableEq, Repr, Inhabited

def Form.at_ : Form → Nat
  | .arg i | .from_ _ i => i

def Form.of (f : Form) (v : Nat) : Nat :=
  match f with
  | .arg _ => v
  | .from_ c _ => c - v

def Form.tx (f : Form) (v : String) : String :=
  match f with
  | .arg _ => s!"{v}.toNat"
  | .from_ c _ => s!"({c} - {v}.toNat)"

def Form.tm : Form → Need.Tm
  | .arg i => .arg i
  | .from_ c i => .sub (.lit c) (.arg i)

def Form.tmTx : Form → String
  | .arg i => s!"(.arg {i})"
  | .from_ c i => s!"(.sub (.lit {c}) (.arg {i}))"

inductive Rel where
  | eq | lt | le | pos | more
  deriving DecidableEq, Repr, Inhabited

structure Knows1 where
  var : Nat
  rel : Rel
  deriving DecidableEq, Repr, Inhabited

def natOf : Val → Nat
  | .w v => v.toNat
  | .x v => v.toNat

def Knows1.says (f : Form) (a : Nat) (vs : Array Val) (k : Knows1) : Bool :=
  let x := natOf (vs.getD k.var (.w 0#32))
  match k.rel with
  | .eq => x == a
  | .lt => f.of x < f.of a
  | .le => f.of x ≤ f.of a
  | .pos => 0 < f.of x
  | .more => 0 < f.of a

def Knows1.tx (f : Form) (a : String) (ps : Array String) (k : Knows1) : String :=
  let x := ps.getD k.var "a"
  match k.rel with
  | .eq => s!"{x}.toNat = {a}.toNat"
  | .lt => s!"{f.tx x} < {f.tx a}"
  | .le => s!"{f.tx x} ≤ {f.tx a}"
  | .pos => s!"0 < {f.tx x}"
  | .more => s!"0 < {f.tx a}"

def roll (s : UInt64) : UInt64 :=
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  s ^^^ (s <<< 17)

def full (s : UInt64) : Mem := fun x => some <| if s % 4 == 0 then 0#8 else if s % 4 == 1 then 0xff#8 else (BitVec.ofNat 8 ((roll (roll (s + UInt64.ofNat x.toNat * 0x9e3779b97f4a7c15 + 1))).toNat / 16777216))

def ease : Move → Move
  | .deal pc g D up as => .deal pc g { D with spans := [], back := .any, apart := [], cells := [], tidy := true } up as
  | m => m

def heard (s : UInt64) : List Answer := (List.range 40).map fun i =>
  let r := roll (roll (s + UInt64.ofNat i * 77 + 5))
  ⟨BitVec.ofNat 64 (if i % 3 == 0 then r.toNat % 5 else r.toNat), 0#64, fun x => ((full r) x).getD 0#8, fun x => ((full (r + 9)) x).getD 0#8⟩

def tryBlk (k : Blk) (as : List Val) (s : UInt64) : List (Nat × List Got) × Option (Nat × List Val) := Id.run do
  let mut q : Now := ⟨as.length, envOf as, full s, heard s, full (s + 3), []⟩
  let mut asked : List (Nat × List Got) := []
  for m in k.moves do
    match m with
    | .deal _ g _ _ gs => asked := asked ++ [(g, gs.map (Given.ev q.ρ))]
    | _ => pure ()
    match (ease m).run q with
    | .ok q' => q := q'
    | .error _ => return (asked, none)
  match k.body.go (rw := .x) (noCalls.on q.M) q.n q.ρ q.z with
  | .ok (.jump h vs _) => return (asked, some (h, vs))
  | _ => return (asked, none)

def litsOf : E → List Nat
  | .lit n => [n]
  | .bin _ a b => litsOf a ++ litsOf b
  | _ => []

def cmpLits : Cnd → List Nat
  | .cmp _ _ a b => litsOf a ++ litsOf b
  | .not c => cmpLits c
  | .and a b => cmpLits a ++ cmpLits b
  | .or a b => cmpLits a ++ cmpLits b
  | _ => []

def progLits : Prog → List Nat
  | .bind _ _ k => progLits k
  | .callT _ _ _ k => progLits k
  | .callP _ _ _ k => progLits k
  | .load _ _ k => progLits k
  | .store _ _ _ _ k | .loadN _ _ k | .storeN _ _ _ _ k => progLits k
  | .ite c a b => cmpLits c ++ progLits a ++ progLits b
  | _ => []

structure Turn where
  name : String
  l : OLifted
  calls : List (Nat × Nat)

def paramsAt (l : OLifted) (h : Nat) : List Width := if h == 0 then l.o.u.sig.args else ((l.o.u.heads[h]?).map (·.params)).getD []

def startFacts (l : OLifted) (f : Form) : Array (List Knows1) :=
  let w := l.o.u.sig.args.getD f.at_ .w
  ((List.range l.blocks.length).map fun h =>
    if h == 0 then [] else
    ⟨0, .more⟩ :: ((paramsAt l h).zipIdx.flatMap fun (w', j) => if w' == w then [⟨j, .eq⟩, ⟨j, .lt⟩, ⟨j, .le⟩, ⟨j, .pos⟩] else [])).toArray

def pickN (s : UInt64) (l : List Nat) : Nat := l.getD (s.toNat / 65536 % (l.length + 1)) (s.toNat / 256 % 4294967296)

def valW (w : Width) (n : Nat) : Val := match w with | .w => .w (BitVec.ofNat 32 n) | .x => .x (BitVec.ofNat 64 n)

structure Bench where
  blks : Array Blk
  l : OLifted
  f : Form
  calls : List (Nat × Nat)
  picks : List Nat
  near : List Nat

def Bench.sweep (t : Bench) (facts : Array (List Knows1)) (seed : UInt64) (count : Nat) (strict : Bool) : Option (Array (List Knows1) × Bool) := Id.run do
  let mut facts := facts
  let mut changed := false
  let mut s := seed
  for i in List.range count do
    s := roll (s + UInt64.ofNat i)
    let a := pickN s t.picks
    for h in List.range t.blks.size do
      let mut vs : List Val := []
      for (w, j) in (paramsAt t.l h).zipIdx do
        s := roll (s + 3)
        let v := if h == 0 && j == t.f.at_ then a else pickN s ([a, a, a - 1, a + 1] ++ t.near)
        vs := vs ++ [valW w v]
      if h == 0 || facts[h]!.all (Knows1.says t.f a vs.toArray) then
        let (asked, next) := tryBlk (t.blks[h]!) vs s
        for (g, gs) in asked do
          if t.calls.any (·.1 == g) && !(t.f.of (argAt gs t.f.at_).num < t.f.of a) then return none
        if let some (h', as') := next then
          let va' := as'.toArray
          let keep := (facts[h']!).filter (Knows1.says t.f a va')
          if keep.length != facts[h']!.length then
            if strict then return none
            facts := facts.set! h' keep
            changed := true
  return some (facts, changed)

def fallsFor (t : Turn) (f : Form) : Option (Array (List Knows1)) := Id.run do
  let c := match f with | .arg _ => 8 | .from_ c _ => c
  let consts := ((t.l.blocks.flatMap fun b => progLits b.body).filter (· < 4294967296)).eraseDups.take 6
  let b : Bench := ⟨t.l.blocks.toArray, t.l, f, t.calls, [0, 1, 2, 3, c - 1, c, c + 1, 17, 100, 2147483648, 4294967295] ++ consts ++ consts.map (· + 1), [0, 1, c, c - 1] ++ consts⟩
  let mut facts := startFacts t.l f
  let mut stable := false
  for round in List.range 16 do
    match b.sweep facts (0x1234567 + UInt64.ofNat round * 7919) 400 false with
    | none => return none
    | some (g, changed) =>
      facts := g
      if !changed then
        stable := true
        break
  if !stable then return none
  for h in List.range facts.size do
    for k in facts[h]! do
      let less := facts.set! h (facts[h]!.filter (· != k))
      if (b.sweep less 0x7654321 400 true).isSome then facts := less
  if (b.sweep facts 0x1357913 3000 true).isSome then return some facts
  return none

def fallTx (f : Form) (a : String) (calls : List (Nat × Nat)) (inv : Nat → List String → String) (p : Prog) : List Move → Names → Nat → String
  | [], ns, n => body p ns n
  | .bind w r :: u, ns, n =>
    let (ns', v) := newVar ns n w
    s!"∀ {v} : {tyOf w}, {rhsTx ns w v r}{fallTx f a calls inv p u ns' (n + 1)}"
  | .load _ l _ :: u, ns, n =>
    let (ns', v) := newVar ns n l.wd
    s!"∀ {v} : {tyOf l.wd}, {fallTx f a calls inv p u ns' (n + 1)}"
  | .store .. :: u, ns, n | .live .. :: u, ns, n => fallTx f a calls inv p u ns n
  | .ask .. :: u, ns, n =>
    let (ns', v) := newVar ns n .x
    let (ns', d) := newVar ns' (n + 1) .x
    s!"∀ {v} {d} : BitVec 64, {fallTx f a calls inv p u ns' (n + 2)}"
  | .deal _ g _ _ as :: u, ns, n =>
    let (ns', v) := newVar ns n .x
    let (ns', d) := newVar ns' (n + 1) .x
    let need := if calls.any (·.1 == g) then match as[f.at_]? with
        | some (.val w e) => s!"{f.tx (tx ns w e)} < {f.tx a}"
        | _ => "False"
      else "True"
    s!"({need}) ∧ (∀ {v} {d} : BitVec 64, {fallTx f a calls inv p u ns' (n + 2)})"
  | .fop w _ _ :: u, ns, n =>
    let (ns', v) := newVar ns n w
    s!"∀ {v} : {tyOf w}, {fallTx f a calls inv p u ns' (n + 1)}"
  | .free :: u, ns, n =>
    let (ns', v) := newVar ns n .x
    s!"∀ {v} : BitVec 64, {fallTx f a calls inv p u ns' (n + 1)}"
where
  body : Prog → Names → Nat → String
  | .ret _, _, _ => "True"
  | .bind w r k, ns, n =>
    let (ns', v) := newVar ns n w
    s!"∀ {v} : {tyOf w}, {rhsTx ns w v r}{body k ns' (n + 1)}"
  | .ite c x y, ns, n => s!"(({cndTx ns c} → {body x ns n}) ∧\n  (¬ ({cndTx ns c}) → {body y ns n}))"
  | .jump h as, ns, _ => inv h (as.map fun (w, e) => tx ns w e)
  | .callT w _ _ k, ns, n | .callP w _ _ k, ns, n | .load w _ k, ns, n =>
    let (ns', v) := newVar ns n w
    s!"∀ {v} : {tyOf w}, {body k ns' (n + 1)}"
  | .store _ _ _ _ k, ns, n | .storeN _ _ _ _ k, ns, n => body k ns n
  | .loadN _ _ k, ns, n =>
    let (ns', v) := newVar ns n .w
    s!"∀ {v} : {tyOf .w}, {body k ns' (n + 1)}"

def fallSrc (t : Turn) (f : Form) (facts : Array (List Knows1)) : String := Id.run do
  let n := t.name
  let l := t.l
  let ws := l.o.u.sig.args
  let bind := String.join (ws.zipIdx.map fun (w, j) => s!" (a{j} : {tyOf w})")
  let bind' := String.join (ws.zipIdx.map fun (w, j) => s!" \{a{j} : {tyOf w}}")
  let app := String.join ((List.range ws.length).map fun j => s!" a{j}")
  let a := s!"a{f.at_}"
  let names (h : Nat) : List String := (List.range (paramsAt l h).length).map fun j => s!"z{j}"
  let inv (h : Nat) (ps : List String) : String :=
    if h == 0 then " ∧ ".intercalate ((ps.zipIdx.map fun (y, j) => s!"{y} = a{j}") ++ ["True"])
    else " ∧ ".intercalate (((facts.getD h []).map (Knows1.tx f a ps.toArray)) ++ ["True"])
  let pat (h : Nat) : String := "[" ++ ", ".intercalate ((names h).zip (paramsAt l h) |>.map fun (y, w) => s!".{if w == .w then "w" else "x"} {y}") ++ "]"
  let hs := List.range l.blocks.length
  let mut out := s!"def {n}.fall{bind} : Nat → List Val → Prop\n"
  for h in hs do out := out ++ s!"  | {h}, {pat h} => {inv h (names h)}\n"
  out := out ++ "  | _, _ => False\n\n"
  for h in hs do
    let ps := names h
    let ns : Names := (ps.zip (paramsAt l h)).zipIdx.map fun ((y, w), i) => (i, ⟨y, w, 2⟩)
    let b := l.blocks.toArray[h]!
    let hbs := String.join ((ps.zip (paramsAt l h)).map fun (y, w) => s!" \{{y} : {tyOf w}}")
    let k := if h == 0 then ps.length else (facts.getD h []).length
    let hn := String.join ((List.range k).map fun i => s!"h{i}, ")
    out := out ++ s!"theorem {n}.fvc{h}{bind'}{hbs} (h : {inv h ps}) :\n  {fallTx f a t.calls inv b.body b.moves ns ps.length} := by\n  obtain ⟨{hn}_⟩ := h\n  out_vc\n\n"
  out := out ++ s!"def {n}.meas : A64Safe.Pass.Meas\n" ++ String.join (t.calls.map fun (g, _) => s!"  | {g} => some {f.tmTx}\n") ++ "  | _ => none\n\n"
  out := out ++ s!"theorem {n}.falls{bind} : ∀ h as, {n}.fall{app} h as → A64Safe.Pass.FallP {n}.meas {f.tx a} ({n}.fall{app}) (blockAt {n}.blocks h) as := by\n  intro h as hi\n  unfold {n}.fall at hi\n  split at hi\n"
  for h in hs do
    let ps := names h
    let rn := if ps.isEmpty then "" else s!"rename_i {" ".intercalate ps}\n    "
    out := out ++ s!"  · {rn}kernel_exact {n}.fvc{h}{String.join ((List.range ws.length).map fun j => s!" (a{j} := a{j})")}{String.join (ps.map fun y => s!" ({y} := {y})")} hi\n"
  return out ++ "  · exact hi.elim\n\n"

structure Member where
  s : Shape
  f : Form
  t : Turn
  said : String
  facts : Array (List Knows1)
  names : List String
  more : List String

def ringName (ms : List Member) : String := (ms.map (·.s.name)).headD ""

def ringDepth (ms : List Member) : Nat := ms.foldl (fun n m => max n m.s.l.o.u.sig.depth) 0

def es (n : Nat) : String := String.join ((List.range n).map fun i => s!" e{i}")

def Member.baseSrc (m : Member) (D : Deal) (ms : List Member) : String :=
  let f := m.s.name
  let u := m.s.l.o.u
  let lens := m.s.lens.map fun l => s!"⟨{Pass.baseSrc l.base}, {tmSrc l.len}⟩"
  s!"def {f}.contract0 : A64Safe.Need.Contract := A64Safe.Pass.ofLens \"{f}\" {ls wS u.sig.args} {m.s.rd} {m.s.wr} [{", ".intercalate lens}]\n\n" ++
  s!"def {f}.cap (b : Nat) : A64Safe.Need.Contract := A64Safe.Pass.capped {f}.contract0 {m.f.tmTx} b\n\n" ++
  s!"def {f}.deal0 : A64Run.Deal := {D.record}\n\n" ++
  s!"def {f}.dealAt (b : Nat) : A64Run.Deal := A64Safe.Pass.aim {m.f.tmTx} b {f}.deal0\n\n" ++
  s!"theorem {f}.madeAt (b : Nat) : A64Safe.Pass.Made ({f}.cap b) {wS u.sig.ret} ({f}.dealAt b) := A64Safe.Pass.made_of (by kernel_rfl)\n\n"

def Member.getsTy (m : Member) (e : String) (stack : String) (b : String) : String :=
  s!"A64Safe.Pass.Gets img {e} {stack} ({m.s.name}.cap {b}) {wS m.s.l.o.u.sig.ret} {ls toString m.s.l.o.u.sig.keep} []"

def Member.nextSrc (m : Member) (i : Nat) (ms : List Member) : String := Id.run do
  let f := m.s.name
  let u := m.s.l.o.u
  let deep := ringDepth ms
  let n := ms.length
  let nm (j : Nat) : String := ((ms[j]?).map (·.s.name)).getD ""
  let xs := m.s.args.zipIdx.filter fun (a, _) => a.size > 0
  let bufT := s!"[{", ".intercalate (xs.map fun (a, j) => s!"(a{j}, {lenTx a})")}]"
  let as := String.join (m.s.args.zipIdx.map fun (_, j) => s!" a{j}")
  let rs := String.join ((List.range xs.length).map fun i => s!" hb{i}")
  let mem (k : Nat) : String := String.join (List.replicate k "(List.mem_cons_of_mem _ ") ++ "List.mem_cons_self" ++ String.join (List.replicate k ")")
  let nh := m.s.args.length
  let init := String.join (List.replicate nh "⟨rfl, ") ++ "True.intro" ++ String.join (List.replicate nh "⟩")
  let hi := ((m.said.splitOn "  have hi : ").getD 1 "").splitOn "\n" |>.headD ""
  let nb := m.s.l.blocks.length
  let mut out := s!"def {f}.deals (b : Nat) : List (Nat × A64Run.Deal) := [{", ".intercalate (m.t.calls.map fun (g, j) => s!"({g}, {nm j}.dealAt b)")}]\n\n"
  out := out ++ s!"theorem {f}.checkedAt (b : Nat) : (A64Safe.Pass.turnO {f}.fn ({f}.deals b)).checkG ({f}.blocks.map (A64Safe.Pass.turnB {f}.meas b)) = true :=\n  A64Safe.Pass.checkG_of (by kernel_rfl) (show A64Safe.Pass.Checks _ _ {nb} from ⟨{String.join (List.replicate nb "by kernel_rfl, ")}trivial⟩) (by kernel_rfl)\n\n"
  out := out ++ s!"theorem {f}.next (b : Nat) (img : Mem) ({(es n).trimAscii} : BitVec 64) (callee data : Nat → BitVec 64) (hb : (b + 1) * {deep} < 2 ^ 64)\n    (hl : Placed img e{i} {f}.fn.u.code callee data) (hd : A64Run.Holds img {f}.fn.u.data data) (hgmap : GMapOk {f}.fn [] data)"
  for (g, j) in m.t.calls do out := out ++ s!" (k{g} : callee {g} = e{j})"
  for j in List.range n do out := out ++ s!" (q{j} : e{j}.toNat % 4 = 0)"
  for (x, j) in ms.zipIdx do out := out ++ s!"\n    (r{j} : {x.getsTy s!"e{j}" s!"(b * {deep})" "b"})"
  out := out ++ s!" :\n    {m.getsTy s!"e{i}" s!"((b + 1) * {deep})" "(b + 1)"} := by\n  intro t as0 ps zs M hT _ hp hw0 ha hM hH\n"
  for (a, j) in m.s.args.zipIdx do
    out := out ++ s!"  obtain ⟨a{j}, as{j + 1}, rfl, hw{j + 1}⟩ := A64Safe.Pass.{if a.wd == .w then "cons_w" else "cons_x"} hw{j}\n"
  out := out ++ s!"  obtain rfl := A64Safe.Pass.cons_nil hw{m.s.args.length}\n"
  out := out ++ s!"  have hr : ∀ b, b ∈ ({bufT} : A64Safe.Bufs) → b.1.toNat + b.2 < 2 ^ 64 := by kernel_exact A64Safe.Pass.lens_room (A64Safe.Pass.capped_base hH) rfl rfl\n"
  for ((a, j), k) in xs.zipIdx do out := out ++ s!"  have hb{k} : a{j}.toNat + {lenTx a} < 2 ^ 64 := hr _ {mem k}\n"
  out := out ++ s!"  have hm : {m.f.tx s!"a{m.f.at_}"} < b + 1 := by kernel_exact A64Safe.Pass.capped_less hH\n"
  out := out ++ s!"  have h64 : {u.sig.depth} + b * {deep} < 2 ^ 64 := by omega\n"
  out := out ++ s!"  have hp1 : Pre img e{i} ({u.sig.depth} + b * {deep}) t := A64Safe.Pass.pre_to hp (by omega) hb\n"
  out := out ++ s!"  have hM1 : Lends img ({u.sig.depth} + b * {deep}) t M := A64Safe.Pass.lends_to hM (by omega) hb\n"
  let tie (g j : Nat) : String := s!"(A64Safe.Pass.own_obeys (k{g} ▸ r{j}) ({nm j}.madeAt b) hp1 hM1 (Nat.le_refl _) h64 (k{g} ▸ q{j}) (A64Safe.Pass.keeps_all (by kernel_rfl)) hT A64Safe.Pass.no_tries (A64Safe.Pass.no_globs rfl) (A64Safe.Pass.quiet_of (by kernel_rfl))), "
  out := out ++ s!"  have hs : Strange img e{i} callee (A64Safe.Pass.turnO {f}.fn ({f}.deals b)) M t := A64Safe.Pass.strange_of (l := {ls (fun p => toString p.1) m.t.calls}) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)\n    ⟨{String.join (m.t.calls.map fun (g, j) => tie g j)}trivial⟩\n"
  out := out ++ s!"  have hi : {hi}\n"
  let keep := if m.s.wr then "(.inr ⟨rfl, by kernel_rfl⟩)" else "(.inl (by kernel_rfl))"
  out := out ++ s!"  have h1 := A64Safe.Pass.gets_next (I := {f}.inv{as}) (J := {f}.fall{as}) (W := {f}.meas) (B := {m.f.tx s!"a{m.f.at_}"}) (bs' := {f}.blocks) (ds := {f}.deals b) hH rfl rfl (A64Safe.Pass.pre_to hp (show {u.sig.depth} ≤ _ by omega) hb) (A64Safe.Pass.lends_to hM (show {u.sig.depth} ≤ _ by omega) hb) {f}.certified (by kernel_rfl) rfl hi rfl ({f}.checkedAt b) (by kernel_rfl)\n    hl hd hgmap rfl (A64Safe.Pass.args_at rfl ha) hs rfl ({f}.stays{as}{rs}) (show {f}.inv{as} 0 _ from {init}) {keep} (by omega) (by kernel_rfl) ({f}.falls{as}) (show {f}.fall{as} 0 _ from {init}) (by kernel_rfl)\n  kernel_exact h1\n\n"
  return out

def Member.ownSrc (m : Member) (i : Nat) (ms : List Member) : String := Id.run do
  let f := m.s.name
  let u := m.s.l.o.u
  let deep := ringDepth ms
  let n := ms.length
  let nm (j : Nat) : String := ((ms[j]?).map (·.s.name)).getD ""
  let xs := m.s.args.zipIdx.filter fun (a, _) => a.size > 0
  let bufT := s!"[{", ".intercalate (xs.map fun (a, j) => s!"(a{j}, {lenTx a})")}]"
  let binds := String.join (m.s.args.zipIdx.map fun (a, j) => s!" (a{j} : {tyOf a.wd})")
  let as := String.join (m.s.args.zipIdx.map fun (_, j) => s!" a{j}")
  let vs := "[" ++ ", ".intercalate (m.s.args.zipIdx.map fun (a, j) => s!".{if a.wd == .w then "w" else "x"} a{j}") ++ "]"
  let rs := String.join ((List.range xs.length).map fun i => s!" hb{i}")
  let nh := m.s.args.length
  let init := String.join (List.replicate nh "⟨rfl, ") ++ "True.intro" ++ String.join (List.replicate nh "⟩")
  let hi := ((m.said.splitOn "  have hi : ").getD 1 "").splitOn "\n" |>.headD ""
  let mut out := s!"theorem {f}.own (b : Nat) (img : Mem) ({(es n).trimAscii} : BitVec 64) (hk : {ringName ms}.ring img{es n}) (hb : (b + 1) * {deep} < 2 ^ 64)\n    (t : State) (hT : A64Safe.Pass.Bare t) (hp : Pre img e{i} ((b + 1) * {deep}) t){binds}\n    (ha : ArgsAt t {vs} {ls toString u.sig.locs})"
  for ((a, j), k) in xs.zipIdx do out := out ++ s!" (hb{k} : a{j}.toNat + {lenTx a} < 2 ^ 64)"
  out := out ++ s!" (hm : {m.f.tx s!"a{m.f.at_}"} < b + 1) (M : Mem)\n    (hM : Lends img ((b + 1) * {deep}) t M) (hB : A64Safe.Covers {bufT} M) :\n    ∃ ans, Heard (A64Safe.Pass.turnO {f}.fn ({f}.deals b)).u e{i} t ans ∧ A64Safe.Safe {f}.fn {f}.marked t {vs} M ans ∧ A64Safe.All.Kept {f}.fn {f}.marked {f}.areas {vs} M ans := by\n"
  out := out ++ s!"  obtain ⟨{String.join ((List.range n).map fun j => s!"r{j}, ")}_⟩ := {ringName ms}.all img{es n} hk b (by omega)\n"
  out := out ++ s!"  obtain ⟨{String.join (ms.zipIdx.map fun (m, i) => s!"⟨c{i}, d{i}, q{i}, hl{i}, hd{i}, hg{i}, {String.join (m.t.calls.map fun (g, _) => s!"k{i}_{g}, ")}_⟩, ")}_⟩ := hk\n"
  out := out ++ s!"  have h64 : {u.sig.depth} + b * {deep} < 2 ^ 64 := by omega\n"
  out := out ++ s!"  have hp1 : Pre img e{i} ({u.sig.depth} + b * {deep}) t := A64Safe.Pass.pre_to hp (by omega) hb\n"
  out := out ++ s!"  have hM1 : Lends img ({u.sig.depth} + b * {deep}) t M := A64Safe.Pass.lends_to hM (by omega) hb\n"
  let tie (g j : Nat) : String := s!"(A64Safe.Pass.own_obeys (k{i}_{g} ▸ r{j}) ({nm j}.madeAt b) hp1 hM1 (Nat.le_refl _) h64 (k{i}_{g} ▸ q{j}) (A64Safe.Pass.keeps_all (by kernel_rfl)) hT A64Safe.Pass.no_tries (A64Safe.Pass.no_globs rfl) (A64Safe.Pass.quiet_of (by kernel_rfl))), "
  out := out ++ s!"  have hs : Strange img e{i} c{i} (A64Safe.Pass.turnO {f}.fn ({f}.deals b)) M t := A64Safe.Pass.strange_of (l := {ls (fun p => toString p.1) m.t.calls}) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)\n    ⟨{String.join (m.t.calls.map fun (g, j) => tie g j)}trivial⟩\n"
  out := out ++ s!"  have hi : {hi}\n"
  out := out ++ s!"  have h1 := A64Safe.Pass.safe_next (I := {f}.inv{as}) (J := {f}.fall{as}) (W := {f}.meas) (B := {m.f.tx s!"a{m.f.at_}"}) (bs' := {f}.blocks) (ds := {f}.deals b) hB (A64Safe.Pass.pre_to hp (show {u.sig.depth} ≤ _ by omega) hb) (A64Safe.Pass.lends_to hM (show {u.sig.depth} ≤ _ by omega) hb) {f}.certified (by kernel_rfl) rfl hi rfl ({f}.checkedAt b) (by kernel_rfl)\n    hl{i} hd{i} hg{i} rfl ha hs ({f}.stays{as}{rs}) (show {f}.inv{as} 0 _ from {init}) (by omega) (by kernel_rfl) ({f}.falls{as}) (show {f}.fall{as} 0 _ from {init}) (by kernel_rfl) (by kernel_rfl)\n  kernel_exact h1\n\n#print axioms {f}.own\n\n"
  return out

def ringSrc (ms : List Member) : String := Id.run do
  let r := ringName ms
  let n := ms.length
  let deep := ringDepth ms
  let one (m : Member) (i : Nat) : String := s!"(∃ callee data : Nat → BitVec 64, e{i}.toNat % 4 = 0 ∧ Placed img e{i} {m.s.name}.fn.u.code callee data ∧ A64Run.Holds img {m.s.name}.fn.u.data data ∧ GMapOk {m.s.name}.fn [] data ∧ {String.join (m.t.calls.map fun (g, j) => s!"callee {g} = e{j} ∧ ")}True)"
  let mut out := s!"def {r}.ring (img : Mem) ({(es n).trimAscii} : BitVec 64) : Prop :=\n  {String.join (ms.zipIdx.map fun (m, i) => one m i ++ " ∧\n  ")}True\n\n"
  out := out ++ s!"theorem {r}.all (img : Mem) ({(es n).trimAscii} : BitVec 64) (hk : {r}.ring img{es n}) (b : Nat) : b * {deep} < 2 ^ 64 →\n    {String.join (ms.zipIdx.map fun (m, i) => m.getsTy s!"e{i}" s!"(b * {deep})" "b" ++ " ∧\n    ")}True := by\n"
  out := out ++ s!"  obtain ⟨{String.join (ms.zipIdx.map fun (m, i) => s!"⟨c{i}, d{i}, q{i}, hl{i}, hd{i}, hg{i}, {String.join (m.t.calls.map fun (g, _) => s!"k{i}_{g}, ")}_⟩, ")}_⟩ := hk\n"
  out := out ++ s!"  induction b with\n  | zero => exact fun _ => ⟨{String.join (List.replicate n "A64Safe.Pass.gets_none, ")}trivial⟩\n  | succ b ih =>\n    intro hr\n    obtain ⟨{String.join ((List.range n).map fun i => s!"r{i}, ")}_⟩ := ih (by omega)\n"
  let qs := String.join ((List.range n).map fun i => s!" q{i}")
  let rs := String.join ((List.range n).map fun i => s!" r{i}")
  out := out ++ s!"    exact ⟨{String.join (ms.zipIdx.map fun (m, i) => s!"{m.s.name}.next b img{es n} c{i} d{i} hr hl{i} hd{i} hg{i}{String.join (m.t.calls.map fun (g, _) => s!" k{i}_{g}")}{qs}{rs},\n      ")}trivial⟩\n\n#print axioms {r}.all\n\n"
  return out

def Member.capSrc (m : Member) (i : Nat) (ms : List Member) (K : Nat) : String :=
  let f := m.s.name
  let r := ringName ms
  let n := ms.length
  let deep := ringDepth ms
  let u := m.s.l.o.u
  let others := (List.range n).filter (· != i)
  let app := String.join ((List.range n).map fun j => if j == i then " entry" else s!" e{j}")
  let ex := if others.isEmpty then "" else s!"∃ {" ".intercalate (others.map fun j => s!"e{j}")} : BitVec 64, "
  let pat := if others.isEmpty then "hr" else s!"⟨{String.join (others.map fun j => s!"e{j}, ")}hr⟩"
  let proj := String.join (List.replicate i ".2") ++ ".1"
  s!"def {f}.contract : A64Safe.Need.Contract := {f}.cap {K}\n\ndef {f}.deal : A64Run.Deal := {f}.dealAt {K}\n\n" ++
  s!"def {f}.tries : Bool := false\n\n" ++
  s!"theorem {f}.made : A64Safe.Pass.Made {f}.contract {wS u.sig.ret} {f}.deal := {f}.madeAt {K}\n\n" ++
  s!"def {f}.linked (img : Mem) (entry : BitVec 64) : Prop := entry.toNat % 4 = 0 ∧ {ex}{r}.ring img{app}\n\n" ++
  s!"theorem {f}.aligned \{img : Mem} \{entry : BitVec 64} : {f}.linked img entry → entry.toNat % 4 = 0 := fun h => h.1\n\n" ++
  s!"theorem {f}.gets (img : Mem) (entry : BitVec 64) (hk : {f}.linked img entry) :\n    A64Safe.Pass.Gets img entry {K * deep} {f}.contract {wS u.sig.ret} {ls toString u.sig.keep} [] {f}.tries := by\n  obtain ⟨_, {pat}⟩ := hk\n  exact ({r}.all img{app} hr {K} (by decide)){proj}\n\n#print axioms {f}.gets\n\n"

end A64Safe.Pass
