import A64Safe.PassText
import A64Safe.PassLoop

set_option autoImplicit false

namespace A64Safe.Pass

open A64 A64Run A64Run.Emit A64Run.OutPlan A64Safe.OutRow A64Run.Print

inductive Form where
  | arg (i : Nat)
  | from_ (c i : Nat)
  | upto (c i : Nat)
  | less (i j : Nat)
  | half (i : Nat)
  | twice (c i : Nat)
  deriving DecidableEq, Repr, Inhabited

def Form.uses : Form → List Nat
  | .arg i | .from_ _ i | .upto _ i | .half i | .twice _ i => [i]
  | .less i j => [i, j]

def Form.of (f : Form) (v : Nat → Nat) : Nat :=
  match f with
  | .arg i | .half i => v i
  | .from_ c i | .twice c i => c - v i
  | .upto c i => c - (c - v i)
  | .less i j => v i - v j

def Form.tx (f : Form) (v : Nat → String) : String :=
  match f with
  | .arg i | .half i => s!"{v i}.toNat"
  | .from_ c i | .twice c i => s!"({c} - {v i}.toNat)"
  | .upto c i => s!"({c} - ({c} - {v i}.toNat))"
  | .less i j => s!"({v i}.toNat - {v j}.toNat)"

def Form.tm : Form → Need.Tm
  | .arg i | .half i => .arg i
  | .from_ c i | .twice c i => .sub (.lit c) (.arg i)
  | .upto c i => .sub (.lit c) (.sub (.lit c) (.arg i))
  | .less i j => .sub (.arg i) (.arg j)

def Form.tmTx : Form → String
  | .arg i | .half i => s!"(.arg {i})"
  | .from_ c i | .twice c i => s!"(.sub (.lit {c}) (.arg {i}))"
  | .upto c i => s!"(.sub (.lit {c}) (.sub (.lit {c}) (.arg {i})))"
  | .less i j => s!"(.sub (.arg {i}) (.arg {j}))"

def Form.fits (f : Form) (v new : Nat → Nat) : Bool :=
  match f with
  | .half i => new i * 2 ≤ v i && 0 < v i
  | .twice c i => c - new i ≤ c - (2 * v i + 1) && v i < c
  | _ => f.of new < f.of v

def Form.next (f : Form) (a : Nat → String) (x : String) : String :=
  match f with
  | .half i => s!"({x} * 2 ≤ {a i}.toNat ∧ 0 < {a i}.toNat)"
  | .twice c i => s!"({x} ≤ {c} - (2 * {a i}.toNat + 1) ∧ {a i}.toNat < {c})"
  | _ => s!"{x} < {f.tx a}"

def Form.lim (f : Form) (b : Nat) : Nat :=
  match f with
  | .half _ => pows b
  | .twice c _ => tops c b
  | _ => b

def Form.limTx (f : Form) (b : String) : String :=
  match f with
  | .half _ => s!"(A64Safe.Pass.pows {b})"
  | .twice c _ => s!"(A64Safe.Pass.tops {c} {b})"
  | _ => b

def Form.falls (f : Form) : String :=
  match f with
  | .half _ => "(fun _ h => A64Safe.Pass.pows_next hm h)"
  | .twice .. => "(fun _ h => A64Safe.Pass.tops_next hm h)"
  | _ => "(fun _ h => Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ hm))"

def Form.levels (f : Form) (w : Width) : Option Nat :=
  match f with
  | .arg _ | .less .. => none
  | .from_ c _ | .upto c _ => some (c + 1)
  | .half _ => some (w.bits + 1)
  | .twice c _ => some (Nat.log2 c + 2)

def Form.steps (f : Form) (w : Width) (l : List Nat) : List Nat :=
  match f.levels w with
  | none => l
  | some K => (match f with | .half _ => [5, 9, 17] | .twice .. => [] | _ => l).filter (· < K) ++ [K]

def Form.deep (f : Form) : String :=
  match f with
  | .less i j => s!"((a{i}-a{j})+1)"
  | f => s!"(a{f.uses.headD 0}+1)"

inductive Knows1 where
  | same (i var : Nat)
  | fit (vars : List Nat)
  | le (vars : List Nat)
  | pos (vars : List Nat)
  | more
  | low
  | under (var c : Nat)
  | is (var c : Nat)
  | double (i var : Nat)
  deriving DecidableEq, Repr, Inhabited

def natOf : Val → Nat
  | .w v => v.toNat
  | .x v => v.toNat

def Form.pick {α : Type} (f : Form) (vars : List Nat) (get : Nat → α) (i : Nat) : α := get (vars.getD (f.uses.idxOf i) 0)

def Knows1.says (f : Form) (a : Nat → Nat) (vs : Array Val) (k : Knows1) : Bool :=
  let get (j : Nat) : Nat := natOf (vs.getD j (.w 0#32))
  match k with
  | .same i var => get var == a i
  | .fit l => f.fits a (f.pick l get)
  | .le l => f.of (f.pick l get) ≤ f.of a
  | .pos l => 0 < f.of (f.pick l get)
  | .more => 0 < f.of a
  | .low => match f with | .upto c i => a i ≤ c | _ => true
  | .under var c => get var ≤ c
  | .is var c => get var == c
  | .double i var => 2 * a i ≤ get var

def Knows1.tx (f : Form) (a : Nat → String) (ps : Array String) (k : Knows1) : String :=
  let get (j : Nat) : String := ps.getD j "a"
  match k with
  | .same i var => s!"{get var}.toNat = {a i}.toNat"
  | .fit l => f.next a (f.tx (f.pick l get))
  | .le l => s!"{f.tx (f.pick l get)} ≤ {f.tx a}"
  | .pos l => s!"0 < {f.tx (f.pick l get)}"
  | .more => s!"0 < {f.tx a}"
  | .low => match f with | .upto c i => s!"{a i}.toNat ≤ {c}" | _ => "True"
  | .under var c => s!"{get var}.toNat ≤ {c}"
  | .is var c => s!"{get var} = {c}#32"
  | .double i var => s!"2 * {a i}.toNat ≤ {get var}.toNat"

def roll (s : UInt64) : UInt64 :=
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  s ^^^ (s <<< 17)

def full (s : UInt64) : Mem :=
  let byte (x : BitVec 64) : UInt64 := roll (roll (s + UInt64.ofNat x.toNat * 0x9e3779b97f4a7c15 + 1))
  let words (n : Nat) : Mem := fun x => some (if x.toNat % n == 0 then BitVec.ofNat 8 ((byte x).toNat / 16777216 % 24) else 0#8)
  let kind := (roll (s + 11)).toNat / 65536 % 5
  if kind == 0 then words 4 else if kind == 1 then words 8 else
    fun x => some <| if s % 4 == 0 then 0#8 else if s % 4 == 1 then 0xff#8 else BitVec.ofNat 8 ((byte x).toNat / 16777216)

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
  | .shi _ a _ | .not a | .low a | .sx a => litsOf a
  | _ => []

def cmpLits : Cnd → List Nat
  | .cmp _ _ a b | .carry _ a b | .addOv _ a b | .subOv _ a b => litsOf a ++ litsOf b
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

def rhsLits : Rhs → List Nat
  | .val e => litsOf e
  | .sel c a b => cmpLits c ++ litsOf a ++ litsOf b

def bindLits : Prog → List Nat
  | .bind _ r k => rhsLits r ++ bindLits k
  | .callT _ _ _ k | .callP _ _ _ k | .load _ _ k | .store _ _ _ _ k | .loadN _ _ k | .storeN _ _ _ _ k => bindLits k
  | .ite _ a b => bindLits a ++ bindLits b
  | _ => []

def litsIn (l : OLifted) : List Nat :=
  let near := l.blocks.flatMap fun b => progLits b.body
  let far := l.blocks.flatMap fun b => bindLits b.body ++ b.moves.flatMap fun m => match m with | .bind _ r => rhsLits r | _ => []
  let all := (near ++ far).eraseDups
  (all ++ all.map fun n => if n < 2 ^ 32 then 2 ^ 32 - n else 2 ^ 64 - n).eraseDups

structure Turn where
  name : String
  l : OLifted
  calls : List (Nat × Nat)
  lits : List Nat

def paramsAt (l : OLifted) (h : Nat) : List Width := if h == 0 then l.o.u.sig.args else ((l.o.u.heads[h]?).map (·.params)).getD []

def startFacts (l : OLifted) (f : Form) (caps : List Nat) : Array (List Knows1) :=
  ((List.range l.blocks.length).map fun h =>
    if h == 0 then [] else
    let mate (i : Nat) : List Nat := ((paramsAt l h).zipIdx.filter fun (w, _) => w == l.o.u.sig.args.getD i .w).map (·.2)
    let sets := f.uses.foldl (fun acc i => acc.flatMap fun l => ((mate i).filter (!l.contains ·)).map fun j => l ++ [j]) [[]]
    let low := match f with | .upto .. => [Knows1.low] | _ => []
    let same := f.uses.flatMap fun i => (mate i).map (Knows1.same i)
    let more := (sets.take 60).flatMap fun vs => [Knows1.fit vs, Knows1.le vs, Knows1.pos vs]
    let under := (f.uses.flatMap mate).eraseDups.flatMap fun j => caps.map (Knows1.under j)
    let is := ((paramsAt l h).zipIdx.filter (·.1 == .w)).flatMap fun (_, j) => ((caps ++ [1]).eraseDups).map (Knows1.is j)
    let double := match f with | .twice _ i => (mate i).map (Knows1.double i) | _ => []
    [Knows1.more] ++ under ++ is ++ double ++ low ++ same ++ more).toArray

def pickN (s : UInt64) (l : List Nat) : Nat := l.getD (s.toNat / 65536 % (l.length + 1)) (s.toNat / 256 % 4294967296)

def valW (w : Width) (n : Nat) : Val := match w with | .w => .w (BitVec.ofNat 32 n) | .x => .x (BitVec.ofNat 64 n)

structure Bench where
  blks : Array Blk
  l : OLifted
  f : Form
  calls : List (Nat × Nat)
  picks : List Nat
  near : List Nat

structure Spot where
  av : Array Nat := #[]
  vs : List Val := []
  deriving Inhabited

def Bench.start (t : Bench) (s : UInt64) : UInt64 × Array Nat := Id.run do
  let mut s := s
  let mut out := Array.replicate t.l.o.u.sig.args.length 0
  let mut near : List Nat := []
  for i in t.f.uses do
    s := roll (s + 5)
    let v := pickN s (t.picks ++ near) % 4294967296
    out := out.set! i v
    near := near ++ [v, v, v, v + 1, v + 1, v - 1, v - 1, v / 2, v + 3, v - 3]
  return (s, out)

def Bench.around (t : Bench) (av : Array Nat) : List Nat :=
  (t.f.uses.flatMap fun i => let a := av.getD i 0; [a, a, a, a - 1, a - 1, a + 1]) ++ t.near

def Bench.first (t : Bench) (s : UInt64) : UInt64 × Spot := Id.run do
  let (s', av) := t.start s
  let mut s := s'
  let near := t.around av
  let mut vs : List Val := []
  for (w, j) in t.l.o.u.sig.args.zipIdx do
    s := roll (s + 3)
    vs := vs ++ [valW w (if t.f.uses.contains j then av.getD j 0 else pickN s near)]
  return (s, ⟨av, vs⟩)

def Bench.sample (t : Bench) (pool : Array Spot) (h : Nat) (s : UInt64) : UInt64 × Spot := Id.run do
  if h == 0 then return t.first s
  let ws := paramsAt t.l h
  let mut s := roll (s + 7)
  let mode := s.toNat / 65536 % 5
  if mode == 4 || pool.isEmpty then
    let (s', av) := t.start s
    s := s'
    let near := t.around av
    let mut vs : List Val := []
    for w in ws do
      s := roll (s + 3)
      vs := vs ++ [valW w (pickN s near)]
    return (s, ⟨av, vs⟩)
  s := roll (s + 9)
  let p := pool[s.toNat / 65536 % pool.size]!
  let mut av := p.av
  let mut vs := p.vs
  let near := t.around av
  if mode == 3 then
    for i in t.f.uses do
      s := roll (s + 3)
      if s.toNat / 65536 % 2 == 0 then av := av.set! i (pickN (roll (s + 1)) near % 4294967296)
  for _ in List.range mode do
    s := roll (s + 3)
    let j := s.toNat / 65536 % (ws.length + 1)
    s := roll (s + 3)
    if let some w := ws[j]? then vs := vs.set j (valW w (pickN s near))
  return (s, ⟨av, vs⟩)

def Bench.go (t : Bench) (h : Nat) (p : Spot) (s : UInt64) : Bool × Option (Nat × List Val) :=
  let (asked, next) := tryBlk (t.blks[h]!) p.vs s
  (asked.all fun (g, gs) => !t.calls.any (·.1 == g) || t.f.fits (p.av.getD · 0) (fun i => (argAt gs i).num), next)

def Bench.traces (t : Bench) (facts : Array (List Knows1)) : Option (Array (List Knows1) × Array (Array Spot)) := Id.run do
  let mut facts := facts
  let mut pool : Array (Array Spot) := Array.replicate t.blks.size #[]
  let mut s : UInt64 := 0x1234567
  for i in List.range 300 do
    let (s', p) := t.first (roll (s + UInt64.ofNat i))
    s := s'
    let mut p := p
    let mut h := 0
    for _ in List.range 40 do
      s := roll (s + 13)
      let (ok, next) := t.go h p s
      if !ok then return none
      match next with
      | none => break
      | some (h', vs) =>
        p := { p with vs := vs }
        h := h'
        facts := facts.set! h ((facts[h]!).filter (Knows1.says t.f (p.av.getD · 0) vs.toArray))
        if pool[h]!.size < 80 then pool := pool.set! h (pool[h]!.push p)
  return some (facts, pool)

def Bench.probe (t : Bench) (pool : Array (Array Spot)) (facts : Array (List Knows1)) (h : Nat) (seed : UInt64) (count : Nat) (strict : Bool) : Option (Array (List Knows1) × Bool) := Id.run do
  let mut facts := facts
  let mut changed := false
  let mut s := seed
  for i in List.range count do
    let (s', p) := t.sample pool[h]! h (roll (s + UInt64.ofNat i))
    s := s'
    let a (i : Nat) : Nat := p.av.getD i 0
    if h == 0 || facts[h]!.all (Knows1.says t.f a p.vs.toArray) then
      let (ok, next) := t.go h p s
      if !ok then return none
      if let some (h', vs) := next then
        let keep := (facts[h']!).filter (Knows1.says t.f a vs.toArray)
        if keep.length != facts[h']!.length then
          if strict then return none
          facts := facts.set! h' keep
          changed := true
  if strict && h != 0 then
    let ws := (paramsAt t.l h).toArray
    for p in (pool[h]!).toList.take 3 do
      for e in [4294967295, 4294967294, 2147483648, 2147483647] do
        for j in List.range ws.size do
          for k in List.range ws.size do
            for d in [0, 1, 2] do
              let v (i n : Nat) (vs : List Val) : List Val := vs.set i (valW ws[i]! n)
              let q : Spot := { p with vs := v k (e + 1 - d) (v j e p.vs) }
              if facts[h]!.all (Knows1.says t.f (q.av.getD · 0) q.vs.toArray) then
                let (ok, next) := t.go h q s
                if !ok then return none
                if let some (h', vs) := next then
                  if !(facts[h']!).all (Knows1.says t.f (q.av.getD · 0) vs.toArray) then return none
  return some (facts, changed)

def fallsFor (t : Turn) (f : Form) : Option (Array (List Knows1)) := Id.run do
  let c := match f with | .arg _ | .less .. => 8 | .half _ => 7 | .from_ c _ | .upto c _ | .twice c _ => c
  let consts := (t.lits.filter (· < 4294967296)).take 8
  let b : Bench := ⟨t.l.blocks.toArray, t.l, f, t.calls, [0, 1, 2, 3, c - 1, c, c + 1, 17, 100, 2147483648, 4294967295] ++ consts ++ consts.map (· + 1), [0, 1, c, c - 1] ++ consts ++ consts.map (· - 1)⟩
  let hs := List.range b.blks.size
  let caps := ((match f with | .twice c _ => [2 * c, c] | _ => []) ++ (consts.flatMap fun c => [c, c - 1])).eraseDups.filter fun c => 1 < c && c < 4294967294
  let some (facts0, pool) := b.traces (startFacts t.l f (caps.take 12)) | return none
  let mut facts := facts0
  let mut stable := false
  for round in List.range 16 do
    let mut changed := false
    for h in hs do
      match b.probe pool facts h (0x1234567 + UInt64.ofNat (round * 7919 + h)) 200 false with
      | none => return none
      | some (g, more) =>
        facts := g
        changed := changed || more
    if !changed then
      stable := true
      break
  if !stable then return none
  let whole := facts
  for count in [300, 2500] do
    facts := whole
    for h in hs do
      for k in facts[h]! do
        let less := facts.set! h (facts[h]!.filter (· != k))
        if (b.probe pool less h 0x7654321 count true).isSome then facts := less
    if hs.all fun h => (b.probe pool facts h (0x1357913 + UInt64.ofNat h) 1500 true).isSome then return some facts
  return none

def needTx (f : Form) (a : Nat → String) (ns : Names) (as : List Given) : String := Id.run do
  let mut l : List (Nat × String) := []
  for i in f.uses do
    match as[i]? with
    | some (.val w e) => l := (i, tx ns w e) :: l
    | _ => return "False"
  return f.next a (f.tx fun i => (l.lookup i).getD "a")

def fallTx (f : Form) (a : Nat → String) (calls : List (Nat × Nat)) (inv : Nat → List String → String) (p : Prog) : List Move → Names → Nat → String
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
    let need := if calls.any (·.1 == g) then needTx f a ns as else "True"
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
  let a (i : Nat) : String := s!"a{i}"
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
    let hn := String.join ((List.range k).map fun i => match (facts.getD h [])[i]? with | some (.is ..) => "rfl, " | _ => s!"h{i}, ")
    let goal := fallTx f a t.calls inv b.body b.moves ns ps.length
    let odd := if (goal.splitOn " ||| ").length > 1 then "  try simp only [A64Safe.Pass.odd_or, A64Safe.Pass.odd_ins]\n" else ""
    out := out ++ s!"theorem {n}.fvc{h}{bind'}{hbs} (h : {inv h ps}) :\n  {goal} := by\n  obtain ⟨{hn}_⟩ := h\n{odd}  out_vc\n\n"
  out := out ++ s!"def {n}.meas : A64Safe.Pass.Meas\n" ++ String.join (t.calls.map fun (g, _) => s!"  | {g} => some {f.tmTx}\n") ++ "  | _ => none\n\n"
  out := out ++ s!"theorem {n}.falls{bind} : ∀ h as, {n}.fall{app} h as → A64Safe.Pass.FallP {n}.meas (fun v => {f.next a "v"}) ({n}.fall{app}) (blockAt {n}.blocks h) as := by\n  intro h as hi\n  unfold {n}.fall at hi\n  split at hi\n"
  for h in hs do
    let ps := names h
    let rn := if ps.isEmpty then "" else s!"rename_i {" ".intercalate ps}\n    "
    out := out ++ s!"  · {rn}kernel_exact {n}.fvc{h}{String.join ((List.range ws.length).map fun j => s!" (a{j} := a{j})")}{String.join (ps.map fun y => s!" ({y} := {y})")} hi\n"
  return out ++ "  · exact hi.elim\n\n"

structure Member where
  s : Shape
  f : Form
  t : Turn
  far : List Nat
  said : String
  facts : Array (List Knows1)
  top : Option Nat
  names : List String
  more : List String

def ringName (ms : List Member) : String := (ms.map (·.s.name)).headD ""

def ringDepth (ms : List Member) : Nat := ms.foldl (fun n m => max n m.s.l.o.u.sig.depth) 0

def Member.tell (m : Member) (g : Nat) : String :=
  s!"(∀ t M, Obeys img (callee {g}) {m.s.name}.fn.room t (shelf noBlocks {m.s.name}.fn t M []) ({m.s.name}.fn.u.dealOf {g}))"

def Member.bound (m : Member) (K : Nat) : String := s!"Nat.lt_of_lt_of_eq (show {m.f.tx fun i => s!"a{i}"} < {m.f.lim K} by omega) (by decide)"

def Member.asks (m : Member) : List Nat := m.t.calls.map (·.1) ++ m.far

def Member.held (m : Member) (i : Nat) : String := String.join (m.t.calls.map fun (g, _) => s!"k{i}_{g}, ") ++ String.join (m.far.map fun g => s!"s{i}_{g}, ")

def Member.aim (m : Member) : String := s!"(N := fun v => {m.f.next (fun i => s!"a{i}") "v"})"

def es (n : Nat) : String := String.join ((List.range n).map fun i => s!" e{i}")

def Member.baseSrc (m : Member) (D : Deal) (ms : List Member) : String :=
  let f := m.s.name
  let u := m.s.l.o.u
  let lens := m.s.lens.map fun l => s!"⟨{Pass.baseSrc l.base}, {tmSrc l.len}⟩"
  s!"def {f}.contract0 : A64Safe.Need.Contract := A64Safe.Pass.ofLens \"{f}\" {ls wS u.sig.args} {m.s.rd} {m.s.wr} [{", ".intercalate lens}]\n\n" ++
  s!"def {f}.cap (b : Nat) : A64Safe.Need.Contract := A64Safe.Pass.capped {f}.contract0 {m.f.tmTx} {m.f.limTx "b"}\n\n" ++
  s!"def {f}.deal0 : A64Run.Deal := {D.record}\n\n" ++
  s!"def {f}.dealAt (b : Nat) : A64Run.Deal := A64Safe.Pass.aim {m.f.tmTx} {m.f.limTx "b"} {f}.deal0\n\n" ++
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
  let mut out := s!"def {f}.deals (b : Nat) : List (Nat × A64Run.Deal) := [{", ".intercalate ((m.t.calls.map fun (g, j) => s!"({g}, {nm j}.dealAt b)") ++ m.far.map fun g => s!"({g}, {f}.fn.u.dealOf {g})")}]\n\n"
  out := out ++ s!"theorem {f}.checkedAt (b : Nat) : (A64Safe.Pass.turnO {f}.fn ({f}.deals b)).checkG ({f}.blocks.map (A64Safe.Pass.turnB {f}.meas {m.f.limTx "b"})) = true :=\n  A64Safe.Pass.checkG_of (by kernel_rfl) (show A64Safe.Pass.Checks _ _ {nb} from ⟨{String.join (List.replicate nb "by kernel_rfl, ")}trivial⟩) (by kernel_rfl)\n\n"
  out := out ++ s!"theorem {f}.next (b : Nat) (img : Mem) ({(es n).trimAscii} : BitVec 64) (callee data : Nat → BitVec 64) (hb : (b + 1) * {deep} < 2 ^ 64)\n    (hl : Placed img e{i} {f}.fn.u.code callee data) (hd : A64Run.Holds img {f}.fn.u.data data) (hgmap : GMapOk {f}.fn [] data)"
  for (g, j) in m.t.calls do out := out ++ s!" (k{g} : callee {g} = e{j})"
  for g in m.far do out := out ++ s!"\n    (s{g} : {m.tell g})"
  for j in List.range n do out := out ++ s!" (q{j} : e{j}.toNat % 4 = 0)"
  for (x, j) in ms.zipIdx do out := out ++ s!"\n    (r{j} : {x.getsTy s!"e{j}" s!"(b * {deep})" "b"})"
  out := out ++ s!" :\n    {m.getsTy s!"e{i}" s!"((b + 1) * {deep})" "(b + 1)"} := by\n  intro t as0 ps zs M hT _ hp hw0 ha hM hH\n"
  for (a, j) in m.s.args.zipIdx do
    out := out ++ s!"  obtain ⟨a{j}, as{j + 1}, rfl, hw{j + 1}⟩ := A64Safe.Pass.{if a.wd == .w then "cons_w" else "cons_x"} hw{j}\n"
  out := out ++ s!"  obtain rfl := A64Safe.Pass.cons_nil hw{m.s.args.length}\n"
  out := out ++ s!"  have hr : ∀ b, b ∈ ({bufT} : A64Safe.Bufs) → b.1.toNat + b.2 < 2 ^ 64 := by kernel_exact A64Safe.Pass.lens_room (A64Safe.Pass.capped_base hH) rfl rfl\n"
  for ((a, j), k) in xs.zipIdx do out := out ++ s!"  have hb{k} : a{j}.toNat + {lenTx a} < 2 ^ 64 := hr _ {mem k}\n"
  out := out ++ s!"  have hm : {m.f.tx fun i => s!"a{i}"} < {m.f.limTx "(b + 1)"} := by kernel_exact A64Safe.Pass.capped_less hH\n"
  out := out ++ s!"  have h64 : {u.sig.depth} + b * {deep} < 2 ^ 64 := by omega\n"
  out := out ++ s!"  have hp1 : Pre img e{i} ({u.sig.depth} + b * {deep}) t := A64Safe.Pass.pre_to hp (by omega) hb\n"
  out := out ++ s!"  have hM1 : Lends img ({u.sig.depth} + b * {deep}) t M := A64Safe.Pass.lends_to hM (by omega) hb\n"
  let tie (g j : Nat) : String := s!"(A64Safe.Pass.own_obeys (k{g} ▸ r{j}) ({nm j}.madeAt b) hp1 hM1 (Nat.le_refl _) h64 (k{g} ▸ q{j}) (A64Safe.Pass.keeps_all (by kernel_rfl)) hT A64Safe.Pass.no_tries (A64Safe.Pass.no_globs rfl) (A64Safe.Pass.quiet_of (by kernel_rfl))), "
  out := out ++ s!"  have hs : Strange img e{i} callee (A64Safe.Pass.turnO {f}.fn ({f}.deals b)) M t := A64Safe.Pass.strange_of (l := {ls toString m.asks}) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)\n    ⟨{String.join (m.t.calls.map fun (g, j) => tie g j)}{String.join (m.far.map fun g => s!"(by kernel_exact s{g} t M), ")}trivial⟩\n"
  out := out ++ s!"  have hi : {hi}\n"
  let keep := if m.s.wr then "(.inr ⟨rfl, by kernel_rfl⟩)" else "(.inl (by kernel_rfl))"
  out := out ++ s!"  have h1 := A64Safe.Pass.gets_next (I := {f}.inv{as}) (J := {f}.fall{as}) (W := {f}.meas) {m.aim} (bs' := {f}.blocks) (ds := {f}.deals b) hH rfl rfl (A64Safe.Pass.pre_to hp (show {u.sig.depth} ≤ _ by omega) hb) (A64Safe.Pass.lends_to hM (show {u.sig.depth} ≤ _ by omega) hb) {f}.certified (by kernel_rfl) rfl hi rfl ({f}.checkedAt b) (by kernel_rfl)\n    hl hd hgmap rfl (A64Safe.Pass.args_at rfl ha) hs rfl ({f}.stays{as}{rs}) (show {f}.inv{as} 0 _ from {init}) {keep} {m.f.falls} (by kernel_rfl) ({f}.falls{as}) (show {f}.fall{as} 0 _ from {init}) (by kernel_rfl)\n  kernel_exact h1\n\n"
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
  let b := match m.top with | some K => toString (K - 1) | none => "b"
  let full := s!"(({b} + 1) * {deep})"
  let room := match m.top with | some K => toString (K * deep) | none => full
  let less := s!"{m.f.tx fun i => s!"a{i}"} < {m.f.limTx s!"({b} + 1)"}"
  let mut out := s!"theorem {f}.own{if m.top.isSome then "" else " (b : Nat)"} (img : Mem) ({(es n).trimAscii} : BitVec 64) (hk : {ringName ms}.ring img{es n}){if m.top.isSome then "" else s!" (hb : {full} < 2 ^ 64)"}\n    (t : State) (hT : A64Safe.Pass.Bare t) (hp : Pre img e{i} {room} t){binds}\n    (ha : ArgsAt t {vs} {ls toString u.sig.locs})"
  for ((a, j), k) in xs.zipIdx do out := out ++ s!" (hb{k} : a{j}.toNat + {lenTx a} < 2 ^ 64)"
  out := out ++ s!"{if m.top.isSome then "" else s!" (hm : {less})"} (M : Mem)\n    (hM : Lends img {room} t M) (hB : A64Safe.Covers {bufT} M) :\n    ∃ ans, Heard (A64Safe.Pass.turnO {f}.fn ({f}.deals {b})).u e{i} t ans ∧ A64Safe.Safe {f}.fn {f}.marked t {vs} M ans ∧ A64Safe.All.Kept {f}.fn {f}.marked {f}.areas {vs} M ans := by\n"
  if let some K := m.top then
    out := out ++ s!"  have hb : {full} < 2 ^ 64 := by decide\n  have hm : {less} := {m.bound K}\n"
    out := out ++ s!"  have hp : Pre img e{i} {full} t := hp\n  have hM : Lends img {full} t M := hM\n"
  out := out ++ s!"  obtain ⟨{String.join ((List.range n).map fun j => s!"r{j}, ")}_⟩ := {ringName ms}.all img{es n} hk {b} (by omega)\n"
  out := out ++ s!"  obtain ⟨{String.join (ms.zipIdx.map fun (m, i) => s!"⟨c{i}, d{i}, q{i}, hl{i}, hd{i}, hg{i}, {m.held i}_⟩, ")}_⟩ := hk\n"
  out := out ++ s!"  have h64 : {u.sig.depth} + {b} * {deep} < 2 ^ 64 := by omega\n"
  out := out ++ s!"  have hp1 : Pre img e{i} ({u.sig.depth} + {b} * {deep}) t := A64Safe.Pass.pre_to hp (by omega) hb\n"
  out := out ++ s!"  have hM1 : Lends img ({u.sig.depth} + {b} * {deep}) t M := A64Safe.Pass.lends_to hM (by omega) hb\n"
  let tie (g j : Nat) : String := s!"(A64Safe.Pass.own_obeys (k{i}_{g} ▸ r{j}) ({nm j}.madeAt {b}) hp1 hM1 (Nat.le_refl _) h64 (k{i}_{g} ▸ q{j}) (A64Safe.Pass.keeps_all (by kernel_rfl)) hT A64Safe.Pass.no_tries (A64Safe.Pass.no_globs rfl) (A64Safe.Pass.quiet_of (by kernel_rfl))), "
  out := out ++ s!"  have hs : Strange img e{i} c{i} (A64Safe.Pass.turnO {f}.fn ({f}.deals {b})) M t := A64Safe.Pass.strange_of (l := {ls toString m.asks}) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)\n    ⟨{String.join (m.t.calls.map fun (g, j) => tie g j)}{String.join (m.far.map fun g => s!"(by kernel_exact s{i}_{g} t M), ")}trivial⟩\n"
  out := out ++ s!"  have hi : {hi}\n"
  out := out ++ s!"  have h1 := A64Safe.Pass.safe_next (I := {f}.inv{as}) (J := {f}.fall{as}) (W := {f}.meas) {m.aim} (bs' := {f}.blocks) (ds := {f}.deals {b}) hB (A64Safe.Pass.pre_to hp (show {u.sig.depth} ≤ _ by omega) hb) (A64Safe.Pass.lends_to hM (show {u.sig.depth} ≤ _ by omega) hb) {f}.certified (by kernel_rfl) rfl hi rfl ({f}.checkedAt {b}) (by kernel_rfl)\n    hl{i} hd{i} hg{i} rfl ha hs ({f}.stays{as}{rs}) (show {f}.inv{as} 0 _ from {init}) {m.f.falls} (by kernel_rfl) ({f}.falls{as}) (show {f}.fall{as} 0 _ from {init}) (by kernel_rfl) (by kernel_rfl)\n  kernel_exact h1\n\n#print axioms {f}.own\n\n"
  return out

def ringSrc (ms : List Member) : String := Id.run do
  let r := ringName ms
  let n := ms.length
  let deep := ringDepth ms
  let one (m : Member) (i : Nat) : String := s!"(∃ callee data : Nat → BitVec 64, e{i}.toNat % 4 = 0 ∧ Placed img e{i} {m.s.name}.fn.u.code callee data ∧ A64Run.Holds img {m.s.name}.fn.u.data data ∧ GMapOk {m.s.name}.fn [] data ∧ {String.join (m.t.calls.map fun (g, j) => s!"callee {g} = e{j} ∧ ")}{String.join (m.far.map fun g => m.tell g ++ " ∧ ")}True)"
  let mut out := s!"def {r}.ring (img : Mem) ({(es n).trimAscii} : BitVec 64) : Prop :=\n  {String.join (ms.zipIdx.map fun (m, i) => one m i ++ " ∧\n  ")}True\n\n"
  out := out ++ s!"theorem {r}.all (img : Mem) ({(es n).trimAscii} : BitVec 64) (hk : {r}.ring img{es n}) (b : Nat) : b * {deep} < 2 ^ 64 →\n    {String.join (ms.zipIdx.map fun (m, i) => m.getsTy s!"e{i}" s!"(b * {deep})" "b" ++ " ∧\n    ")}True := by\n"
  out := out ++ s!"  obtain ⟨{String.join (ms.zipIdx.map fun (m, i) => s!"⟨c{i}, d{i}, q{i}, hl{i}, hd{i}, hg{i}, {m.held i}_⟩, ")}_⟩ := hk\n"
  out := out ++ s!"  induction b with\n  | zero => exact fun _ => ⟨{String.join (List.replicate n "A64Safe.Pass.gets_none, ")}trivial⟩\n  | succ b ih =>\n    intro hr\n    obtain ⟨{String.join ((List.range n).map fun i => s!"r{i}, ")}_⟩ := ih (by omega)\n"
  let qs := String.join ((List.range n).map fun i => s!" q{i}")
  let rs := String.join ((List.range n).map fun i => s!" r{i}")
  out := out ++ s!"    exact ⟨{String.join (ms.zipIdx.map fun (m, i) => s!"{m.s.name}.next b img{es n} c{i} d{i} hr hl{i} hd{i} hg{i}{String.join (m.t.calls.map fun (g, _) => s!" k{i}_{g}")}{String.join (m.far.map fun g => s!" s{i}_{g}")}{qs}{rs},\n      ")}trivial⟩\n\n#print axioms {r}.all\n\n"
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
  let free := m.top == some K
  let opened := String.join (m.s.args.zipIdx.map fun (a, j) => s!"  obtain ⟨a{j}, as{j + 1}, rfl, hw{j + 1}⟩ := A64Safe.Pass.{if a.wd == .w then "cons_w" else "cons_x"} hw{j}\n") ++ s!"  obtain rfl := A64Safe.Pass.cons_nil hw{m.s.args.length}\n"
  (if free then s!"def {f}.contract : A64Safe.Need.Contract := {f}.contract0\n\ndef {f}.deal : A64Run.Deal := {f}.deal0\n\n"
    else s!"def {f}.contract : A64Safe.Need.Contract := {f}.cap {K}\n\ndef {f}.deal : A64Run.Deal := {f}.dealAt {K}\n\n") ++
  s!"def {f}.tries : Bool := false\n\n" ++
  s!"theorem {f}.made : A64Safe.Pass.Made {f}.contract {wS u.sig.ret} {f}.deal := {if free then "A64Safe.Pass.made_of (by kernel_rfl)" else s!"{f}.madeAt {K}"}\n\n" ++
  s!"def {f}.linked (img : Mem) (entry : BitVec 64) : Prop := entry.toNat % 4 = 0 ∧ {ex}{r}.ring img{app}\n\n" ++
  s!"theorem {f}.aligned \{img : Mem} \{entry : BitVec 64} : {f}.linked img entry → entry.toNat % 4 = 0 := fun h => h.1\n\n" ++
  s!"theorem {f}.gets (img : Mem) (entry : BitVec 64) (hk : {f}.linked img entry) :\n    A64Safe.Pass.Gets img entry {K * deep} {f}.contract {wS u.sig.ret} {ls toString u.sig.keep} [] {f}.tries := by\n  obtain ⟨_, {pat}⟩ := hk\n" ++
  (if free then s!"  intro t as0 ps zs M hT hx hp hw0 ha hM hH\n{opened}  have hm : {m.f.tx fun i => s!"a{i}"} < {m.f.limTx (toString K)} := {m.bound K}\n  kernel_exact ({r}.all img{app} hr {K} (by decide)){proj} t _ ps zs M hT hx hp rfl ha hM (A64Safe.Pass.capped_give hH hm)"
    else s!"  exact ({r}.all img{app} hr {K} (by decide)){proj}") ++ s!"\n\n#print axioms {f}.gets\n\n"

end A64Safe.Pass
