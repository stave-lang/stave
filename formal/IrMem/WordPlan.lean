import IrMem.WordStage
import IrText.Texts
set_option autoImplicit false

namespace Ir.Opt.Word

abbrev Marks := Std.TreeMap Vid Nat

def shapeOf (M : Module) (q : FnId) : Option Shape := do
  let b ← M.block? q 0
  let [x] := b.params | none
  let first :: rest := b.insts.toList | none
  let last ← rest.getLast?
  let .val p := last.args.headD (.ty 0) | none
  return ⟨first, rest.dropLast, last, x, p⟩

def getterOf (M : Module) (q : FnId) : Option Getter := do
  let b ← M.block? q 0
  let first :: rest := b.insts.toList | none
  let last ← rest.getLast?
  let .val p := last.args.headD (.ty 0) | none
  return ⟨first, rest.dropLast, last, p, ← last.res⟩

def wrapped (z : Int) : Nat := (z % 2 ^ 64).toNat

def stepMark (T : Types) (thread : Option Nat) (m : Marks) (i : Inst) : Option Nat :=
  let arg := match i.args.headD (.ty 0) with | .val v => m[v]? | _ => none
  match i.op with
  | .threadBlock => some 0
  | .cast _ => match arg with
    | some a => some a
    | none => match thread, i.ty.map T.key with
      | some t, some (.ref _ u) | some t, some (.ptr _ u) => if t == u then some 0 else none
      | _, _ => none
  | .total .addWrap => match arg, i.args.getD 1 (.ty 0) with | some a, .int z _ => some (wrapped (a + z)) | _, _ => none
  | .total .subWrap => match arg, i.args.getD 1 (.ty 0) with | some a, .int z _ => some (wrapped (a - z)) | _, _ => none
  | .addrField k => match arg with
    | some a => some (wrapped (a + T.offset ((i.tys.getD 0 none).getD 0) 0 k))
    | none => match thread, i.tys.getD 0 none with
      | some t, some u => if T.pointee u == t && T.key u != T.key t then some (T.offset u 0 k) else none
      | _, _ => none
  | _ => none

def threadTy (T : Types) (sh : Shape) : Option Ty :=
  sh.mids.findSome? fun i => match i.ty.map T.key with | some (.ref _ u) | some (.ptr _ u) => some u | _ => none

def offsetOf (T : Types) (sh : Shape) : Option Nat :=
  let m := (sh.first :: sh.mids).foldl (fun (m : Marks) i => match i.res, stepMark T none m i with
    | some r, some a => m.insert r a
    | _, _ => m) ∅
  m[sh.ptr]?

structure Mapped where
  marks : Array Marks
  rets : Array (Option Nat)
  changed : Bool

def markFn (M : Module) (thread : Option Nat) (st : Mapped) (q : FnId) : Mapped :=
  match M.body? q with
  | none => st
  | some bs => Id.run do
    let mut st := st
    let mut m := st.marks.getD q ∅
    let had := m.size
    for b in bs do
      for i in b.insts do
        let got := match i.op with
          | .call g => (st.rets[g]?).join
          | _ => stepMark M.tab.types thread m i
        match i.res, got with
          | some r, some a => if !m.contains r then m := m.insert r a
          | _, _ => pure ()
        match i.op with
          | .call g =>
            let ps := (((M.block? g 0).map (·.params)).getD []).map (·.1)
            for (a, p) in i.args.zip ps do
              match a with
              | .val v => match m[v]? with
                | some off => if !(st.marks.getD g ∅).contains p then
                    st := { st with marks := st.marks.modify g (·.insert p off), changed := true }
                | none => pure ()
              | _ => pure ()
          | _ => pure ()
      match b.term with
        | .ret (some (.val v)) => match m[v]? with
          | some off => if (st.rets[q]?).join.isNone then st := { st with rets := st.rets.setIfInBounds q (some off), changed := true }
          | none => pure ()
        | _ => pure ()
    if m.size != had then st := { st with marks := st.marks.setIfInBounds q (m.foldl (fun x k v => x.insert k v) (st.marks.getD q ∅)), changed := true }
    return st

def markAll (M : Module) (thread : Option Nat) : Array Marks := Id.run do
  let n := M.fns.size
  let mut st : Mapped := ⟨Array.replicate n ∅, Array.replicate n none, false⟩
  for _ in [0:12] do
    st := { st with changed := false }
    for q in [0:n] do st := markFn M thread st q
    if !st.changed then break
  return st.marks

def namesIn (T : Types) (off : Nat) (m : Marks) (bs : Array Block) : List Vid := Id.run do
  let word : Word := BitVec.ofNat 64 off
  let mut out : List Vid := []
  for (v, a) in m.toList do
    if laps word (BitVec.ofNat 64 a) 0 then out := v :: out
  for b in bs do
    for i in b.insts do
      let size := spanOf T i
      for a in i.args do
        match a with
        | .val v => match m[v]? with
          | some s => if laps word (BitVec.ofNat 64 s) size && !out.contains v then out := v :: out
          | none => pure ()
        | _ => pure ()
  return out

def quietsOf (P : Plan) (A B : Module) : Array Bool := Id.run do
  let n := A.fns.size
  let mut on := Array.range n |>.map fun q => match A.body? q, B.body? q with
    | some x, some y => q != P.site && x == y && (P.named q).isEmpty && !P.isFree q
    | _, _ => false
  for _ in [0:n + 1] do
    let P' := { P with quiet := on }
    let next := on.mapIdx fun q b => b && ((A.body? q).getD #[]).all fun b => b.insts.all P'.calm
    if next == on then break
    on := next
  return on

def stillsOf (P : Plan) (A B : Module) : Array Bool := Id.run do
  let n := A.fns.size
  let mut on := Array.range n |>.map fun q => match A.body? q, B.body? q with
    | some _, some y => q != P.site && !P.isQuiet q && !P.isFree q && y.all fun b => b.insts.all fun i => (P.call? i).isNone
    | _, _ => false
  for _ in [0:n + 1] do
    let P' := { P with still := on }
    let next := on.mapIdx fun q b => b && ((A.body? q).getD #[]).all fun b => b.insts.all (P'.mild q)
    if next == on then break
    on := next
  return on

def joined (a b : Fact) : Fact := ⟨a.e && b.e, if a.v == b.v then a.v else none, if a.e && b.e then none else if a.out == b.out then a.out else none⟩

inductive Bad | need (k : Bid) | stuck (k : Bid) deriving Repr, DecidableEq

def flowIn (P : Plan) (A : Module) (q : FnId) (a b : Block) (φ : Fact) : Option Fact :=
  P.flow A q (a.insts.size + b.insts.size + 1) true a.insts.toList b.insts.toList φ

abbrev Pairing := Array Opnd × Array Vid

def pairVal (s : Pairing) (v r : Vid) : Pairing := (s.1.setIfInBounds v (.val r), s.2.setIfInBounds r v)

def pairArgs (s : Pairing) (as bs : List Opnd) : Pairing :=
  (as.zip bs).foldl (fun s p => match p with
    | (.val v, .int z t) => if s.1.getD v (.val 0) == .ty 0 then (s.1.setIfInBounds v (.int z t), s.2) else s
    | _ => s) s

def Plan.nears (P : Plan) (q : FnId) (i : Inst) : Bool :=
  fading i.op && match i.args with | .val a :: _ => (P.spot q a).isSome | _ => false

def alike (s : Pairing) (i j : Inst) : Bool :=
  i.op == j.op && i.ty == j.ty && i.tys == j.tys && i.args.length == j.args.length && (i.args.zip j.args).all fun p => match p with
    | (.val v, b) => s.1.getD v (.val 0) == b
    | (a, b) => a == b

def pairInsts (P : Plan) (q : FnId) (s : Pairing) : Nat → List Inst → List Inst → Pairing
  | 0, _, _ => s
  | n + 1, i0 :: la, lb =>
    let i := heard (P.hear q) i0
    if (P.call? i).isSome then pairInsts P q s n la lb else
    match lb with
    | j :: lb' =>
      if (P.call? j).isSome then pairInsts P q s n (i :: la) lb' else
      if P.isGet i && !P.isGet j || P.nears q i && !alike s i j then pairInsts P q s n la lb else
      let s := match i.res, j.res with | some v, some r => pairVal s v r | _, _ => s
      pairInsts P q (pairArgs s i.args j.args) n la lb'
    | [] => s
  | _ + 1, [], _ => s

def termArgs (e : Term) : List Opnd :=
  (match e with | .cbr c _ _ => [c] | .switch c _ _ => [c] | .ret (some o) => [o] | _ => []) ++ (goals e).flatMap (·.args)

def passed (y : Array Block) (t : Target) : Target :=
  match t.args, y[t.blk]? with
  | [], some e => match e.params, e.insts.isEmpty, e.term with
    | [], true, .br u => u
    | _, _, _ => t
  | _, _ => t

def passedBy (x : Term) (y : Array Block) (e : Term) : Term :=
  let one (t u : Target) : Target := if t.blk == u.blk then u else passed y u
  match x, e with
  | .br t, .br u => .br (one t u)
  | .cbr _ t s, .cbr c u v => .cbr c (one t u) (one s v)
  | .switch _ cs t, .switch c ds u => .switch c ((cs.zip ds).map fun p => (p.2.1, one p.1.2 p.2.2)) (one t u)
  | _, e => e

def topVid (bs : Array Block) : Nat :=
  bs.foldl (fun n b => b.insts.foldl (fun n i => match i.res with | some r => max n (r + 1) | none => n) (b.params.foldl (fun n p => max n (p.1 + 1)) n)) 0

def echoesIn (A : Module) (q : FnId) (x y : Array Block) : Option (Std.TreeMap Vid Vid × Array (List Vid)) := Id.run do
  let n := x.size
  let short := (List.range n).filter fun k => match x[k]?, y[k]? with | some a, some b => b.params.length < a.params.length | _, _ => false
  if short.isEmpty then return none
  let into := x.toList.flatMap fun b => goals b.term
  let mut m : Std.TreeMap Vid Vid := ∅
  for k in short do
    let some a := x[k]? | continue
    let some b := y[k]? | continue
    let ts := into.filter (·.blk == k)
    let mut left := a.params.length - b.params.length
    for (p, j) in a.params.zipIdx do
      if left == 0 then break
      let ins : List Opnd := (ts.filterMap fun t => t.args[j]?).eraseDups.filter (· != Opnd.val p.1)
      if let [Opnd.val r] := ins then
        m := m.insert p.1 r
        left := left - 1
  if m.isEmpty then return none
  let mut halls : Array (List Vid) := (Array.range n).map fun k => if k == 0 then [] else m.toList.map (·.1)
  for _ in [0:n + 2] do
    let had := halls
    for k in [0:n] do
      let some a := x[k]? | continue
      let clean := fun (p : Vid) => match m[p]? with
        | some r => a.insts.all fun i => i.res != some p && i.res != some r
        | none => false
      halls := halls.setIfInBounds k ((halls.getD k []).filter clean)
      let P0 : Vid → Bid → Target → Bool := fun p k t => match m[p]?, A.block? q t.blk with
        | some r, some e => let z := e.params.zip t.args
          z.all (fun z => z.1.1 != r && (z.1.1 != p || z.2 == .val r)) && ((halls.getD k []).contains p || z.any (·.1.1 == p))
        | _, _ => false
      for t in goals a.term do
        halls := halls.setIfInBounds t.blk ((halls.getD t.blk []).filter fun p => P0 p k t)
    if halls == had then break
  return some (m, halls)

def pairFn (P : Plan) (A : Module) (q : FnId) (x y : Array Block) : Pairing :=
  let n := max (topVid x) (topVid y)
  (List.range x.size).foldl (fun s k => match x[k]?, y[k]? with
    | some a, some b =>
      let s := ((a.params.filter fun p => a.params.length == b.params.length || (P.echo q p.1).isNone).zip b.params).foldl (fun s p => pairVal s p.1.1 p.2.1) s
      pairArgs (pairInsts P q s (a.insts.size + b.insts.size + 1) a.insts.toList b.insts.toList) (termArgs (outTerm A q (fun v => if (P.echo q v).isSome then .ty 0 else .val v) (reTerm (P.hear q) a.term))) (termArgs (passedBy a.term y b.term))
    | _, _ => s) (Array.replicate n (.ty 0), Array.replicate n 0)

def spread (P : Plan) (A : Module) (c : Bool) (q : FnId) (x y : Array Block) : Except Bad (Array Fact × Bool) := Id.run do
  let n := x.size
  let free := P.isFree q
  let mut at_ : Array (Option Fact) := Array.replicate n none
  at_ := at_.setIfInBounds 0 (some ⟨c, none, none⟩)
  let mut gives := true
  let mut bad : Option Bad := none
  for r in [0:4 * n + 8] do
    let mut changed := false
    for k in [0:n] do
      match at_.getD k none, x[k]?, y[k]? with
      | some φ, some a, some b =>
        match flowIn P A q a b φ with
        | none => bad := some (.need k); break
        | some ψ =>
          if free && !ψ.e then bad := some (.need k); break
          if let .ret _ := a.term then if !ψ.e then gives := false
          for t in goals a.term do
            let out := ψ.past !free
            match at_.getD t.blk none with
            | none => at_ := at_.setIfInBounds t.blk (some out); changed := true
            | some old =>
              let new := joined old out
              if new != old then at_ := at_.setIfInBounds t.blk (some new); changed := true
      | _, _, _ => pure ()
    if bad.isSome then break
    if !changed then
      match (List.range n).find? fun k => (at_.getD k none).isNone with
      | some k => at_ := at_.setIfInBounds k (some ⟨true, none, none⟩)
      | none => break
    if r == 4 * n + 7 then bad := some (.stuck 0)
  match bad with
  | some b => return .error b
  | none => return .ok (at_.map (·.getD ⟨true, none, none⟩), gives)

structure Solved where
  plan : Plan
  refused : List (FnId × Bad)

def callees (M : Module) (q : FnId) : List FnId :=
  (((M.body? q).getD #[]).toList.flatMap fun b => b.insts.toList.filterMap fun i => match i.op with | .call g => some g | .cpuInit => M.tab.init | _ => none).eraseDups

def solveOnce (P : Plan) (A B : Module) : Solved := Id.run do
  let n := A.fns.size
  let mut P := P
  let mut out : Array (Option Bad) := Array.replicate n none
  let users : Array (List FnId) := Id.run do
    let mut u : Array (List FnId) := Array.replicate n []
    for q in [0:n] do
      for g in callees A q do u := u.modify g (q :: ·)
    return u
  let mut dirty : Array Bool := Array.replicate n true
  for _ in [0:4 * n + 4] do
    let mut any := false
    for q in [0:n] do
      if !dirty.getD q false then continue
      dirty := dirty.setIfInBounds q false
      if P.isQuiet q then continue
      match A.body? q, B.body? q with
      | some x, some y =>
        any := true
        match spread P A true q x y with
        | .error b => out := out.setIfInBounds q (some b)
        | .ok (fs, gives) =>
          out := out.setIfInBounds q none
          P := { P with facts := P.facts.setIfInBounds q fs }
          if gives != P.gives true q then
            let all := P.all && (gives || !P.isOpen q)
            dirty := if all == P.all then (users.getD q []).foldl (fun d u => d.setIfInBounds u true) dirty else Array.replicate n true
            P := { P with exit := P.exit.setIfInBounds q gives, all := all }
        if !P.needs q then
          match spread P A false q x y with
          | .error _ =>
            P := { P with entry := P.entry.setIfInBounds q true }
            dirty := (users.getD q []).foldl (fun d u => d.setIfInBounds u true) dirty
          | .ok (fs, gives) =>
            P := { P with factsLoose := P.factsLoose.setIfInBounds q fs }
            if gives != P.gives false q then
              dirty := (users.getD q []).foldl (fun d u => d.setIfInBounds u true) dirty
              P := { P with exitLoose := P.exitLoose.setIfInBounds q gives }
      | _, _ => pure ()
    if !any then break
  return ⟨P, (List.range n).filterMap fun q => (out.getD q none).map (q, ·)⟩

def opensOf (M : Module) : Array Bool := Id.run do
  let mut on := Array.replicate M.fns.size false
  if let some q := M.tab.main then on := on.setIfInBounds q true
  let take := fun (on : Array Bool) (os : List Opnd) => os.foldl (fun on o => match o with | .fn g => on.setIfInBounds g true | _ => on) on
  for q in [0:M.fns.size] do
    if ((M.head? q).bind (·.symbol)).isSome then on := on.setIfInBounds q true
    for b in (M.body? q).getD #[] do
      on := take on (termArgs b.term)
      for i in b.insts do
        on := take on i.args
        if let .fnMake g := i.op then on := on.setIfInBounds g true
  return on

def spotsIn (P : Plan) (T : Types) (bs : Array Block) : Option (Std.TreeMap Vid Word) := Id.run do
  let some off := P.shape.off T | return none
  let mut m : Std.TreeMap Vid Word := ∅
  let mut read := false
  for _ in [0:3] do
    let had := m.size
    for b in bs do
      for i in b.insts do
        if i.op == .threadBlock && i.args == [] && i.ty == P.shape.first.ty && i.tys == P.shape.first.tys then
          if let some r := i.res then m := m.insert r 0
        else if let .val a :: _ := i.args then
          if let some o := m[a]? then
            if i.op == .load && o == off then read := true
            if let some r := i.res then
              if let some d := hop T i then m := m.insert r (o + d)
    if m.size == had then break
  return if read then some m else none

def planOf (A B : Module) : Except Why Plan := do
  let n := A.fns.size
  let some site := (List.range n).find? fun q => match A.head? q with
      | some h => h.path == "runtime.panic.set_user_site" && (A.body? q).isSome
      | none => false
    | .error (.unsupported "no call-site store")
  let some sh := shapeOf A site | .error (.unsupported "the call-site store has another form")
  let T := A.tab.types
  let some off := offsetOf T sh | .error (.unsupported "the word of the call-site store is not found")
  let marks := markAll A (threadTy T sh)
  let get := ((List.range n).find? fun q => match A.head? q with
      | some h => h.path == "runtime.panic.user_site" && (A.body? q).isSome
      | none => false).bind fun q => (getterOf A q).bind fun g => if g.good A q then some (q, g) else none
  let P : Plan := {
    site := site, shape := sh, quiet := #[], still := #[], all := true, opens := opensOf A, facts := Array.replicate n #[], factsLoose := Array.replicate n #[]
    free := (Array.range n).map (· == site)
    entry := (Array.range n).map (· == site)
    exit := Array.replicate n true
    exitLoose := Array.replicate n true
    get := get, subs := #[], backs := #[], spots := #[], echoes := #[], halls := #[]
    names := (Array.range n).map fun q => match A.body? q with | some bs => if q == site then [] else namesIn T off (marks.getD q ∅) bs | none => [] }
  let P := { P with quiet := quietsOf P A B }
  let P := { P with still := stillsOf P A B }
  let P := { P with spots := (Array.range n).map fun q => match P.isQuiet q, A.body? q, B.body? q with
    | false, some x, some y => if x != y && sited P A q then spotsIn P T x else none
    | _, _, _ => none }
  let echoes := (Array.range n).map fun q => match P.isQuiet q, A.body? q, B.body? q with
    | false, some x, some y => if x != y then echoesIn A q x y else none
    | _, _, _ => none
  let P := { P with echoes := echoes.map (·.map (·.1)), halls := echoes.map fun e => (e.map (·.2)).getD #[] }
  let pairs := (Array.range n).map fun q => match P.isQuiet q, A.body? q, B.body? q with
    | false, some x, some y => pairFn P A q x y
    | _, _, _ => (#[], #[])
  return { P with subs := pairs.map (·.1), backs := pairs.map (·.2) }

def freed (P : Plan) (A B : Module) : Plan := Id.run do
  let mut P := P
  for q in [0:A.fns.size] do
    if P.isQuiet q || P.isFree q || !P.needs q then continue
    match A.body? q, B.body? q with
    | some x, some y =>
      let P' := { P with free := P.free.setIfInBounds q true }
      match spread P' A true q x y with
      | .ok (fs, gives) =>
        if gives == P.gives true q then
          let P' := { P' with facts := P'.facts.setIfInBounds q fs }
          if P'.fnOk A B q then P := P'
      | .error _ => pure ()
    | _, _ => pure ()
  return P

structure Worded where
  plan : Plan
  out : Module
  kept : List FnId

def wordedIn (A B : Module) : Nat → List FnId → Except String Worded
  | 0, _ => .error "too many rounds"
  | n + 1, kept =>
    let C := if kept.isEmpty then B else mix A B kept
    match planOf A C with
    | .error (.unsupported s) => .error s
    | .error _ => .error "no plan"
    | .ok P =>
      let S := solveOnce P A C
      let P := freed S.plan A C
      let off := if S.refused.isEmpty then (List.range (max A.fns.size C.fns.size)).filter fun q => !P.fnOk A C q else S.refused.map (·.1)
      if off.isEmpty then .ok ⟨P, C, kept⟩ else
      match off.filter fun q => A.body? q != C.body? q with
      | [] => .error s!"the word is read where the texts may differ: {", ".intercalate ((off.take 8).map fun q => ((A.head? q).map (·.path)).getD "?")}"
      | new => wordedIn A B n (kept ++ new)

def worded (A B : Module) : Except String Worded := wordedIn A B 12 []

def Plan.check (P : Plan) (A B : Module) : Bool :=
  let n := max A.fns.size B.fns.size
  P.shape.good A P.site && P.shape.good B P.site && (match P.get with | some (g, gt) => gt.good A g | none => true) && decide (P.quiet.size ≤ n) && decide (P.still.size ≤ n) && A.tab.main.all P.isOpen &&
    (List.range n).all (P.fnOk A B) && (decide (P.spots.size ≤ n) && (List.range n).all (P.spotsOk A)) && (decide (P.echoes.size ≤ n) && (List.range n).all (P.echoesOk A))

theorem Plan.check_ok {P : Plan} {A B : Module} (h : P.check A B = true) (tab : A.tab = B.tab) : P.Ok A B := by
  simp only [Plan.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h7⟩, h6⟩, h5⟩, h9, h8⟩, h10, h11⟩ := h
  refine ⟨tab, Shape.good_iff h1, Shape.good_iff h2, fun g gt e => ?_, fun q e => by rw [e] at h6; exact h6, fun q => ?_, fun q => ?_, fun q => ?_⟩
  · rw [e] at h3; exact Getter.good_iff h3
  · by_cases hq : q < max A.fns.size B.fns.size
    · exact h5 q hq
    · have hm := Nat.le_of_not_lt hq
      have ha : A.fns.size ≤ q := Nat.le_trans (Nat.le_max_left _ _) hm
      have hb : B.fns.size ≤ q := Nat.le_trans (Nat.le_max_right _ _) hm
      have hc : P.quiet.size ≤ q := Nat.le_trans h4 hm
      have hd : P.still.size ≤ q := Nat.le_trans h7 hm
      have fa : A.fn? q = none := by unfold Module.fn?; simp [ha]
      have fb : B.fn? q = none := by unfold Module.fn?; simp [hb]
      unfold Plan.fnOk Plan.isQuiet Plan.isStill Module.head? Module.body?
      rw [fa, fb, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hc, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hd]
      rfl
  · by_cases hq : q < max A.fns.size B.fns.size
    · exact h8 q hq
    · unfold Plan.spotsOk
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_trans h9 (Nat.le_of_not_lt hq))]
      rfl
  · by_cases hq : q < max A.fns.size B.fns.size
    · exact h11 q hq
    · unfold Plan.echoesOk
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_trans h10 (Nat.le_of_not_lt hq))]
      rfl

end Ir.Opt.Word
