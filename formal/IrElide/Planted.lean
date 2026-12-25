import IrElide.Real
set_option autoImplicit false

namespace Ir.Elide.Planted

def said (r : Except Why Unit) : String :=
  match r with
  | .ok _ => "accepted"
  | .error (.noReason b p) => s!"no reason {b}.{p}"
  | .error (.differs b p w) => s!"differs {b}.{p}: {w}"
  | .error (.unsupported w) => s!"unsupported: {w}"
  | .error (.search _ w) => s!"search: {w}"
  | .error _ => "other"

def asks (A B : Array Block) : String := said (check (modFind .lowered A) (modFind .checked B) 0)

#guard asks (findWith [checkIn 2 5 7]) (findWith []) == "accepted"
#guard asks (findWith [checkIn 2 5 7, checkIn 2 3 8]) (findWith []) == "accepted"
#guard asks (findWith [checkIn 2 5 7, checkIn 5 2 8]) (findWith [checkIn 5 2 8]) == "accepted"
#guard asks (findWith [checkIn 2 5 7, checkIn 5 2 8]) (findWith []) == "no reason 1.2"
#guard asks (findWith []) (findWith [checkIn 2 5 7]) == "differs 1.1: an instruction that is no check"
#guard asks (findWith [checkIn 2 5 7]) ((findWith []).modify 1 fun b => { b with insts := b.insts.eraseIdx! 0 }) ==
  "differs 1.0: an instruction that is no check"
#guard asks (findWith [checkIn 2 5 7]) ((findWith []).modify 0 fun b => { b with params := [(0, 4), (1, 1)] }) != "accepted"

#guard !verify false findClean findOpt 0 0 { findCert with gaps := [] }
#guard !verify false findClean findOpt 0 0 { findCert with gaps := [⟨1, 1, []⟩] }
#guard !verify false findClean findOpt 0 0 { findCert with gaps := [⟨1, 1, findWhy.drop 1⟩] }
#guard !verify false findClean findOpt 0 0 { findCert with gaps := [⟨1, 1, findWhy.map fun e => { e with w := Checked.W128.neg1 }⟩] }
#guard !verify false findClean findOpt 0 0 { findCert with gaps := [⟨1, 1, findWhy.map fun e => if e.sk = Checked.SRC_BRANCH then { e with sa := 2 } else e⟩] }
#guard !verify false findClean findOpt 0 0 { findCert with vt := findCert.vt.set! 2 7 }
#guard !verify false findClean findOpt 0 0 { findCert with hints := { findCert.hints with dom := #[0, 0, 1] } }
#guard !verify false findClean findOpt 0 0 { findCert with hints := { findCert.hints with reach := #[true, true, false] } }

structure Loop where
  ty : Ty := 1
  op : Total := .lt
  bound : Vid := 0
  left : Opnd := .val 4
  from_ : Int := 0
  step : Int := 1
  inBody : List Inst := []
  after : List Inst := []

def Loop.body (l : Loop) (checks : Bool) : Array Block :=
  let keep := fun (is : List Inst) => if checks then is else is.filter (·.op != .checkBounds)
  #[⟨[(0, 4), (1, 4), (2, l.ty)], #[⟨some 3, .sliceLen, some 1, [.val l.bound], [some 4], none⟩], .br ⟨1, [.int l.from_ (some l.ty)]⟩⟩,
    ⟨[(4, l.ty)], #[⟨some 5, .total l.op, some 2, [l.left, .val 3], [some l.ty, some 1], none⟩], .cbr (.val 5) ⟨2, []⟩ ⟨3, []⟩⟩,
    ⟨[], (lenIn 6 0 :: ⟨some 7, .total .addWrap, some l.ty, [.val 4, .int l.step (some l.ty)], [some l.ty, some l.ty], none⟩ :: keep l.inBody).toArray,
      .br ⟨1, [.val 7]⟩⟩,
    ⟨[], (lenIn 8 0 :: keep l.after).toArray, .ret (some (.int 0 (some 2)))⟩]

def tySigned : Types := { tyFind with keys := tyFind.keys.push (.int true .w64), shapes := tyFind.shapes.push none, lays := tyFind.lays.push ⟨8, 8, []⟩ }

def Loop.says (l : Loop) : String :=
  let m := fun c => { modFind (if c then .lowered else .checked) (l.body c) with tab := { tabFind with types := tySigned } }
  said (check (m true) (m false) 0)

#guard Loop.says { inBody := [checkIn 4 6 7] } == "accepted"
#guard Loop.says { op := .le, inBody := [checkIn 4 6 7] } == "no reason 2.2"
#guard Loop.says { op := .ne, inBody := [checkIn 4 6 7] } == "no reason 2.2"
#guard Loop.says { op := .gt, inBody := [checkIn 4 6 7] } == "no reason 2.2"
#guard Loop.says { bound := 1, inBody := [checkIn 4 6 7] } == "no reason 2.2"
#guard Loop.says { left := .val 2, inBody := [checkIn 4 6 7] } == "no reason 2.2"
#guard Loop.says { inBody := [checkIn 7 6 7] } == "no reason 2.2"
#guard Loop.says { inBody := [checkIn 2 6 7] } == "no reason 2.2"
#guard Loop.says { after := [checkIn 4 8 7] } == "no reason 3.1"
#guard Loop.says { ty := 6, inBody := [checkIn 4 6 7] } == "no reason 2.2"
#guard Loop.says { ty := 6, from_ := -1, inBody := [checkIn 4 6 7] } == "no reason 2.2"

structure Assert where
  op : Total := .lt
  left : Vid := 0
  right : Vid := 2
  first : Opnd := .val 3
  second : Opnd := .val 4
  callee : Array Block := #[
    ⟨[(0, 2), (1, 2)], #[⟨some 2, .total .not, some 2, [.val 0], [some 2], none⟩], .cbr (.val 2) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[⟨none, .panic .bounds, none, [], [], some 9⟩], .unreachable⟩,
    ⟨[], #[], .ret none⟩]
  late : Bool := false
  aside : Bool := false

def Assert.body (a : Assert) (checks : Bool) : Array Block :=
  let call : Inst := ⟨none, .call 1, none, [a.first, a.second], [some 2, some 2], some 5⟩
  let known : List Inst := [lenIn 2 1, ⟨some 3, .total a.op, some 2, [.val a.left, .val a.right], [some 1, some 1], none⟩,
    ltIn 4 2 0]
  let here := if checks then [checkIn 0 2 7] else []
  if a.aside then #[
    ⟨[(0, 1), (1, 4)], known.toArray, .cbr (.val 4) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[call], .br ⟨2, []⟩⟩,
    ⟨[], here.toArray, .ret (some (.int 0 (some 2)))⟩]
  else #[⟨[(0, 1), (1, 4)], (known ++ (if a.late then here ++ [call] else call :: here)).toArray, .ret (some (.int 0 (some 2)))⟩]

def Assert.says (a : Assert) : String :=
  let m := fun c => ({ modFind (if c then .lowered else .checked) (a.body c) with fns := #[
    some ⟨headFind 0 "main.at" [1, 4] 2, [], some (a.body c)⟩,
    some ⟨{ headFind 1 "main.assert" [2, 2] 2 with ret := none }, [], some a.callee⟩] } : Module)
  said (check (m true) (m false) 0)

def swapped : Array Block := #[
  ⟨[(0, 2), (1, 2)], #[], .cbr (.val 0) ⟨1, []⟩ ⟨2, []⟩⟩,
  ⟨[], #[⟨none, .panic .bounds, none, [], [], some 9⟩], .unreachable⟩,
  ⟨[], #[], .ret none⟩]

def straight : Array Block := #[
  ⟨[(0, 2), (1, 2)], #[], .cbr (.val 0) ⟨2, []⟩ ⟨1, []⟩⟩,
  ⟨[], #[⟨none, .panic .bounds, none, [], [], some 9⟩], .unreachable⟩,
  ⟨[], #[], .ret none⟩]

def escapes : Array Block := #[
  ⟨[(0, 2), (1, 2)], #[], .cbr (.val 0) ⟨2, []⟩ ⟨1, []⟩⟩,
  ⟨[], #[], .cbr (.val 1) ⟨2, []⟩ ⟨3, []⟩⟩,
  ⟨[], #[], .ret none⟩,
  ⟨[], #[⟨none, .panic .bounds, none, [], [], some 9⟩], .unreachable⟩]

def spins : Array Block := #[
  ⟨[(0, 2), (1, 2)], #[], .cbr (.val 0) ⟨2, []⟩ ⟨1, []⟩⟩,
  ⟨[], #[], .br ⟨1, []⟩⟩,
  ⟨[], #[], .ret none⟩]

#guard Assert.says {} == "accepted"
#guard Assert.says { callee := straight } == "accepted"
#guard Assert.says { callee := spins } == "accepted"
#guard Assert.says { op := .ge } == "no reason 0.4"
#guard Assert.says { op := .le } == "no reason 0.4"
#guard Assert.says { left := 2, right := 0 } == "no reason 0.4"
#guard Assert.says { first := .val 4, second := .val 3 } == "no reason 0.4"
#guard Assert.says { callee := swapped } == "no reason 0.4"
#guard Assert.says { callee := escapes } == "no reason 0.4"
#guard Assert.says { late := true } == "no reason 0.3"
#guard Assert.says { aside := true } == "no reason 2.0"

structure Proved where
  first : Total := .lt
  bound : Int := 4
  second : Total := .lt
  limit : Int := 4
  onYes : Bool := true
  swap : Bool := false
  keep : Bool := false
  goal : Nat := 3
  value : Int := 1

def Proved.input (p : Proved) : Array Block :=
  let cmp (r : Vid) (o : Total) (z : Int) : Inst := ⟨some r, .total o, some 2, [.val 0, .int z (some 1)], [some 1, some 1], none⟩
  let ends (b : Bool) : Inst × Term := (cmp 2 p.second p.limit, if b then .cbr (.val 2) ⟨4, [.int p.value (some 1)]⟩ ⟨3, []⟩ else .ret (some (.int 0 (some 1))))
  #[⟨[(0, 1)], #[cmp 1 p.first p.bound], .cbr (.val 1) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], if p.onYes then #[(ends true).1] else #[], (ends p.onYes).2⟩,
    ⟨[], if p.onYes then #[] else #[(ends true).1], (ends !p.onYes).2⟩,
    ⟨[], #[⟨none, .panic .contract, none, [], [], some 9⟩], .unreachable⟩,
    ⟨[(3, 1)], #[], .ret (some (.val 3))⟩]

def Proved.output (p : Proved) : Array Block :=
  let y := p.input
  if p.keep then y.modify (if p.onYes then 1 else 2) fun b => { b with term := .br ⟨p.goal, [.int 1 (some 1)]⟩ }
  else (y.eraseIdxIfInBounds 3).mapIdx fun i b =>
    if i == 0 && p.swap then { b with term := .cbr (.val 1) ⟨2, []⟩ ⟨1, []⟩ }
    else if i == (if p.onYes then 1 else 2) then { b with term := .br ⟨p.goal, [.int 1 (some 1)]⟩ } else b

def Proved.says (p : Proved) : String :=
  let m (b : Array Block) : Module := { modFind .checked b with fns := #[some ⟨headFind 0 "main.small" [1] 1, [], some b⟩] }
  said (check (m p.input) (m p.output) 0)

#guard Proved.says {} == "accepted"
#guard Proved.says { keep := true, goal := 4 } == "accepted"
#guard Proved.says { limit := 5 } == "accepted"
#guard Proved.says { second := .le } == "accepted"
#guard Proved.says { second := .ne } == "no reason 1.1"
#guard Proved.says { limit := 3 } == "no reason 1.1"
#guard Proved.says { second := .gt } == "no reason 1.1"
#guard Proved.says { first := .le } == "no reason 1.1"
#guard Proved.says { onYes := false } == "no reason 2.1"
#guard Proved.says { onYes := false, second := .ge } == "accepted"
#guard Proved.says { swap := true } != "accepted"
#guard Proved.says { goal := 2 } != "accepted"
#guard Proved.says { keep := true, goal := 3 } != "accepted"
#guard Proved.says { value := 2 } == "differs 1.1: the end of the block"

structure Copy where
  claim : Claim := ⟨false, true, .par 1, .lenPar 0, -1⟩
  test : Total := .lt
  guard_ : Total := .lt
  passIndex : Vid := 1
  passSlice : Vid := 0
  otherwise : Bool := false
  keepTest : Bool := false
  callee : Nat := 1
  named : FnName := ⟨[1], true⟩
  mark : Bool := false
  boot : Option FnId := none
  extra : List Inst := []

def Copy.get (p : Copy) (copy : Bool) : Array Block := #[
  ⟨[(0, 4), (1, 1)], #[lenIn 2 0, ⟨some 3, .total p.test, some 2, [.val 1, .val 2], [some 1, some 1], none⟩], .cbr (.val 3) ⟨2, []⟩ ⟨1, []⟩⟩,
  ⟨[], if copy && !p.keepTest then #[] else #[⟨none, .panic .contract, none, [], [], some 9⟩], .unreachable⟩,
  ⟨[], (if copy then p.extra else checkIn 1 2 7 :: p.extra).toArray, .ret (some (.val 2))⟩]

def Copy.user (p : Copy) (to : FnId) : Array Block :=
  let use : Block := ⟨[], #[callIn 5 to 1 [.val p.passSlice, .val p.passIndex] [some 4, some 1] 8], .ret (some (.val 5))⟩
  let none_ : Block := ⟨[], #[], .ret (some (.int 0 (some 1)))⟩
  #[⟨[(0, 4), (1, 1), (2, 4), (6, 1)], #[lenIn 3 0, ⟨some 4, .total p.guard_, some 2, [.val 1, .val 3], [some 1, some 1], none⟩],
      .cbr (.val 4) ⟨1, []⟩ ⟨2, []⟩⟩,
    if p.otherwise then none_ else use, if p.otherwise then use else none_]

def Copy.pair (p : Copy) : Module × Module :=
  let user (to : FnId) : Option Fn := some ⟨headFind 0 "main.user" [4, 1, 4, 1] 1, [], some (p.user to)⟩
  let get (h : Head → Head) (cs : List Claim) (b : Array Block) : Option Fn := some ⟨h (headFind 1 "main.get" [4, 1] 1), cs, some b⟩
  let tab := { tabFind with main := p.boot }
  (⟨tab, .lowered, #[user (if p.mark then 2 else 1), get id [] (p.get false), none]⟩,
    ⟨tab, .checked, #[user 2, get id [] (p.get false), get (fun h => { h with name := p.named }) [p.claim] (p.get true)]⟩)

def Copy.says (p : Copy) : String × String := (said (check p.pair.1 p.pair.2 0), said (check p.pair.1 p.pair.2 2))

#guard Copy.says {} == ("accepted", "accepted")
#guard Copy.says { keepTest := true } == ("accepted", "accepted")
#guard Copy.says { claim := ⟨false, true, .par 1, .lenPar 0, 0⟩ } == ("accepted", "no reason 0.2")
#guard Copy.says { claim := ⟨false, true, .par 1, .lenPar 0, -2⟩ } == ("no reason 1.0", "accepted")
#guard Copy.says { claim := ⟨true, true, .par 1, .lenPar 0, -1⟩ } == ("accepted", "no reason 0.2")
#guard Copy.says { claim := ⟨false, true, .par 7, .lenPar 0, -1⟩ } == ("no reason 1.0", "no reason 0.2")
#guard Copy.says { guard_ := .le } == ("no reason 1.0", "accepted")
#guard Copy.says { otherwise := true } == ("no reason 2.0", "accepted")
#guard Copy.says { passIndex := 6 } == ("no reason 1.0", "accepted")
#guard Copy.says { passSlice := 2 } == ("no reason 1.0", "accepted")
#guard Copy.says { test := .ne } == ("accepted", "no reason 0.2")
#guard Copy.says { test := .ne, keepTest := true } == ("accepted", "accepted")
#guard Copy.says { test := .ne, keepTest := true, claim := ⟨false, true, .par 1, .lenPar 0, 0⟩ } == ("accepted", "no reason 2.0")
#guard Copy.says { test := .ne, keepTest := true, claim := ⟨true, true, .par 1, .lenPar 0, -1⟩ } == ("accepted", "no reason 2.0")
#guard Copy.says { test := .gt } == ("accepted", "no reason 0.2")
#guard (Copy.says { named := ⟨[1], false⟩ }).1 == "accepted"
#guard Copy.says { named := ⟨[3], true⟩ } == ("differs 1.0: an instruction that is no check", "unsupported: a function the first text lacks")
#guard (Copy.says { mark := true }).2 == "search: the certificate that was found does not pass"
#guard (Copy.says { boot := some 2 }).2 == "search: the certificate that was found does not pass"
#guard (Copy.says { boot := some 0 }) == ("accepted", "accepted")

def Copy.bare (p : Copy) : String :=
  let get (cs : List Claim) (b : Array Block) : Option Fn := some ⟨headFind 1 "main.get" [4, 1] 1, cs, some b⟩
  said (check ⟨tabFind, .lowered, #[none, get [] (p.get false)]⟩ ⟨tabFind, .lowered, #[none, get [p.claim] (p.get true)]⟩ 1)

#guard Copy.bare {} == "unsupported: a function without its contract test that is entered under its own number"
#guard Copy.bare { claim := ⟨false, true, .par 1, .lenPar 0, 0⟩ } == "no reason 0.2"
#guard Copy.bare { keepTest := true } == "accepted"

def Copy.called (p : Copy) (mark : Head → Head := id) (extra : List Inst := []) : String :=
  let get (cs : List Claim) (b : Array Block) : Option Fn := some ⟨mark (headFind 1 "main.get" [4, 1] 1), cs, some b⟩
  let user : Option Fn := some ⟨headFind 0 "main.user" [4, 1, 4, 1] 1, [], some ((p.user 1).modify 2 fun b => { b with insts := b.insts ++ extra.toArray })⟩
  let tab := { tabFind with main := p.boot }
  said (check ⟨tab, .lowered, #[user, get [] (p.get false)]⟩ ⟨tab, .checked, #[user, get [p.claim] (p.get true)]⟩ 1)

def ungrounded : String := "unsupported: a function without its contract test that is entered under its own number"

#guard Copy.called {} == ungrounded
#guard Copy.called { passIndex := 6 } == "no reason 0.2"
#guard Copy.called { guard_ := .le } == "no reason 0.2"
#guard Copy.called { otherwise := true } == "no reason 0.2"
#guard Copy.called { boot := some 1 } == "no reason 0.2"
#guard Copy.called {} (fun h => { h with symbol := some "get" }) == "no reason 0.2"
#guard Copy.called {} id [⟨some 9, .fnMake 1, some 1, [], [], none⟩] == "no reason 0.2"

def promised (results : List Opnd) (limit : Int := 4) (inner : List Inst := []) : String :=
  let small : Array Block := (results.map fun o => (⟨[], #[], .ret (some o)⟩ : Block)).toArray.modify 0 fun b => { b with insts := inner.toArray }
  let call : Inst := ⟨some 1, .call 1, some 1, [], [], some 8⟩
  let test : Inst := ⟨none, .checkBounds, none, [.val 1, .int limit (some 1)], [some 1, some 1], some 7⟩
  let m (l : Level) (is : List Inst) : Module := ⟨tabFind, l, #[
    some ⟨headFind 0 "main.user" [] 1, [], some #[⟨[], is.toArray, .ret (some (.val 1))⟩]⟩,
    some ⟨headFind 1 "main.small" [] 1, [⟨true, true, .result, .zero, 3⟩], some small⟩]⟩
  said (check (m .lowered [call, test]) (m .checked [call]) 0)

#guard promised [.int 3 (some 1)] == "accepted"
#guard promised [.int 4 (some 1)] == "no reason 0.1"
#guard promised [.int 19 (some 1)] == "no reason 0.1"
#guard promised [.int 3 (some 1)] 3 == "no reason 0.1"
#guard promised [.val 5] 4 [⟨some 5, .call 1, some 1, [], [], some 8⟩] == "accepted"

def bound (a b : Opnd) : Inst := ⟨none, .checkBounds, none, [a, b], [some 1, some 1], some 7⟩

def derived (inner : List Inst) (last : Inst) (params : List Ty := [1, 1]) : String :=
  let m (l : Level) (is : List Inst) : Module := { modFind l #[] with fns := #[
    some ⟨headFind 0 "main.derived" params 1, [], some #[⟨params.zipIdx.map (fun p => (p.2, p.1)), is.toArray, .ret (some (.int 0 (some 1)))⟩]⟩] }
  said (check (m .lowered (inner ++ [last])) (m .checked inner) 0)

def step (o : Op) (a b : Opnd) (t : Ty := 1) (r : Vid := 9) : Inst := ⟨some r, o, some t, [a, b], [some t, some t], some 6⟩
def num (z : Int) (t : Ty := 1) : Opnd := .int z (some t)

#guard derived [step (.total .and) (.val 0) (num 7)] (bound (.val 9) (num 8)) == "accepted"
#guard derived [step (.total .and) (num 7) (.val 0)] (bound (.val 9) (num 8)) == "accepted"
#guard derived [step (.total .and) (.val 0) (num 8)] (bound (.val 9) (num 8)) == "no reason 0.1"
#guard derived [step (.total .or) (.val 0) (num 7)] (bound (.val 9) (num 8)) == "no reason 0.1"
#guard derived [step (.total .xor) (.val 0) (num 7)] (bound (.val 9) (num 8)) == "no reason 0.1"
#guard derived [step (.arith .rem) (.val 0) (num 8)] (bound (.val 9) (num 8)) == "accepted"
#guard derived [step (.arith .rem) (.val 0) (num 9)] (bound (.val 9) (num 8)) == "no reason 0.1"
#guard derived [step (.arith .rem) (num 8) (.val 0)] (bound (.val 9) (num 8)) == "no reason 0.1"
#guard derived [step (.arith .shr) (.val 0) (num 61)] (bound (.val 9) (num 8)) == "accepted"
#guard derived [step (.arith .shr) (.val 0) (num 60)] (bound (.val 9) (num 8)) == "no reason 0.1"
#guard derived [step (.arith .shr) (num 61) (.val 0)] (bound (.val 9) (num 8)) == "no reason 0.1"
#guard derived [step (.total .subWrap) (num 7) (.val 0)] (bound (.val 9) (num 8)) == "no reason 0.1"

#guard derived [bound (num 5) (.val 0), step (.total .subSat) (.val 0) (num 3)] (bound (num 2) (.val 9)) == "accepted"
#guard derived [bound (num 5) (.val 0), step (.total .subSat) (.val 0) (num 3)] (bound (num 3) (.val 9)) == "no reason 0.2"
#guard derived [bound (num 5) (.val 0), step (.total .subWrap) (.val 0) (num 3)] (bound (num 2) (.val 9)) == "no reason 0.2"
#guard derived [bound (num 5) (.val 0), step (.total .subSat) (.val 1) (num 3)] (bound (num 2) (.val 9)) == "no reason 0.2"

def castTo (c : Cast) (t s : Ty) (r a : Vid) : Inst := ⟨some r, .cast c, some t, [.val a], [some s], none⟩

#guard derived [step (.total .and) (.val 0) (num 7 0) 0 8, castTo .exact 1 0 9 8] (bound (.val 9) (num 8)) [0, 1] == "accepted"
#guard derived [step (.total .and) (.val 0) (num 8 0) 0 8, castTo .exact 1 0 9 8] (bound (.val 9) (num 8)) [0, 1] == "no reason 0.2"
#guard derived [step (.total .and) (.val 0) (num 7 0) 0 8, castTo .exact 1 0 9 0] (bound (.val 9) (num 8)) [0, 1] == "no reason 0.2"
#guard derived [bound (.val 0) (num 8), castTo .wrap 0 1 8 0, castTo .exact 1 0 9 8] (bound (.val 9) (num 8)) == "no reason 0.3"
#guard derived [castTo .wrap 0 1 8 0, castTo .exact 1 0 9 8, bound (.val 9) (num 8)] (bound (.val 0) (num 8)) == "no reason 0.3"

def made (n : Opnd) : List Inst := [⟨some 9, .sliceMake, some 4, [.val 0, n], [some 5, some 1], none⟩, lenIn 8 9]

#guard derived (made (num 8)) (bound (num 7) (.val 8)) [5, 1] == "accepted"
#guard derived (made (num 8)) (bound (num 8) (.val 8)) [5, 1] == "no reason 0.2"
#guard derived (made (.val 1)) (bound (num 7) (.val 8)) [5, 1] == "no reason 0.2"
#guard derived (bound (num 7) (.val 1) :: made (.val 1)) (bound (num 7) (.val 8)) [5, 1] == "accepted"

def literal (z : Int) (arm : Int) : String :=
  let end_ (n : Int) : Block := ⟨[], #[], .ret (some (.int n (some 1)))⟩
  let get (b : Array Block) : Option Fn := some ⟨headFind 1 "main.get" [] 1, [], some b⟩
  said (check ⟨tabFind, .lowered, #[get #[⟨[], #[], .cbr (.int z none) ⟨2, []⟩ ⟨1, []⟩⟩, end_ 5, end_ 6]]⟩
    ⟨tabFind, .lowered, #[get #[⟨[], #[], .br ⟨1, []⟩⟩, end_ arm]]⟩ 0)

#guard literal 1 6 == "accepted"
#guard literal 1 5 != "accepted"
#guard literal 0 6 != "accepted"
#guard literal 0 5 != "accepted"

end Ir.Elide.Planted
