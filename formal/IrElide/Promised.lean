import IrElide.Planted
set_option autoImplicit false

namespace Ir.Elide.Planted

structure Vouch where
  rows : List Claim := [⟨false, true, .par 0, .zero, 3⟩]
  others : List Claim := []
  asked : Vid := 0
  limit : Int := 4
  first : Opnd := .val 0
  second : Opnd := .int 3 (some 1)
  stops : Bool := true
  pass : List Opnd := [.val 0, .val 1]
  used : Opnd := .val 0
  bound_ : Int := 4
  early : Bool := false
  aside : Bool := false

def Vouch.callee (v : Vouch) : Array Block := #[
  ⟨[(0, 1), (1, 1)], #[⟨some 2, .total .lt, some 2, [.val v.asked, .int v.limit (some 1)], [some 1, some 1], none⟩], .cbr (.val 2) ⟨1, []⟩ ⟨2, []⟩⟩,
  ⟨[], #[], .ret (some v.first)⟩,
  if v.stops then ⟨[], #[⟨none, .panic .contract, none, [], [], some 9⟩], .unreachable⟩ else ⟨[], #[], .ret (some v.second)⟩]

def Vouch.user (v : Vouch) (checks : Bool) : Array Block :=
  let call := callIn 9 1 1 v.pass [some 1, some 1] 8
  let test : List Inst := if checks then [⟨none, .checkBounds, none, [v.used, .int v.bound_ (some 1)], [some 1, some 1], some 7⟩] else []
  let done : Term := .ret (some (.int 0 (some 1)))
  if v.aside then #[⟨[(0, 1), (1, 1), (3, 2)], #[], .cbr (.val 3) ⟨1, []⟩ ⟨2, []⟩⟩, ⟨[], #[call], .br ⟨2, []⟩⟩, ⟨[], test.toArray, done⟩]
  else #[⟨[(0, 1), (1, 1), (3, 2)], (if v.early then test ++ [call] else call :: test).toArray, done⟩]

def Vouch.pair (v : Vouch) : Module × Module :=
  let m (l : Level) (c : Bool) : Module := ⟨tabFind, l, #[
    some ⟨headFind 0 "main.user" [1, 1, 2] 1, [], some (v.user c)⟩,
    some ⟨headFind 1 "main.small" [1, 1] 1, v.rows, some v.callee⟩,
    some ⟨headFind 2 "main.other" [1, 1] 1, v.others, some v.callee⟩]⟩
  (m .lowered true, m .checked false)

def Vouch.says (v : Vouch) : String := said (check v.pair.1 v.pair.2 0)

def three : Claim := ⟨true, true, .result, .zero, 3⟩

#guard Vouch.says {} == "accepted"
#guard Vouch.says { bound_ := 3 } == "no reason 0.1"
#guard Vouch.says { rows := [⟨false, true, .par 0, .zero, 2⟩], bound_ := 3 } == "no reason 0.1"
#guard Vouch.says { limit := 5 } == "no reason 0.1"
#guard Vouch.says { stops := false } == "no reason 0.1"
#guard Vouch.says { early := true } == "no reason 0.0"
#guard Vouch.says { aside := true } == "no reason 2.0"
#guard Vouch.says { used := .val 1 } == "no reason 0.1"
#guard Vouch.says { asked := 1 } == "no reason 0.1"
#guard Vouch.says { asked := 1, rows := [⟨false, true, .par 1, .zero, 3⟩] } == "no reason 0.1"
#guard Vouch.says { asked := 1, rows := [⟨false, true, .par 1, .zero, 3⟩], used := .val 1 } == "accepted"
#guard Vouch.says { pass := [.val 1, .val 0] } == "no reason 0.1"
#guard Vouch.says { pass := [.val 1, .val 0], used := .val 1 } == "accepted"
#guard Vouch.says { rows := [], others := [⟨false, true, .par 0, .zero, 3⟩] } == "no reason 0.1"
#guard Vouch.says { rows := [three], used := .val 9 } == "accepted"
#guard Vouch.says { rows := [three], used := .val 9, stops := false } == "accepted"
#guard Vouch.says { rows := [three], used := .val 9, stops := false, second := .int 4 (some 1) } == "no reason 0.1"
#guard Vouch.says { rows := [three], used := .val 9, stops := false, first := .val 1 } == "no reason 0.1"
#guard Vouch.says { rows := [three], used := .val 0 } == "no reason 0.1"
#guard Vouch.says { rows := [⟨true, true, .result, .par 1, 0⟩], used := .val 9, first := .val 1, bound_ := 4 } == "no reason 0.1"

def Vouch.forged (v : Vouch) (f : Cert → Cert) : Bool :=
  match find false v.pair.1 v.pair.2 0 0 false with
  | .ok c => verify false v.pair.1 v.pair.2 0 0 (f c)
  | .error _ => true

def shift (r : Checked.SumRow) : Checked.SumRow := { r with w := words 2 }

#guard Vouch.forged {} id
#guard !Vouch.forged {} fun c => { c with oaths := [] }
#guard !Vouch.forged {} fun c => { c with oaths := c.oaths.map fun o => { o with fn := 2 } }
#guard !Vouch.forged {} fun c => { c with oaths := c.oaths.map fun o => { o with whys := [] } }
#guard !Vouch.forged {} fun c => { c with oaths := c.oaths.map fun o => { o with rows := o.rows.map shift } }
#guard !Vouch.forged {} fun c => { c with oaths := c.oaths.map fun o => { o with rows := o.rows.map shift }, vows := c.vows.map fun s => { s with rows := s.rows.map shift } }
#guard !Vouch.forged {} fun c => { c with vows := c.vows.map fun s => { s with fn := 2 } }
#guard !Vouch.forged {} fun c => { c with vows := c.vows.map fun s => { s with ks := [0] } }

structure Again where
  base : Opnd := .int 0 (some 1)
  back_ : Opnd := .val 5
  bound_ : Int := 4
  claim : Claim := three

def Again.body (a : Again) (checks : Bool) : Array Block :=
  let test : List Inst := if checks then [⟨none, .checkBounds, none, [.val 5, .int a.bound_ (some 1)], [some 1, some 1], some 7⟩] else []
  #[⟨[(0, 1)], #[⟨some 1, .total .eq, some 2, [.val 0, .int 0 (some 1)], [some 1, some 1], none⟩], .cbr (.val 1) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[], .ret (some a.base)⟩,
    ⟨[], (⟨some 4, .arith .sub, some 1, [.val 0, .int 1 (some 1)], [some 1, some 1], some 6⟩ :: callIn 5 0 1 [.val 4] [some 1] 8 :: test).toArray, .ret (some a.back_)⟩]

def Again.says (a : Again) : String :=
  let m (l : Level) (c : Bool) : Module := ⟨tabFind, l, #[some ⟨headFind 0 "main.down" [1] 1, [a.claim], some (a.body c)⟩]⟩
  said (check (m .lowered true) (m .checked false) 0)

#guard Again.says {} == "accepted"
#guard Again.says { base := .int 3 (some 1) } == "accepted"
#guard Again.says { base := .int 4 (some 1) } == "no reason 2.2"
#guard Again.says { back_ := .val 0 } == "no reason 2.2"
#guard Again.says { back_ := .val 4 } == "no reason 2.2"
#guard Again.says { bound_ := 3 } == "no reason 2.2"
#guard Again.says { claim := ⟨true, true, .par 0, .zero, 3⟩ } == "no reason 2.2"

end Ir.Elide.Planted
