import A64Safe.ChkText

set_option autoImplicit false
set_option maxRecDepth 100000

open A64 A64Run A64Run.OutPlan A64Safe.OutRow A64Safe.Chk

namespace A64Safe.Chk.Test

structure Case where
  o : OLifted
  g : Got
  pre : A64Safe.Ask
  L : List Want

def caseOf (pre fn : String) : Option Case := do
  let r0 ← reqOf fn
  let r := { r0 with strangers := r0.callees ++ r0.strangers, callees := [] }
  let l ← (planO (askOf r [])).toOption
  let p := preOf pre
  let L := wantsOf pre
  return ⟨l, studyC p L l ((brksOf r).map (·.1)), p, L⟩

def Case.holdsC (x : Case) (tw : List (Nat × List Nat)) : Bool := let bs := if x.g.ns.isEmpty then x.o.blocks else onces x.g.ns x.o.blocks; copies tw bs && clean x.g.cfg x.g.P x.o.o.u.size (clone tw bs) x.pre x.L

def Case.holds (x : Case) (c : Cfg) (P : List Nat) (pre : A64Safe.Ask) (L : List Want) : Bool := clean c P x.o.o.u.size (if x.g.ns.isEmpty then x.o.blocks else onces x.g.ns x.o.blocks) pre L

def found (pre fn : String) : Option (List Nat × List Nat) := (caseOf pre fn).map fun x => (x.g.P, x.g.open_)

def right (pre fn : String) : Bool := match caseOf pre fn with
  | some x => !x.g.P.isEmpty && x.holds x.g.cfg x.g.P x.pre x.L
  | none => false

def refused (pre fn : String) (f : Case → Cfg × List Nat × A64Safe.Ask × List Want) : Bool := match caseOf pre fn with
  | some x => let (c, P, p, L) := f x; !(x.holds c P p L)
  | none => false

def tight (h i : Nat) (r : Rng) (c : Cfg) : Cfg := { c with invs := c.invs.modify h fun I => { I with bs := I.bs.set i r } }

def add_ : String := "fn add_bad w 2 w w 0 2b010008 54000086 528009a9 4a090100 d65f03c0 d42aa000"
def any_ : String := "pre r:0:4294967295 r:0:4294967295"
def low_ : String := "pre r:0:1000 r:0:1000"
def use_ : String := "fn use w 1 w 1 !at a9bf7bfd 910003fd @0 f240041f 540000a1 b9400008 11000500 a8c17bfd d65f03c0 d42aa2c0"
def one_ : String := "pre r:0:4294967295 w:2:1:4503599627370496:2"
def heap_ : String := "fn heap w 1 w 3 !malloc !ext_put !free a9be7bfd a9014ff4 910003fd 2a0003f4 52800400 @0 b4000280 aa0003f3 aa1f03e8 92400409 b50002a9 b8286a74 91001108 11006e94 f100811f 54ffff61 b100127f 540001e2 b9400660 @1 b100527f 54000182 b9401674 aa1303e0 @2 14000002 2a1f03f4 2a1403e0 a9414ff4 a8c27bfd d65f03c0 d42aa2c0 d42aa260 d42aa260"
def block_ : String := "pre r:0:4294967295 w:5:0:4503599627370496:4"

def quot_ : String := "fn quot w 2 w w 0 d10083ff b9001be0 b90017e1 b94017e8 34000048 14000003 b9001fff 14000023 b94017e8 31000508 54000040 14000009 b9401be8 52b00009 6b090108 54000040 14000004 b9401be8 b9001fe8 14000017 b9401be9 b9000be9 b94017e8 b9000fe8 52b0000a 6b0a0129 1a9f07e9 3100050a 1a9f07ea 2a0a0129 b90013e9 35000048 14000004 b94013e8 37000068 14000001 d42aa060 b9400be8 b9400fe9 1ac90d08 b9001fe8 14000001 b9401fe0 910083ff d65f03c0"
def full_ : String := "pre r:0:4294967295 r:0:4294967295"

def twinned (f : List (Nat × List Nat) → List (Nat × List Nat)) : Option Bool := (caseOf full_ quot_).map fun x => !x.g.tw.isEmpty && x.holdsC (f x.g.tw)

#guard (found full_ quot_).map (·.2) == some []
#guard twinned id == some true
#guard twinned (fun tw => tw.map fun t => (t.1, t.2.map fun _ => 0)) == some false
#guard twinned (fun tw => tw.set 0 (1, [])) == some false
#guard twinned (fun tw => tw.take 1) == some false
#guard refused full_ quot_ fun x => (x.g.cfg, x.g.P, x.pre, x.L)
def two_ (a : E) : Prog := .callP .w (outBase + 4) [(.x, .var .x 0), (.x, .lit 7)] <| .callP .w (outBase + 4) [(.x, a), (.x, .lit 9)] <| .ret (.bin .add (.var .w 1) (.var .w 2))
def pair_ : Prog := .callP .w (outBase + 4) [(.x, .var .x 0), (.x, .lit 7)] <| .callP .w (outBase + 4) [(.x, .var .x 0), (.x, .lit 7)] <| .ret (.var .w 2)

#guard once [] 1 false (two_ (.var .x 0)) == .callP .w (outBase + 4) [(.x, .var .x 0), (.x, .lit 7)] (.bind .w (.val (.var .w 1)) (.ret (.bin .add (.var .w 1) (.var .w 2))))
#guard once [] 1 false (two_ (.bin .add (.var .x 0) (.lit 4))) == two_ (.bin .add (.var .x 0) (.lit 4))
#guard once [] 1 false pair_ == pair_
#guard !fitting [1, 2] [⟨[], .jump 1 [(.w, .lit 0)]⟩]
#guard recipOk 0xaaaaaaab 33 3
#guard !recipOk 0xaaaaaaaa 33 3
#guard !recipOk 0xaaaaaaab 33 4
#guard recipOk 0xcccccccd 34 5
#guard !recipOk 0xcccccccd 34 10
#guard recipOk 0xcccccccd 35 10

#guard found any_ add_ == some ([], [5])
#guard found low_ add_ == some ([5], [])
#guard right low_ add_
#guard refused any_ add_ fun x => (x.g.cfg, [5], x.pre, x.L)
#guard refused any_ add_ fun x => ({ x.g.cfg with sk := [16 * 5 + 3] }, [5], x.pre, x.L)
#guard refused low_ add_ fun x => (x.g.cfg, x.g.P, preOf any_, x.L)
#guard right one_ use_
#guard refused one_ use_ fun x => (x.g.cfg, x.g.P, x.pre, [])
#guard refused one_ use_ fun x => (x.g.cfg, x.g.P, x.pre, [⟨3, 1, 2 ^ 52, 2, false⟩])
#guard refused one_ use_ fun x => (x.g.cfg, x.g.P, x.pre, [⟨2, 1, 2 ^ 52, 1, false⟩])
#guard refused one_ use_ fun x => (x.g.cfg, x.g.P, x.pre, [⟨2, 1, 2 ^ 52, 2, true⟩])
#guard right block_ heap_
#guard refused block_ heap_ fun x => (x.g.cfg, x.g.P, x.pre, [])
#guard refused block_ heap_ fun x => (tight 2 0 (0, 24) x.g.cfg, x.g.P, x.pre, x.L)
#guard refused block_ heap_ fun x => (tight 2 1 (0, 0) (tight 2 2 (0, 0) x.g.cfg), x.g.P, x.pre, x.L)

def callQ (P : List Nat) (m : Move) : Bool := (movesQ [] P 32 (.ret (.lit 0)) 0 [m] 1).isSome

#guard callQ [] (.deal 5 0 Known.memcpy 0 [.val .x (.lit 1)])
#guard !callQ [5] (.deal 5 0 Known.memcpy 0 [.val .x (.lit 1)])
#guard !callQ [] (.deal 5 0 Known.memcpy 0 [.own 0 (.lit 1)])
#guard callQ [] (.live 5 (.var .x 0))
#guard !callQ [5] (.live 5 (.var .x 0))

#print axioms never_trap
#print axioms checked_on
#print axioms proved_of
#print axioms proved_copy
#print axioms proved_like

end A64Safe.Chk.Test
