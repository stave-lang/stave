import A64Safe.ChkWhole

set_option autoImplicit false
set_option maxRecDepth 100000

open A64 A64Run A64Run.OutPlan A64Safe.OutRow A64Safe.Chk

namespace A64Safe.Chk.CalmTest

def closes (pre fn : String) : Bool := match reqOf fn with
  | some r => match toldC (preOf pre) (wantsOf pre) r with
    | .ok t => (t.lean.splitOn "A64Safe.Chk.calm_").length == 2 && (t.lean.splitOn ".settled").length > 1
    | .error _ => false
  | none => false

def still (pre fn : String) : Option Bool := do
  let r0 ← reqOf fn
  let r := { r0 with strangers := r0.callees ++ r0.strangers, callees := [] }
  let l ← (planO (askOf r [])).toOption
  return !(trapsOf l.blocks).isEmpty && silentOk l (studyC (preOf pre) (wantsOf pre) l (trapsOf l.blocks)).P

def room_ : String := "pre r:1:4503599627370480"
def even_ : String := " f:x:0:9223372036854775808*0:0:0 f:x:0:4611686018427387904*0:0:0"
def null_ : String := "fn null w 1 p4*4 0 b4000060 b9400000 d65f03c0 d42aa2c0"
def past_ : String := "fn past w 1 p4*4 0 b4000060 b9401000 d65f03c0 d42aa2c0"
def odd_ : String := "fn odd w 1 p4*4 0 f240041f 54000061 b9400000 d65f03c0 d42aa2c0"
def seen_ : String := "fn seen w 1 p4*4 0 b9400008 34000068 2a0803e0 d65f03c0 d42aa2c0"

#guard closes (room_ ++ " a:1:1:4503599627370496") null_
#guard !closes ("pre r:0:4503599627370480 a:1:1:4503599627370496") null_
#guard !closes (room_ ++ " a:1:1:4503599627370496") past_
#guard still (room_ ++ " a:1:1:4503599627370496") past_ == some true
#guard closes (room_ ++ even_ ++ " a:2:1:4503599627370496") odd_
#guard !closes (room_ ++ " a:2:1:4503599627370496") odd_
#guard still (room_ ++ " a:0:1:4503599627370496") seen_ == some false

def read_ (a : E) : List Blk := [⟨[], .callP .w (outBase + 4) [(.x, a), (.x, .lit 7)] (.ret (.lit 0))⟩]

#guard trapsOf [⟨[], astray 7⟩] == [7]
#guard hush [⟨[], astray 7⟩] == [⟨[], .ret (.lit 0)⟩]
#guard trapsOf (read_ (.lit 0)) == []
#guard hush (read_ (.lit 0)) == read_ (.lit 0)
#guard trapIn 5 [(.w, .lit 0), (.x, .lit 7)] == none
#guard trapIn outBase [(.w, .lit 1), (.x, .lit 7)] == none
#guard trapsOf [⟨[], .ite (.cmp .eq .x (.var .x 0) (.lit 0)) (astray 3) (.bind .x (.val (.lit 1)) (astray 5))⟩] == [3, 5]
#guard nearAll 1 (2 ^ 52) [⟨9, 1, 2 ^ 52, 0, true⟩]
#guard !nearAll 1 (2 ^ 52) [⟨9, 2, 2 ^ 52, 0, true⟩]
#guard !nearAll 1 (2 ^ 52) [⟨9, 1, 2 ^ 51, 0, true⟩]
#guard !nearAll 1 (2 ^ 52) [⟨9, 1, 2 ^ 52, 2, false⟩]
#guard !nearAll 0 (2 ^ 64) []

theorem trap_heard : ¬ Quiet .x [⟨[], astray 7⟩] [] {} [] :=
  fun h => h 1 [] noMem [] rfl rfl ⟨trivial, trivial, trivial⟩ 7 (List.mem_singleton.2 rfl) rfl

#print axioms trap_heard
#print axioms calm_plain
#print axioms calm_plain_g
#print axioms calm_plain_fields
#print axioms calm_plain_fields_g
#print axioms calm_ask
#print axioms calm_ask_g

end A64Safe.Chk.CalmTest
