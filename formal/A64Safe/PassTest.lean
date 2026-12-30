import A64Safe.PassGlue
import A64Safe.PassNames
import A64Safe.PassText
import A64Safe.NeedEnd

set_option autoImplicit false
set_option maxRecDepth 100000

namespace A64Safe.Pass.Test

open A64 A64Run A64Safe A64Safe.Need A64Safe.Pass

def gives (b : Back) : Fn := { code := [], sig := { args := [], ret := .x, depth := 0, keep := [], exact := false }, lo := 0, size := 0, heads := [], callees := [], deals := [(0, { back := b })] }

#guard noHands (gives .any)
#guard noHands (gives (.same 0))
#guard noHands (gives (.inside 0 (.lit 8)))
#guard !noHands (gives (.fresh (.lit 8)))
#guard !noHands { gives .any with deals := [(0, Known.free)] }

def reads : Contract := { name := "reads", args := [.x, .x], parts := [{ base := .arg 0, rd := .arg 1, wr := .lit 0 }] }

def right : Deal := { name := "reads", args := [.x, .x], spans := [{ at_ := 0, size := .arg 1 }], back := .any, tidy := true }

#guard dealOf reads .x == some right
#guard dealOf reads .x != some { right with spans := [] }
#guard dealOf reads .x != some { right with spans := [{ at_ := 0, size := .lit 1 }] }
#guard dealOf { reads with parts := [{ base := .arg 0, rd := .arg 1, wr := .arg 1 }] } .x != some right
#guard (dealOf { reads with apart := [(0, 1)] } .x).isNone

example : Made reads .x right := made_of (by kernel_rfl)

#guard !right.needOk noMem noMem [.val (.x 0#64), .val (.x 1#64)]
#guard right.needOk noMem noMem [.val (.x 0#64), .val (.x 0#64)]

example (x : Ctx) (h : reads.GivenAt x) (h0 : ∀ a : BitVec 64, a.toNat < 4096 → x.M a = none) : reads.HoldsAt x :=
  ⟨h.1, h.2.1, h.2.2, real_low h0 reads.parts x.ps x.zs h.1 fun _ hp => by cases List.mem_singleton.1 hp; exact .inr ⟨rfl, show 0 < 4096 by decide⟩⟩

#guard namesIn "f\t\toutside\topen\tf.outside\tx [assume one_thread] [assume aligned:atomic]; [assume malloc:noreuse table:fixed]" == ["one_thread", "aligned:atomic", "malloc:noreuse", "table:fixed"]
#guard namesIn "f; assumes a CPU without pointer authentication (hints)" == ["no_pac"]
#guard (claim "f" "32" ["one_thread"] ["f\t\twhole\topen\tf.settled\tx; [assume contract:abort]"]).map namesIn ==
  [["buffers", "stack:32", "top_byte", "one_thread", "contract:abort"], ["buffers", "stack:32", "top_byte", "one_thread", "contract:abort"]]
#guard lastIn "f\t\twhole\topen\tf.settled\tevery run ends or stops in abort, exit, which does not return, no division by 0" == " or stops in abort, exit, which does not return"
#guard lastIn "f\t\twhole\topen\tf.settled\tevery run ends, no division by 0" == ""
#guard (claim "f" "32" [] ["f\t\twhole\topen\tf.settled\tx", "f\t+0x8\tcrosses\topen\tf.settled\ty"]).map namesIn == [["buffers", "stack:32", "top_byte"], ["buffers", "stack:32", "top_byte"], []]
#guard (claim "f" "((8-a0)+1)*48" [] ["f\t\twhole\topen\tf.settled\tx"] "432").map namesIn == [["buffers", "stack:432", "top_byte"], ["buffers", "stack:432", "top_byte"]]
#guard namesIn ("x" ++ OutRow.roomNote "theorem f.vc0 (hb0 : p) (hnn1 : q) (hzp2 : r) (hnn1 : q) (hap0_1 : s)") == ["not_null:a1", "ends:a2", "objects:apart"]
#guard OutRow.roomNote "theorem f.vc0 (hb0 : p) : hnn1 := by" == ""
#guard namesIn "f; g0 is a whole section of 16 bytes" == ["globals:section"]
#guard wholeNames ["f\t\twhole\topen\tf.settled\tx; [assume excl_ends]", "f\t\tend\tunknown\t\ty [assume lucky]"] == ["excl_ends"]

#print axioms own_obeys
#print axioms strange_of
#print axioms args_mix

def table : Contract := ofLens "table" [.x] true false [⟨.arg 0, .lit 16⟩, ⟨.glob 0, .lit 64⟩]

example {M : Mem} {q : BitVec 64} (c : Covers [(q, 64)] M) : ∀ b, b ∈ globs [q] table.parts → ∀ y : BitVec 64, (y - b.1).toNat < b.2 → (M y).isSome = true :=
  some_globs (B := [(q, 64)]) (by kernel_rfl) c

example : globs [0#64] table.parts ≠ [(0#64, 32)] := by decide

def mixed (code : String) (args : List String) : Option Contract := (OutRow.reqOf s!"fn f w {args.length} {" ".intercalate args} 0 {code}").bind fun r =>
  match A64Run.OutPlan.planO (OutRow.askOf r []) with
    | .ok l => match shapeOf "f" r.args [] l true with
      | .ok s => some s.contract
      | .error _ => none
    | .error _ => none

#guard mixed "b9400000 d65f03c0" ["d", "p4@3", "d", "w"] == some (ofLens "f" [.x, .w] true false [⟨.arg 0, .mul (.lit 4) (.arg 1)⟩])
#guard mixed "b9400020 d65f03c0" ["w", "d", "p4*2"] == some (ofLens "f" [.w, .x] true false [⟨.arg 1, .lit 8⟩])
#guard mixed "b9400000 d65f03c0" ["p4", "d"] == none
#guard mixed "b9400000 d65f03c0" ["d", "p4@0"] == none
#guard mixed "b9400000 d65f03c0" ["p4*1", "p4@0"] == none

#guard (formed "fn f w 1 B:0:16:-:1 1 !g 94000000 d65f03c0").map (fun r => (r.args.map (·.size), r.forms.length, (onlyNull r).map (·.1))) == some ([1], 1, some 0)
#guard (formed "fn f w 2 B:4:0:1:1 w 1 !g 94000000 d65f03c0").map (fun r => (filledIn r).args.map (·.cnt)) == some [.arg 1, .none]
#guard (formed "fn f w 2 B:4:0:1s:1 w 1 !g 94000000 d65f03c0").isNone
#guard (formed "fn f w 2 B:4:8:1:1 w 1 !g 94000000 d65f03c0").isNone
#guard (formed "fn f w 1 B:0:16:-:1 1 !free 94000000 d65f03c0").isNone
#guard (formed "fn f w 1 B:0:16:-:0 0 d65f03c0").isNone
#guard (OutRow.reqOf "fn f w 1 B:0:16:-:1 0 d65f03c0").isNone

end A64Safe.Pass.Test
