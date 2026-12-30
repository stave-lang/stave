import A64Safe.PassGlue
import A64Safe.PassNames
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

end A64Safe.Pass.Test
