import A64Safe.OutAllFind
import A64Safe.Lent
import A64Run.KnowTable

set_option autoImplicit false
set_option maxRecDepth 100000

namespace A64Safe.RangeTest

open A64 A64Run

def sum (stop : Cmp) (off : Nat) : List Blk :=
  [⟨[], .ite (.cmp .eq .w (.var .w 1) (.lit 0)) (.ret (.lit 0)) (.jump 1 [(.x, .var .x 0), (.w, .lit 0), (.w, .var .w 1)])⟩,
   ⟨[], .callP .w (outBase + 4) [(.x, .bin .add (.bin .add (.var .x 0) (.lit off)) (.shi .lsl (.var .w 1) 2)), (.x, .lit 5)] <|
      .bind .w (.val (.bin .add (.var .w 1) (.lit 1))) <|
      .ite (.cmp stop .w (.var .w 4) (.var .w 2)) (.jump 1 [(.x, .var .x 0), (.w, .var .w 4), (.w, .var .w 2)]) (.ret (.var .w 3))⟩]

def plan (size hint : Nat) : Lent.Plan := ⟨[.x, .w], [(.var .x 0, .bin .mul (.var .w 1) (.lit size)), (.var .x 0, .lit 0)], [(5, hint)], 0⟩

def twins : List Fact := [⟨.x, ⟨0, [(0, 1), (2, 18446744073709551615)]⟩, 0, 0⟩, ⟨.x, ⟨0, [(1, 1), (3, 18446744073709551615)]⟩, 0, 0⟩]

def loopFacts : List Fact :=
  [⟨.x, ⟨0, [(0, 1), (2, 18446744073709551615)]⟩, 0, 0⟩, ⟨.x, ⟨0, [(1, 1), (4, 18446744073709551615)]⟩, 0, 0⟩, ⟨.x, ⟨0, [(1, 1), (3, 18446744073709551615)]⟩, 1, 4294967295⟩]

def care (sk : List Nat) (fs : List Fact) : Cfg :=
  ⟨[], sk, false, [[.x, .w, .x, .w], [.x, .w, .x, .w, .w]],
    [⟨[(0, 18446744073709551615), (0, 4294967295), (0, 18446744073709551615), (0, 4294967295)], twins, 0, [], []⟩,
     ⟨[(0, 18446744073709551615), (0, 4294967295), (0, 18446744073709551615), (0, 4294967294), (1, 4294967295)], fs, 0, [], []⟩],
    [], 0, [], []⟩

def room : List Rng := [(0, 18446744073709551615), (0, 4294967295)]

example : Lent.ok (plan 4 0) (sum .ult 0) (care [] loopFacts) room = true := by kernel_rfl
example : Lent.ok (plan 4 0) (sum .ule 0) (care [] loopFacts) room = false := by kernel_rfl
example : Lent.ok (plan 4 0) (sum .ult 4) (care [] loopFacts) room = false := by kernel_rfl
example : Lent.ok (plan 4 1) (sum .ult 0) (care [] loopFacts) room = false := by kernel_rfl
example : Lent.ok (plan 3 0) (sum .ult 0) (care [] loopFacts) room = false := by kernel_rfl
example : Lent.ok (plan 4 0) (sum .ult 0) (care [] (loopFacts.take 2)) room = false := by kernel_rfl
example : Lent.ok (plan 4 0) (sum .ult 0) (care [] (loopFacts.drop 1)) room = false := by kernel_rfl
example : Lent.ok (plan 4 0) (sum .ult 0) (care [(16 * 5 + 2)] loopFacts) room = false := by kernel_rfl
example : Lent.ok (plan 4 0) (sum .ult 0) { care [] loopFacts with cut := 1 } room = false := by kernel_rfl
example : Lent.ok (plan 4 0) (sum .ult 0) (care [] loopFacts) (room.take 1) = false := by kernel_rfl

def share (by_ : E) (mask : Nat) : List SBlk :=
  [⟨[], .ite (.cmp .eq .w (.var .w 0) (.lit 0)) (.ret (.lit 0)) (.jump 1 [(.w, .lit 0), (.w, .var .w 0)])⟩,
   ⟨[], .note 3 (.div .w by_) <|
      .bind .w (.val (.bin .udiv (.lit 100) by_)) <|
      .store 4 .w 32 (.shi .lsl (.bin .and (.var .w 0) (.lit mask)) 2) (.var .w 2) <|
      .bind .w (.val (.bin .add (.var .w 0) (.lit 1))) <|
      .ite (.cmp .eq .w (.var .w 3) (.var .w 1)) (.ret (.lit 1)) (.jump 1 [(.w, .var .w 3), (.w, .var .w 1)])⟩]

def ends (term : Bool) (rank : Lin) (low : Nat) : Cfg :=
  ⟨[18446744073709551615, 4294967295, 3], [], term, [[.w], [.w, .w]],
    [⟨[(0, 4294967295)], [], 0, [(.x, ⟨1, []⟩), (.x, ⟨0, []⟩), (.x, ⟨0, []⟩)], []⟩,
     ⟨[(0, 4294967295), (low, 4294967295)], [⟨.w, ⟨0, [(0, 4294967295), (1, 1)]⟩, 1, 4294967295⟩, ⟨.w, ⟨0, [(0, 1), (1, 4294967295)]⟩, 1, 4294967295⟩], 0,
       [(.x, ⟨0, []⟩), (.w, rank), (.x, ⟨0, []⟩)], []⟩],
    [], 0, [], []⟩

def left : Lin := ⟨0, [(0, 4294967295), (1, 1)]⟩

example : All.certAll (share (.var .w 1) 3) (ends true left 1) {} = true := by kernel_rfl
example : All.certAll (share (.var .w 0) 3) (ends true left 1) {} = false := by kernel_rfl
example : All.certAll (share (.var .w 1) 15) (ends true left 1) {} = false := by kernel_rfl
example : All.certAll (share (.var .w 1) 3) (ends false left 1) {} = false := by kernel_rfl
example : All.certAll (share (.var .w 1) 3) (ends true (.atom 0) 1) {} = false := by kernel_rfl
example : All.certAll (share (.var .w 1) 3) (ends true (.atom 1) 1) {} = false := by kernel_rfl
example : All.certAll ((share (.var .w 1) 3).map (All.fenced ⟨[(4, (0, 16))], [], []⟩)) (ends true left 1) {} = true := by kernel_rfl
example : All.certAll ((share (.var .w 1) 3).map (All.fenced ⟨[(4, (0, 12))], [], []⟩)) (ends true left 1) {} = false := by kernel_rfl

def alone : Cfg := ⟨[], [], true, [[]], [⟨[], [], 0, [], []⟩], [], 0, [], []⟩

def slot (h h' : Bool) (o o' : Nat) : List SBlk :=
  [⟨[], .storeN 1 h 16 (.lit o) (.lit 7) <| .loadN 2 h' 16 (.lit o') <| .ret (.var .w 0)⟩]

example : All.certAll (slot false false 4 4) alone {} = true := by kernel_rfl
example : All.certAll (slot false false 4 5) alone {} = false := by kernel_rfl
example : All.certAll (slot false true 4 4) alone {} = false := by kernel_rfl
example : All.certAll (slot true false 4 5) alone {} = true := by kernel_rfl
example : All.certAll (slot true true 14 14) alone {} = true := by kernel_rfl
example : All.certAll (slot true true 15 15) alone {} = false := by kernel_rfl

def index (h : Bool) (size : Nat) : List SBlk :=
  [⟨[], .storeN 1 h 16 (.lit 4) (.lit 7) <| .loadN 2 h 16 (.lit 4) <| .store 3 .w size (.shi .lsl (.var .w 0) 2) (.lit 1) <| .ret (.lit 0)⟩]

example : All.certAll (index false 1024) alone {} = true := by kernel_rfl
example : All.certAll (index false 1023) alone {} = false := by kernel_rfl
example : All.certAll (index true 1024) alone {} = false := by kernel_rfl

def called (m : Move) (by_ : E) : List SBlk := [⟨[.move m], .note 4 (.div .w by_) <| .ret (.lit 0)⟩]

example : All.certAll (called (.deal 3 0 Known.memcpy 0 [.val .x (.lit 8)]) (.lit 1)) alone {} = true := by kernel_rfl
example : All.certAll (called (.deal 3 0 Known.memcpy 0 [.val .x (.lit 8)]) (.var .w 0)) alone {} = false := by kernel_rfl
example : All.certAll (called (.deal 3 0 Known.memcpy 0 [.own 0 (.lit 8)]) (.lit 1)) alone {} = false := by kernel_rfl
example : All.certAll (called (.deal 3 0 { Known.memcpy with gone := true } 0 []) (.lit 1)) alone {} = true := by kernel_rfl
example : All.certAll (called (.deal 3 0 { Known.memcpy with gone := true } 0 [.own 0 (.lit 8)]) (.lit 1)) alone {} = false := by kernel_rfl
example : backs (called (.deal 3 0 { Known.memcpy with gone := true } 0 []) (.lit 1)) = false := by kernel_rfl
example : backs (called (.deal 3 0 Known.memcpy 0 []) (.lit 1)) = true := by kernel_rfl
#guard All.lastS (called (.deal 3 0 Known.abort 0 []) (.lit 1)) == " or stops in abort, which does not return"
#guard All.lastS (called (.deal 3 0 Known.memcpy 0 []) (.lit 1)) == ""

def halted (by_ : E) : List SBlk := [⟨[.note 2 (.div .w by_), .move (.deal 3 0 { Known.memcpy with gone := true } 0 [])], .ret (.lit 0)⟩]

example : All.certAll (halted (.lit 1)) alone {} = true := by kernel_rfl
example : All.certAll (halted (.lit 0)) alone {} = false := by kernel_rfl

example : All.certAll (called (.free (k := false)) (.lit 1)) alone {} = true := by kernel_rfl
example : All.certAll (called (.free (k := false)) (.var .w 0)) alone {} = false := by kernel_rfl
example : All.certAll (called (.live 3 (.lit 8)) (.lit 1)) alone {} = true := by kernel_rfl
example : All.certAll (called (.live 3 (.lit 8)) (.lit 0)) alone {} = false := by kernel_rfl

def owned (h : Bool) : List Blk :=
  [⟨[], .storeN h 16 (.lit 4) (.lit 7) <| .loadN h (.lit 4) <|
      .callP .w (outBase + 4) [(.x, .bin .add (.var .x 0) (.shi .lsl (.var .w 1) 2)), (.x, .lit 5)] <| .ret (.var .w 2)⟩]

def lone (size : Nat) : Lent.Plan := ⟨[.x], [(.var .x 0, .lit size)], [(5, 0)], 0⟩

def pair : Cfg :=
  ⟨[], [], false, [[.x, .x]], [⟨[(0, 18446744073709551615), (0, 18446744073709551615)], [⟨.x, ⟨0, [(0, 1), (1, 18446744073709551615)]⟩, 0, 0⟩], 0, [], []⟩], [], 0, [], []⟩

example : Lent.ok (lone 1024) (owned false) pair [(0, 18446744073709551615)] = true := by kernel_rfl
example : Lent.ok (lone 1023) (owned false) pair [(0, 18446744073709551615)] = false := by kernel_rfl
example : Lent.ok (lone 1024) (owned true) pair [(0, 18446744073709551615)] = false := by kernel_rfl
example : Lent.ok (lone 1024) [⟨[.free (k := false)], .ret (.lit 0)⟩] pair [(0, 18446744073709551615)] = true := by kernel_rfl
example : Lent.ok (lone 1024) [⟨[.live 3 (.lit 1)], .ret (.lit 0)⟩] pair [(0, 18446744073709551615)] = false := by kernel_rfl
example : Lent.ok (lone 1024) [⟨[.deal 3 0 Known.memcpy 0 [.val .x (.var .x 0)]], .ret (.lit 0)⟩] pair [(0, 18446744073709551615)] = false := by kernel_rfl

#print axioms Lent.stays_of
#print axioms Lent.starts
#print axioms All.whole_ask
#print axioms All.whole_plain_g

end A64Safe.RangeTest
