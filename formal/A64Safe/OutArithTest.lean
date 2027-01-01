import A64Safe.OutEnd
import A64Safe.RangeTest
import A64Safe.Unset
import A64Run.KnowTable

set_option autoImplicit false
set_option maxRecDepth 100000

namespace A64Safe.ArithTest

open A64 A64Run

section

variable (x y z : BitVec 32) (a b : BitVec 64)

example (h : 3 < y.toNat) : 4 ≤ (y.setWidth 64 &&& 0xfffffffc#64).toNat ∧ (y.setWidth 64 &&& 0xfffffffc#64).toNat % 4 = 0 ∧ (y.setWidth 64 &&& 0xfffffffc#64).toNat ≤ y.toNat := by out_vc
example : (x &&& ~~~(x.sshiftRight 31)).toNat < 2147483648 ∧ (x &&& ~~~(x.sshiftRight 31)).toNat ≤ x.toNat := by out_vc
example (h : x.toNat < 12 ∨ 2147483648 ≤ x.toNat) : (x &&& ~~~(x.sshiftRight 31)).toNat < 12 := by out_vc
example (h : 2147483648 < x.toNat) : ((x ^^^ x.sshiftRight 31) - x.sshiftRight 31).toNat < 2147483648 := by out_vc
example : ((x.sshiftRight 31) >>> 30).toNat ≤ 3 := by out_vc
example (h : x.toNat < 8) (g : y.toNat < 8) : (x &&& y).toNat < 8 ∧ (x ||| y).toNat < 16 ∧ (x ^^^ y).toNat < 16 := by out_vc
example (h : x.toNat < 2147483648) : (x.signExtend 64).toNat = x.toNat := by out_vc
example : (x.signExtend 64 + 2147483648#64).toNat < 4294967296 := by out_vc
example (h : 0 < y.toNat) (g : y.toNat ≤ 16) : (x - x / y * y).toNat < 16 := by out_vc
example (h : a.toNat < 100) : (a >>> (b.toNat % 64)).toNat < 100 := by out_vc
example (h : a.getLsbD 0 = false) (g : a.toNat < 8) : a.toNat ≤ 6 := by out_vc
example (h : 0 < x.toNat) : (evBit .clz .w x : BitVec 32).toNat < 32 := by out_vc
example (h : ¬ x = 0#32) : ((evBit .clz .w (evBit .rbit .w x : BitVec 32) : BitVec 32).setWidth 64).toNat < 32 := by out_vc
example (h : x.toNat < 65536) (g : y.toNat < 65536) : (x ^^^ y).toNat < 65536 ∧ (x ||| y).toNat < 65536 := by out_vc
example (h : x.toNat < 256) : (x.sshiftRight 4).toNat < 16 := by out_vc
example (h : x.toNat ≤ 6) : (x &&& 4#32).toNat ≤ 4 ∧ ((x &&& 4#32) >>> 2).toNat ≤ 1 := by out_vc
example : (umulh a 0xcccccccccccccccd#64 >>> 3).toNat ≤ a.toNat / 10 := by out_vc

example : True := by
  fail_if_success have : (y.setWidth 64 &&& 0xfffffffa#64).toNat % 4 = 0 := by out_vc
  fail_if_success have : (y.setWidth 64 &&& 0xfffffffc#64).toNat % 8 = 0 := by out_vc
  fail_if_success have : 4 ≤ (y.setWidth 64 &&& 0xfffffffc#64).toNat := by out_vc
  fail_if_success have : (x &&& ~~~(x.sshiftRight 30)).toNat < 1073741824 := by out_vc
  fail_if_success have : (x &&& ~~~(y.sshiftRight 31)).toNat < 2147483648 := by out_vc
  fail_if_success have : (x &&& x.sshiftRight 31).toNat < 2147483648 := by out_vc
  trivial

example : True := by
  fail_if_success have (_ : x.toNat < 13 ∨ 2147483648 ≤ x.toNat) : (x &&& ~~~(x.sshiftRight 31)).toNat < 12 := by out_vc
  fail_if_success have : ((x ^^^ x.sshiftRight 31) - x.sshiftRight 31).toNat < 2147483648 := by out_vc
  fail_if_success have (_ : x.toNat < 8) (_ : y.toNat < 8) : (x ||| y).toNat < 8 ∧ (x ^^^ y).toNat < 7 := by out_vc
  fail_if_success have : (x.signExtend 64).toNat = x.toNat := by out_vc
  fail_if_success have (_ : y.toNat ≤ 16) : (x - x / y * y).toNat < 16 := by out_vc
  fail_if_success have : (evBit .clz .w x : BitVec 32).toNat < 32 := by out_vc
  fail_if_success have : (evBit .clz .w (evBit .rbit .w x : BitVec 32) : BitVec 32).toNat < 32 := by out_vc
  fail_if_success have (_ : 0 < x.toNat) : (evBit .clz .w (evBit .rev32 .w x : BitVec 32) : BitVec 32).toNat < 32 := by out_vc
  fail_if_success have (_ : x.toNat < 65536) (_ : y.toNat < 65537) : (x ^^^ y).toNat < 65536 := by out_vc
  fail_if_success have (_ : x.toNat < 257) : (x.sshiftRight 4).toNat < 16 := by out_vc
  fail_if_success have (_ : x.toNat ≤ 6) : (x &&& 4#32).toNat ≤ 3 := by out_vc
  fail_if_success have (_ : 0 < y.toNat) (_ : y.toNat ≤ 17) : (x - x / y * y).toNat < 16 := by out_vc
  trivial

end

section

variable (x y p q r t : BitVec 32) (a b c : BitVec 64)

example (hb : b = x.setWidth 64 * 3435973837#64) (hq : q = (b >>> 34).setWidth 32) (ht : t = x - q * 5#32) : t.toNat < 5 := by out_vc
example (hb : b = x.setWidth 64 * 3435973837#64) (hq : q = (b >>> 35).setWidth 32) (h : x.toNat < 200) : q.toNat < 20 := by out_vc
example (hb : b = x.setWidth 64 * 613566757#64) (hq : q = (b >>> 32).setWidth 32) (ht : t = ((x - q) >>> 1) + q) (hr : r = x - ((t >>> 2) <<< 3 - t >>> 2)) :
    r.toNat < 7 := by out_vc
example (hb : b = x.setWidth 64 * 613566757#64) (hq : q = (b >>> 32).setWidth 32) (ht : t = ((x - q) >>> 1) + q) (hr : r = x + ((t >>> 2) - (t >>> 2) <<< 3)) :
    r.toNat < 7 := by out_vc
example (hb : b = umulh a 14757395258967641293#64) (hc : c = a - ((b >>> 3) * 10#64)) : c.toNat < 10 := by out_vc
example (hy : y = 7#32) (hq : q = x / y) (hr : r = x - q * y) : r.toNat < 7 := by out_vc
example (hb : b = x.signExtend 64 * 1717986919#64) (hq : q = (b.sshiftRight 34).setWidth 32) (hr : r = q - x.sshiftRight 31) (h : x.toNat < 100) : r.toNat < 10 := by out_vc
example (hb : b = x.signExtend 64 * 1717986919#64) (hq : q = (b.sshiftRight 34).setWidth 32) (hp : p = (b >>> 63).setWidth 32) (hr : r = q + p) (h : x.toNat < 100) :
    r.toNat < 10 := by out_vc
example (h : x.toNat < 100) : (sdiv x 10#32).toNat < 10 := by out_vc
example (h : x.toNat < 1024) : 22 ≤ (evBit .clz .w x : BitVec 32).toNat := by out_vc
example : 24 ≤ (evBit .clz .w (y >>> 24) : BitVec 32).toNat := by out_vc
example : 32 ≤ (evBit .clz .x (y.setWidth 64) : BitVec 64).toNat := by out_vc
example (h : x.saddOverflow 1#32 = false) (g : x.toNat < 2147483648) : (x + 1#32).toNat < 2147483648 := by out_vc
example (h : ¬ (0#32).ssubOverflow x = true) : x.toNat ≠ 2147483648 := by out_vc
example (h : a.saddOverflow b = false) (g : a.toNat < 9223372036854775808) (g' : b.toNat < 9223372036854775808) : a.toNat + b.toNat < 9223372036854775808 := by out_vc

example : True := by
  fail_if_success have (_ : b = x.setWidth 64 * 3435973837#64) (_ : q = (b >>> 34).setWidth 32) (_ : t = x - q * 5#32) : t.toNat < 4 := by out_vc
  fail_if_success have (_ : b = x.setWidth 64 * 3435973837#64) (_ : q = (b >>> 34).setWidth 32) (_ : t = x - q * 6#32) : t.toNat < 6 := by out_vc
  fail_if_success have (_ : b = x.setWidth 64 * 3435973829#64) (_ : q = (b >>> 34).setWidth 32) (_ : t = x - q * 5#32) : t.toNat < 5 := by out_vc
  fail_if_success have (_ : b = x.setWidth 64 * 613566757#64) (_ : q = (b >>> 32).setWidth 32) (_ : t = ((x - q) >>> 1) + q) (_ : r = x - ((t >>> 2) <<< 3 - t >>> 2)) :
    r.toNat < 6 := by out_vc
  fail_if_success have (_ : b = x.setWidth 64 * 613566757#64) (_ : q = (b >>> 32).setWidth 32) (_ : t = ((x - q) >>> 1) + q) (_ : r = x - ((t >>> 2) <<< 3 + t >>> 2)) :
    r.toNat < 8 := by out_vc
  fail_if_success have (_ : b = x.signExtend 64 * 1717986919#64) (_ : q = (b.sshiftRight 34).setWidth 32) (_ : r = q - x.sshiftRight 31) (_ : x.toNat < 101) :
    r.toNat < 10 := by out_vc
  fail_if_success have (_ : b = x.signExtend 64 * 1717986919#64) (_ : q = (b.sshiftRight 34).setWidth 32) (_ : r = q - x.sshiftRight 31) : r.toNat < 214748365 := by out_vc
  fail_if_success have (_ : b = x.signExtend 64 * 1717986919#64) (_ : q = (b >>> 34).setWidth 32) (_ : r = q - x.sshiftRight 31) : r.toNat ≠ 1073741823 := by out_vc
  fail_if_success have (_ : b = x.signExtend 64 * 1717986919#64) (_ : q = (b.sshiftRight 34).setWidth 32) (_ : r = q - y.sshiftRight 31) (_ : x.toNat < 100) :
    r.toNat < 10 := by out_vc
  fail_if_success have (_ : x.toNat < 110) : (sdiv x 10#32).toNat < 10 := by out_vc
  fail_if_success have (_ : x.toNat < 1025) : 22 ≤ (evBit .clz .w x : BitVec 32).toNat := by out_vc
  fail_if_success have : 25 ≤ (evBit .clz .w (y >>> 24) : BitVec 32).toNat := by out_vc
  fail_if_success have (_ : (0#32).ssubOverflow x = true) : x.toNat ≠ 2147483648 := by out_vc
  fail_if_success have (_ : x.saddOverflow 1#32 = false) : (x + 1#32).toNat < 2147483648 := by out_vc
  trivial

end

example : isBand 0xfffffffc = true ∧ lowOf 0xfffffffc = 2 ∧ runOf 0xfffffffc = 30 := by decide
example : isBand 0xfffffffa = false ∧ isBand 0 = false ∧ isBand 0x101 = false := by decide

def unset (words : String) : Option Bool := (OutRow.reqOf s!"fn f w 1 w 0 {words}").map fun r => OutRow.unsetRow r != ""

#guard unset "0b080000 d65f03c0" == some true
#guard unset "0b000000 d65f03c0" == some false
#guard unset "34000040 52800028 2a0803e0 d65f03c0" == some true
#guard unset "2a0003e8 34000040 52800028 2a0803e0 d65f03c0" == some false

open A64Safe.RangeTest in
theorem parts : Lent.ok (plan 4 0) (sum .ult 0) (care [] loopFacts) room = true :=
  Lent.ok_of (n := 2) rfl (by kernel_rfl) (Lent.upto (by kernel_rfl) (Lent.upto (by kernel_rfl) Lent.upto_none))

open A64Safe.RangeTest in
example : (List.range 2).map (Lent.okAt (plan 4 0) (sum .ule 0) (care [] loopFacts)) = [true, false] := by kernel_rfl
open A64Safe.RangeTest in
example : (List.range 2).map (Lent.okAt (plan 4 0) (sum .ult 0) (care [] (loopFacts.take 2))) = [true, false] := by kernel_rfl
open A64Safe.RangeTest in
example : Lent.okBase (plan 4 0) (care [] loopFacts) (room.take 1) = false := by kernel_rfl

def down (mask step low : Nat) : List SBlk :=
  [⟨[], .ite (.cmp .ult .w (.var .w 0) (.lit low)) (.ret (.lit 0)) <|
      .bind .x (.val (.bin .and (.low (.var .w 0)) (.lit mask))) (.jump 1 [(.x, .var .x 1)])⟩,
   ⟨[], .bind .x (.val (.bin .sub (.var .x 0) (.lit step))) <|
      .ite (.cmp .ne .x (.var .x 1) (.lit 0)) (.jump 1 [(.x, .var .x 1)]) (.ret (.lit 1))⟩]

def descent (term : Bool) (low top : Nat) : Cfg :=
  ⟨[4611686018427387904, 18446744073709551615, 4294967295], [], term, [[.w], [.x]],
    [⟨[(0, 4294967295)], [], 0, [(.x, ⟨1, []⟩), (.x, ⟨0, []⟩), (.x, ⟨0, []⟩)], []⟩,
     ⟨[(low, top)], [⟨.x, ⟨18446744073709551612, [(0, 1)]⟩, 0, 4294967291⟩, ⟨.x, ⟨0, [(0, 4611686018427387904)]⟩, 0, 0⟩], 0, [(.x, ⟨0, []⟩), (.w, ⟨0, [(0, 1)]⟩), (.x, ⟨0, []⟩)], []⟩],
    [], 0, [], []⟩

example : All.certAll (down 0xfffffffc 4 4) (descent true 1 4294967292) {} = true := by kernel_rfl
example : All.certAll (down 0xfffffffe 4 4) (descent true 1 4294967294) {} = false := by kernel_rfl
example : All.certAll (down 0xfffffffa 4 4) (descent true 1 4294967292) {} = false := by kernel_rfl
example : All.certAll (down 0xfffffffc 8 4) (descent true 1 4294967292) {} = false := by kernel_rfl
example : All.certAll (down 0xfffffffc 4 3) (descent true 1 4294967292) {} = false := by kernel_rfl
example : All.certAll (down 0xfffffffc 4 4) (descent true 5 4294967292) {} = false := by kernel_rfl

def clip (by_ : Nat) (y : E) (size : Nat) : List SBlk :=
  [⟨[], .bind .w (.val (.bin .and (.var .w 0) (.not (.shi .asr y by_)))) <| .ite (.cmp .slt .w (.var .w 1) (.lit 12)) (.store 3 .w size (.shi .lsl (.low (.var .w 1)) 2) (.lit 1) <| .ret (.lit 0)) (.ret (.lit 1))⟩]

def single : Cfg := ⟨[18446744073709551615, 4294967295], [], true, [[.w]], [⟨[(0, 4294967295)], [], 0, [], []⟩], [], 0, [], []⟩

example : All.certAll (clip 31 (.var .w 0) 48) single {} = true := by kernel_rfl
example : All.certAll (clip 31 (.var .w 0) 47) single {} = false := by kernel_rfl
example : All.certAll (clip 30 (.var .w 0) 48) single {} = false := by kernel_rfl
example : All.certAll (clip 31 (.lit 5) 48) single {} = false := by kernel_rfl

#guard OutRow.countText [{ wd := .x }, { wd := .x, ghost := true }, { wd := .x, ghost := true, held := true }, { wd := .x, size := 1, cnt := .lit 8 }] 1
  { as := [.x 7#64, .x 99#64, .x 123#64, .x 4096#64], bufs := #[(3, 4096#64, 8)] } == "a0 = 7, g2 -> 8 bytes"

#print axioms nat_band
#print axioms maskR_on
#print axioms parts
#print axioms Recip.rest
#print axioms Recip.signed
#print axioms Arith.lead_low_w
#print axioms Arith.over_sub_w

end A64Safe.ArithTest
