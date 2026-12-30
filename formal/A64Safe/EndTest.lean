import A64Safe.LiveVc
import A64Run.KnowTable
import A64Safe.OutHit
import A64Safe.EndText

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace EndTest

open A64 A64Run

def len.fn : OFn where
  js := [0, 0]
  room := 0
  globs := [0]
  gmap := []
  u := {
    code := [.word 0x39400001#32, .word 0x340000c1#32, .word 0xaa0003e1#32, .word 0x38401c22#32, .word 0x35ffffe2#32,
    .word 0xcb000020#32, .word 0xd65f03c0#32, .word 0xd2800000#32, .word 0xd65f03c0#32]
    sig := ⟨[.x], .x, 0, [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], false, [], false⟩
    lo := 0
    size := 0
    heads := [
      ⟨0, [.x], ⟨1, [(0, .full (.var .x 0))], .junk, 0, []⟩⟩,
      ⟨3, [.x, .x, .x], ⟨3, [(0, .full (.var .x 1)), (1, .full (.var .x 2)), (2, .junk)], .junk, 0, []⟩⟩]
    callees := []
    data := [] }

def len.blocks : List Blk :=
  [⟨[],
    .callP .w (outBase + 0) [(.x, (.var .x 0)), (.x, (.lit 0))] <|
    .ite (.cmp .eq .w (.var .w 2) (.lit 0))
      (.ret (.lit 0))
      (.jump 1 [(.x, (.var .x 1)), (.x, (.var .x 0)), (.x, (.var .x 0))])⟩,
   ⟨[],
    .bind .x (.val (.bin .add (.var .x 2) (.lit 1))) <|
    .callP .w (outBase + 0) [(.x, (.bin .add (.var .x 2) (.lit 1))), (.x, (.lit 3))] <|
    .ite (.cmp .ne .w (.var .w 4) (.lit 0))
      (.jump 1 [(.x, (.var .x 0)), (.x, (.var .x 1)), (.x, (.var .x 3))])
      (.bind .x (.val (.bin .sub (.var .x 3) (.var .x 1))) <|
       .ret (.var .x 5))⟩]

theorem len.checked : len.fn.checkG len.blocks = true := by kernel_rfl

theorem len.whole : len.blocks.all A64Safe.plainB = true := by kernel_rfl

def len.bufs (a0 : BitVec 64) (g0 : BitVec 64) : A64Safe.Bufs := [(a0, g0.toNat)]

def len.zeros (a0 : BitVec 64) (g0 : BitVec 64) : A64Safe.Zeros := [(a0, g0.toNat)]

def len.lent : A64Safe.Ends.Plan := ⟨⟨[.x, .x], [((.var .x 0), (.var .x 1))], [(0, 0), (3, 0)], 0⟩, [0], false,
  [(1, 1099511627776, (.bin .sub (.bin .add (.var .x 4) (.lit 1)) (.var .x 0)), (.var .x 1))], []⟩

def len.keeps : A64Safe.Cfg :=
  ⟨[], [], true, [[.x, .x, .x, .x], [.x, .x, .x, .x, .x]],
  [⟨[(0, 18446744073709551615), (1, 18446744073709551615), (0, 18446744073709551615), (1, 18446744073709551615)], [⟨.x, ⟨0, [(0, 1), (2, 18446744073709551615)]⟩, 0, 0⟩, ⟨.x, ⟨0, [(1, 1), (3, 18446744073709551615)]⟩, 0, 0⟩], 0, [(.x, ⟨1, []⟩), (.x, ⟨0, []⟩), (.x, ⟨0, []⟩)], []⟩,
   ⟨[(0, 18446744073709551615), (2, 18446744073709551615), (2, 18446744073709551615), (0, 18446744073709551615), (0, 18446744073709551615)], [⟨.x, ⟨0, [(0, 1), (3, 18446744073709551615)]⟩, 0, 0⟩, ⟨.x, ⟨0, [(3, 18446744073709551615), (4, 1)]⟩, 0, 18446744073709551613⟩], 0, [(.x, ⟨0, []⟩), (.x, ⟨18446744073709551615, [(0, 1), (4, 18446744073709551615)]⟩), (.x, ⟨0, []⟩)], []⟩],
  [], 0, [], []⟩

theorem len.lends : A64Safe.Ends.ok len.lent len.blocks len.keeps [(0, 18446744073709551615), (1, 18446744073709551615)] = true := by kernel_rfl

def len.inv (a0 : BitVec 64) (g0 : BitVec 64) : Nat → List Val → Prop := A64Safe.Ends.Keeps len.lent len.keeps ([.x a0] ++ [g0].map Val.x)

theorem len.lengths (a0 : BitVec 64) (g0 : BitVec 64) (hb0 : a0.toNat + g0.toNat < 2 ^ 64) (hzp0 : 0 < g0.toNat) : A64Safe.Lent.bufs len.lent.p.B ([.x a0] ++ [g0].map Val.x) = len.bufs a0 g0 := (A64Safe.Lent.bufs_cons rfl rfl rfl)

theorem len.stays (a0 : BitVec 64) (g0 : BitVec 64) (hb0 : a0.toNat + g0.toNat < 2 ^ 64) (hzp0 : 0 < g0.toNat) : ∀ h as, len.inv a0 g0 h as → A64Safe.BlkP (len.bufs a0 g0) (len.inv a0 g0) (blockAt len.blocks h) as [] (len.zeros a0 g0) :=
  A64Safe.Ends.stays_of len.lends rfl (len.lengths a0 g0 hb0 hzp0) rfl (A64Safe.Ends.far_no rfl)

theorem len.starts (a0 : BitVec 64) (g0 : BitVec 64) (hb0 : a0.toNat + g0.toNat < 2 ^ 64) (hzp0 : 0 < g0.toNat) : len.inv a0 g0 0 ([.x a0] ++ [g0].map Val.x) :=
  A64Safe.Ends.starts len.lends rfl (A64Safe.All.in_x (by have := a0.isLt; omega) (A64Safe.All.in_x (by have := g0.isLt; omega) rfl))

theorem len.ended (img : Mem) (base : BitVec 64) (callee : Nat → BitVec 64) (data : Nat → BitVec 64)
    (hl : Placed img base len.fn.u.code callee data) (hd : Holds img len.fn.u.data data) (s : State) (hp : Pre img base 0 s) (a0 : BitVec 64) (g0 : BitVec 64)
    (ha : ArgsAt s [.x a0] []) (hb0 : a0.toNat + g0.toNat < 2 ^ 64) (hzp0 : 0 < g0.toNat) (hgmap : GMapOk len.fn [g0] data) (M : Mem) (hM : Lends img 0 s M)
    (hB : A64Safe.Covers ([(a0, g0.toNat)] : A64Safe.Bufs) M) (hz : A64Safe.ZerosHold (len.zeros a0 g0) M) : A64Safe.Ends.Ended len.fn len.blocks ([.x a0] ++ [g0].map Val.x) M :=
  A64Safe.Ends.ended_of len.lends rfl rfl (len.lengths a0 g0 hb0 hzp0) rfl (A64Safe.Ends.far_no rfl) (A64Safe.All.in_x (by have := a0.isLt; omega) (A64Safe.All.in_x (by have := g0.isLt; omega) rfl)) hB hz

theorem len.outside (img : Mem) (base : BitVec 64) (callee : Nat → BitVec 64) (data : Nat → BitVec 64)
    (hl : Placed img base len.fn.u.code callee data) (hd : Holds img len.fn.u.data data) (s : State) (hp : Pre img base 0 s) (a0 : BitVec 64) (g0 : BitVec 64)
    (ha : ArgsAt s [.x a0] []) (hb0 : a0.toNat + g0.toNat < 2 ^ 64) (hzp0 : 0 < g0.toNat) (hgmap : GMapOk len.fn [g0] data) (M : Mem) (hM : Lends img 0 s M)
    (hB : A64Safe.Covers ([(a0, g0.toNat)] : A64Safe.Bufs) M) (hz : A64Safe.ZerosHold (len.zeros a0 g0) M) (k : Nat) :
    A64Safe.FineG len.fn len.blocks s [.x a0] [g0] M k [] := by
  kernel_exact A64Safe.fine_zeros_g len.checked (by kernel_rfl) (by kernel_rfl) ⟨data, hl, hd, hgmap⟩ hp rfl ha hM (len.stays a0 g0 hb0 hzp0) (len.starts a0 g0 hb0 hzp0) hB A64Safe.no_fields hz k

def len.marked : List A64Safe.SBlk :=
  [⟨[],
    .callP 0 .w (outBase + 0) [(.x, (.var .x 0)), (.x, (.lit 0))] <|
    .ite (.cmp .eq .w (.var .w 2) (.lit 0))
      (.ret (.lit 0))
      (.jump 1 [(.x, (.var .x 1)), (.x, (.var .x 0)), (.x, (.var .x 0))])⟩,
   ⟨[],
    .bind .x (.val (.bin .add (.var .x 2) (.lit 1))) <|
    .callP 3 .w (outBase + 0) [(.x, (.bin .add (.var .x 2) (.lit 1))), (.x, (.lit 3))] <|
    .ite (.cmp .ne .w (.var .w 4) (.lit 0))
      (.jump 1 [(.x, (.var .x 0)), (.x, (.var .x 1)), (.x, (.var .x 3))])
      (.bind .x (.val (.bin .sub (.var .x 3) (.var .x 1))) <|
       .ret (.var .x 5))⟩]

def len.areas : A64Safe.Asm := ⟨[], [], []⟩

def len.care : A64Safe.Cfg :=
  ⟨[18446744073709551615, 4294967295], [], false, [[.x, .x], [.x, .x, .x]],
  [⟨[(0, 18446744073709551615), (0, 18446744073709551615)], [], 0, [], []⟩,
   ⟨[(0, 18446744073709551615), (0, 18446744073709551615), (0, 18446744073709551615)], [], 0, [], []⟩],
  [], 0, [], []⟩

theorem len.certified : A64Safe.Ends.certOf len.fn len.marked len.areas len.care ⟨[(0, 18446744073709551615), (0, 18446744073709551615)], []⟩ = true := by kernel_rfl

theorem len.settled (img : Mem) (base : BitVec 64) (callee : Nat → BitVec 64) (data : Nat → BitVec 64)
    (hl : Placed img base len.fn.u.code callee data) (hd : Holds img len.fn.u.data data) (s : State) (hp : Pre img base 0 s) (a0 : BitVec 64) (g0 : BitVec 64)
    (ha : ArgsAt s [.x a0] []) (hb0 : a0.toNat + g0.toNat < 2 ^ 64) (hzp0 : 0 < g0.toNat) (hgmap : GMapOk len.fn [g0] data) (M : Mem) (hM : Lends img 0 s M)
    (hB : A64Safe.Covers ([(a0, g0.toNat)] : A64Safe.Bufs) M) (hz : A64Safe.ZerosHold (len.zeros a0 g0) M) :
    A64Safe.Safe len.fn len.marked s ([.x a0] ++ [g0].map Val.x) M [] ∧ A64Safe.All.Kept len.fn len.marked len.areas ([.x a0] ++ [g0].map Val.x) M [] := by
  have hi : A64Safe.meets ([.x a0] ++ [g0].map Val.x) ⟨[(0, 18446744073709551615), (0, 18446744073709551615)], []⟩ = true := A64Safe.All.meets_of (A64Safe.All.in_x (by have := a0.isLt; omega) (A64Safe.All.in_x (by have := g0.isLt; omega) rfl))
  exact A64Safe.Ends.whole_plain_g len.certified (by kernel_rfl) rfl hi (fun k => len.outside img base callee data hl hd s hp a0 g0 ha hb0 hzp0 hgmap M hM hB hz k) (len.ended img base callee data hl hd s hp a0 g0 ha hb0 hzp0 hgmap M hM hB hz)

#print axioms len.settled

def two.blocks : List Blk :=
  [⟨[],
    .callP .w (outBase + 0) [(.x, (.var .x 0)), (.x, (.lit 0))] <|
    .ite (.cmp .eq .w (.var .w 2) (.lit 0))
      (.ret (.lit 0))
      (.jump 1 [(.x, (.var .x 1)), (.x, (.var .x 0)), (.x, (.var .x 0))])⟩,
   ⟨[],
    .bind .x (.val (.bin .add (.var .x 2) (.lit 2))) <|
    .callP .w (outBase + 0) [(.x, (.bin .add (.var .x 2) (.lit 2))), (.x, (.lit 3))] <|
    .ite (.cmp .ne .w (.var .w 4) (.lit 0))
      (.jump 1 [(.x, (.var .x 0)), (.x, (.var .x 1)), (.x, (.var .x 3))])
      (.bind .x (.val (.bin .sub (.var .x 3) (.var .x 1))) <|
       .ret (.var .x 5))⟩]

#guard !A64Safe.Ends.ok len.lent two.blocks len.keeps [(0, 18446744073709551615), (1, 18446744073709551615)]

def other.blocks : List Blk :=
  [⟨[],
    .callP .w (outBase + 0) [(.x, (.var .x 0)), (.x, (.lit 0))] <|
    .ite (.cmp .eq .w (.var .w 2) (.lit 0))
      (.ret (.lit 0))
      (.jump 1 [(.x, (.var .x 1)), (.x, (.var .x 0)), (.x, (.var .x 0))])⟩,
   ⟨[],
    .bind .x (.val (.bin .add (.var .x 2) (.lit 1))) <|
    .callP .w (outBase + 0) [(.x, (.bin .add (.var .x 2) (.lit 1))), (.x, (.lit 3))] <|
    .ite (.cmp .ne .w (.var .w 4) (.lit 1))
      (.jump 1 [(.x, (.var .x 0)), (.x, (.var .x 1)), (.x, (.var .x 3))])
      (.bind .x (.val (.bin .sub (.var .x 3) (.var .x 1))) <|
       .ret (.var .x 5))⟩]

#guard !A64Safe.Ends.ok len.lent other.blocks len.keeps [(0, 18446744073709551615), (1, 18446744073709551615)]

def blind.blocks : List Blk :=
  [⟨[],
    .callP .w (outBase + 0) [(.x, (.var .x 0)), (.x, (.lit 0))] <|
    .ite (.cmp .eq .w (.var .w 2) (.lit 0))
      (.ret (.lit 0))
      (.jump 1 [(.x, (.var .x 1)), (.x, (.var .x 0)), (.x, (.var .x 0))])⟩,
   ⟨[],
    .bind .x (.val (.bin .add (.var .x 2) (.lit 1))) <|
    .callP .w (outBase + 0) [(.x, (.bin .add (.var .x 2) (.lit 1))), (.x, (.lit 3))] <|
    .ite (.cmp .ne .x (.var .x 3) (.lit 0))
      (.jump 1 [(.x, (.var .x 0)), (.x, (.var .x 1)), (.x, (.var .x 3))])
      (.bind .x (.val (.bin .sub (.var .x 3) (.var .x 1))) <|
       .ret (.var .x 5))⟩]

#guard !A64Safe.Ends.ok len.lent blind.blocks len.keeps [(0, 18446744073709551615), (1, 18446744073709551615)]

def still.blocks : List Blk :=
  [⟨[],
    .callP .w (outBase + 0) [(.x, (.var .x 0)), (.x, (.lit 0))] <|
    .ite (.cmp .eq .w (.var .w 2) (.lit 0))
      (.ret (.lit 0))
      (.jump 1 [(.x, (.var .x 1)), (.x, (.var .x 0)), (.x, (.var .x 0))])⟩,
   ⟨[],
    .bind .x (.val (.bin .add (.var .x 2) (.lit 1))) <|
    .callP .w (outBase + 0) [(.x, (.bin .add (.var .x 2) (.lit 1))), (.x, (.lit 3))] <|
    .ite (.cmp .ne .w (.var .w 4) (.lit 0))
      (.jump 1 [(.x, (.var .x 0)), (.x, (.var .x 1)), (.x, (.var .x 2))])
      (.bind .x (.val (.bin .sub (.var .x 3) (.var .x 1))) <|
       .ret (.var .x 5))⟩]

#guard !A64Safe.Ends.ok len.lent still.blocks len.keeps [(0, 18446744073709551615), (1, 18446744073709551615)]

#guard A64Safe.Ends.ok len.lent still.blocks { len.keeps with term := false } [(0, 18446744073709551615), (1, 18446744073709551615)]

#guard !A64Safe.Ends.ok { len.lent with txt := [] } len.blocks len.keeps [(0, 18446744073709551615), (1, 18446744073709551615)]

#guard !A64Safe.Ends.ok { len.lent with rel := [] } len.blocks len.keeps [(0, 18446744073709551615), (1, 18446744073709551615)]

#guard !A64Safe.Ends.ok { len.lent with rel := [(1, 1099511627776, (.bin .sub (.bin .add (.var .x 4) (.lit 1)) (.var .x 0)), (.bin .sub (.var .x 1) (.lit 1)))] } len.blocks len.keeps [(0, 18446744073709551615), (1, 18446744073709551615)]

#guard !A64Safe.Ends.ok { len.lent with rel := (0, 1099511627777, (.lit 0), (.var .x 1)) :: len.lent.rel } len.blocks len.keeps [(0, 18446744073709551615), (1, 18446744073709551615)]

#guard !A64Safe.Ends.ok { len.lent with same := [(3, (.bin .sub (.var .x 4) (.var .x 0)))] } len.blocks len.keeps [(0, 18446744073709551615), (1, 18446744073709551615)]

#guard A64Safe.Ends.ok { len.lent with same := [(3, (.bin .sub (.bin .add (.var .x 4) (.lit 1)) (.var .x 0)))] } len.blocks len.keeps [(0, 18446744073709551615), (1, 18446744073709551615)]

def last.blocks : List Blk :=
  [⟨[
      .store 0 .b (.var .x 0) .w (.lit 1)],
    .ret (.lit 0)⟩]

def last.keeps : A64Safe.Cfg := { len.keeps with ps := len.keeps.ps.take 1, invs := len.keeps.invs.take 1 }

def last.lent : A64Safe.Ends.Plan := ⟨⟨[.x, .x], [((.var .x 0), (.var .x 1))], [(0, 0)], 0⟩, [0], false, [], []⟩

#guard !A64Safe.Ends.ok last.lent last.blocks last.keeps [(0, 18446744073709551615), (1, 18446744073709551615)]

#guard A64Safe.Ends.ok { last.lent with txt := [] } last.blocks last.keeps [(0, 18446744073709551615), (1, 18446744073709551615)]

end EndTest
