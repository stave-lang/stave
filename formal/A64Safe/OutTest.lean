import A64Safe.OutEnd
import A64Safe.OutHit
import A64Safe.SignTest

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace A64Safe.OutTest

open A64 A64Run A64Safe

def sum.fn : OFn where
  js := [0, 0]
  room := 0
  u := {
    code := [.word 0x34000121#32, .word 0xaa0003e8#32, .word 0x2a1f03e0#32, .word 0x2a0103e9#32, .word 0xb840450a#32,
    .word 0xf1000529#32, .word 0xb000140#32, .word 0x54ffffa1#32, .word 0xd65f03c0#32, .word 0x2a1f03e0#32,
    .word 0xd65f03c0#32]
    sig := ⟨[.x, .w], .w, 0, [2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], false, [], false⟩
    lo := 0
    size := 0
    heads := [
      ⟨0, [.x, .w], ⟨2, [(0, .full (.var .x 0)), (1, .low (.var .w 1))], .junk, 0, []⟩⟩,
      ⟨4, [.w, .x, .x], ⟨3, [(0, .full (.var .w 0)), (1, .junk), (8, .full (.var .x 1)), (9, .full (.var .x 2)), (10, .junk)], .junk, 0, []⟩⟩]
    callees := []
    data := [] }

def sum.blocks : List Blk :=
  [⟨[],
    .ite (.cmp .eq .w (.var .w 1) (.lit 0))
      (.ret (.lit 0))
      (.jump 1 [(.w, (.lit 0)), (.x, (.var .x 0)), (.x, (.var .w 1))])⟩,
   ⟨[],
    .bind .x (.val (.bin .add (.var .x 1) (.lit 4))) <|
    .callP .w (outBase + 4) [(.x, (.var .x 1)), (.x, (.lit 4))] <|
    .bind .x (.val (.bin .sub (.var .x 2) (.lit 1))) <|
    .bind .w (.val (.bin .add (.var .w 4) (.var .w 0))) <|
    .ite (.cmp .ne .x (.var .x 2) (.lit 1))
      (.jump 1 [(.w, (.var .w 6)), (.x, (.var .x 3)), (.x, (.var .x 5))])
      (.ret (.var .w 6))⟩]

theorem sum.checked : sum.fn.check sum.blocks = true := by kernel_rfl

theorem sum.whole : sum.blocks.all A64Safe.plainB = true := by kernel_rfl

def sum.bufs (a0 : BitVec 64) (a1 : BitVec 32) : A64Safe.Bufs := [(a0, 4 * a1.toNat)]

def sum.inv (a0 : BitVec 64) (a1 : BitVec 32) : Nat → List Val → Prop
  | 0, [.x y0, .w y1] => y0 = a0 ∧ y1 = a1 ∧ True
  | 1, [.w x0, .x x8, .x x9] => 4 * a1.toNat = (x8 - a0).toNat + 4 * x9.toNat ∧ (x8 - a0).toNat + 4 ≤ 4 * a1.toNat ∧ True
  | _, _ => False

theorem sum.vc0 {a0 : BitVec 64} {a1 : BitVec 32} (hb0 : a0.toNat + 4 * a1.toNat < 2 ^ 64) {y0 : BitVec 64} {y1 : BitVec 32} (h : y0 = a0 ∧ y1 = a1 ∧ True) :
  (((y1) = (0#32) → True) ∧
  (¬ ((y1) = (0#32)) → 4 * a1.toNat = ((y0) - a0).toNat + 4 * (y1.setWidth 64).toNat ∧ ((y0) - a0).toNat + 4 ≤ 4 * a1.toNat ∧ True)) := by
  obtain ⟨h0, h1, _⟩ := h
  out_vc

theorem sum.vc1 {a0 : BitVec 64} {a1 : BitVec 32} (hb0 : a0.toNat + 4 * a1.toNat < 2 ^ 64) {x0 : BitVec 32} {x8 : BitVec 64} {x9 : BitVec 64} (h : 4 * a1.toNat = (x8 - a0).toNat + 4 * x9.toNat ∧ (x8 - a0).toNat + 4 ≤ 4 * a1.toNat ∧ True) :
  ∀ v3 : BitVec 64, v3 = (x8 + 4#64) →
  (((x8) - a0).toNat + 4 ≤ 4 * a1.toNat ∨ False) ∧ (∀ v4 : BitVec 32, v4.toNat < 4294967296 →
  ∀ v5 : BitVec 64, v5 = (x9 - 1#64) →
  ∀ v6 : BitVec 32, v6 = (v4 + x0) →
  ((¬ (x9) = (1#64) → 4 * a1.toNat = ((v3) - a0).toNat + 4 * (v5).toNat ∧ ((v3) - a0).toNat + 4 ≤ 4 * a1.toNat ∧ True) ∧
  (¬ (¬ (x9) = (1#64)) → True))) := by
  obtain ⟨h0, h1, _⟩ := h
  first
  |
    out_ptr x8 a0
    out_vc
  |
    out_off x8 a0
    out_vo

theorem sum.stays (a0 : BitVec 64) (a1 : BitVec 32) (hb0 : a0.toNat + 4 * a1.toNat < 2 ^ 64) : ∀ h as, sum.inv a0 a1 h as → A64Safe.BlkP (sum.bufs a0 a1) (sum.inv a0 a1) (blockAt sum.blocks h) as := by
  intro h as hi
  unfold sum.inv at hi
  split at hi
  · rename_i y0 y1
    kernel_exact sum.vc0 (a0 := a0) (a1 := a1) (y0 := y0) (y1 := y1) hb0 hi
  · rename_i x0 x8 x9
    kernel_exact sum.vc1 (a0 := a0) (a1 := a1) (x0 := x0) (x8 := x8) (x9 := x9) hb0 hi
  · exact hi.elim

theorem sum.outside (img : Mem) (base : BitVec 64) (callee : Nat → BitVec 64) (data : Nat → BitVec 64)
    (hl : Placed img base sum.fn.u.code callee data) (hd : Holds img sum.fn.u.data data) (s : State) (hp : Pre img base 0 s) (a0 : BitVec 64) (a1 : BitVec 32)
    (ha : ArgsAt s [.x a0, .w a1] []) (hb0 : a0.toNat + 4 * a1.toNat < 2 ^ 64) (M : Mem) (hM : Lends img 0 s M)
    (hB : A64Safe.Covers ([(a0, 4 * a1.toNat)] : A64Safe.Bufs) M) (k : Nat) :
    A64Safe.Fine sum.fn sum.blocks s [.x a0, .w a1] M k [] := by
  kernel_exact A64Safe.fine_plain sum.checked (by kernel_rfl) (by kernel_rfl) ⟨data, hl, hd⟩ hp rfl ha hM (sum.stays a0 a1 hb0) (show a0 = a0 ∧ a1 = a1 ∧ True from ⟨rfl, ⟨rfl, True.intro⟩⟩) hB k

def fill.fn : OFn where
  js := [0, 2]
  room := 0
  u := {
    code := [.word 0x34000101#32, .word 0xaa1f03e8#32, .word 0x2a0103e9#32, .word 0x4a02010a#32, .word 0x3828680a#32,
    .word 0x91000508#32, .word 0xeb08013f#32, .word 0x54ffff81#32, .word 0xd65f03c0#32]
    sig := ⟨[.x, .w, .w], .x, 0, [3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], false, [], false⟩
    lo := 0
    size := 0
    heads := [
      ⟨0, [.x, .w, .w], ⟨3, [(0, .full (.var .x 0)), (1, .low (.var .w 1)), (2, .low (.var .w 2))], .junk, 0, []⟩⟩,
      ⟨3, [.x, .w, .x, .w], ⟨4, [(0, .full (.var .x 0)), (1, .junk), (2, .low (.var .w 1)), (8, .full (.var .x 2)), (9, .full (.var .w 3)), (10, .junk)], .junk, 0, []⟩⟩]
    callees := []
    data := [] }

def fill.blocks : List Blk :=
  [⟨[],
    .ite (.cmp .eq .w (.var .w 1) (.lit 0))
      (.ret (.var .x 0))
      (.jump 1 [(.x, (.var .x 0)), (.w, (.var .w 2)), (.x, (.lit 0)), (.w, (.var .w 1))])⟩,
   ⟨[
      .bind .w (.val (.bin .xor (.var .x 2) (.var .w 1))),
      .store 4 .b (.bin .add (.var .x 0) (.var .x 2)) .w (.var .w 4)],
    .bind .x (.val (.bin .add (.var .x 2) (.lit 1))) <|
    .ite (.cmp .ne .x (.var .w 3) (.var .x 5))
      (.jump 1 [(.x, (.var .x 0)), (.w, (.var .w 1)), (.x, (.var .x 5)), (.w, (.var .w 3))])
      (.ret (.var .x 0))⟩]

theorem fill.checked : fill.fn.check fill.blocks = true := by kernel_rfl

theorem fill.whole : fill.blocks.all A64Safe.plainB = true := by kernel_rfl

def fill.bufs (a0 : BitVec 64) (a1 : BitVec 32) (a2 : BitVec 32) : A64Safe.Bufs := [(a0, a1.toNat)]

def fill.inv (a0 : BitVec 64) (a1 : BitVec 32) (a2 : BitVec 32) : Nat → List Val → Prop
  | 0, [.x y0, .w y1, .w y2] => y0 = a0 ∧ y1 = a1 ∧ y2 = a2 ∧ True
  | 1, [.x x0, .w x2, .x x8, .w x9] => (x0 - a0).toNat = 0 ∧ x9.toNat = a1.toNat ∧ x8.toNat + 1 ≤ a1.toNat ∧ True
  | _, _ => False

theorem fill.vc0 {a0 : BitVec 64} {a1 : BitVec 32} {a2 : BitVec 32} (hb0 : a0.toNat + a1.toNat < 2 ^ 64) {y0 : BitVec 64} {y1 : BitVec 32} {y2 : BitVec 32} (h : y0 = a0 ∧ y1 = a1 ∧ y2 = a2 ∧ True) :
  (((y1) = (0#32) → True) ∧
  (¬ ((y1) = (0#32)) → ((y0) - a0).toNat = 0 ∧ (y1).toNat = a1.toNat ∧ (0#64).toNat + 1 ≤ a1.toNat ∧ True)) := by
  obtain ⟨h0, h1, h2, _⟩ := h
  out_vc

theorem fill.vc1 {a0 : BitVec 64} {a1 : BitVec 32} {a2 : BitVec 32} (hb0 : a0.toNat + a1.toNat < 2 ^ 64) {x0 : BitVec 64} {x2 : BitVec 32} {x8 : BitVec 64} {x9 : BitVec 32} (h : (x0 - a0).toNat = 0 ∧ x9.toNat = a1.toNat ∧ x8.toNat + 1 ≤ a1.toNat ∧ True) :
  ∀ v4 : BitVec 32, v4 = (x8.setWidth 32 ^^^ x2) →
  (((x0 + x8) - a0).toNat + 1 ≤ a1.toNat ∨ False) ∧ (∀ v5 : BitVec 64, v5 = (x8 + 1#64) →
  ((¬ (x9.setWidth 64) = (v5) → ((x0) - a0).toNat = 0 ∧ (x9).toNat = a1.toNat ∧ (v5).toNat + 1 ≤ a1.toNat ∧ True) ∧
  (¬ (¬ (x9.setWidth 64) = (v5)) → True))) := by
  obtain ⟨h0, h1, h2, _⟩ := h
  out_same h0
  out_vc

theorem fill.stays (a0 : BitVec 64) (a1 : BitVec 32) (a2 : BitVec 32) (hb0 : a0.toNat + a1.toNat < 2 ^ 64) : ∀ h as, fill.inv a0 a1 a2 h as → A64Safe.BlkP (fill.bufs a0 a1 a2) (fill.inv a0 a1 a2) (blockAt fill.blocks h) as := by
  intro h as hi
  unfold fill.inv at hi
  split at hi
  · rename_i y0 y1 y2
    kernel_exact fill.vc0 (a0 := a0) (a1 := a1) (a2 := a2) (y0 := y0) (y1 := y1) (y2 := y2) hb0 hi
  · rename_i x0 x2 x8 x9
    kernel_exact fill.vc1 (a0 := a0) (a1 := a1) (a2 := a2) (x0 := x0) (x2 := x2) (x8 := x8) (x9 := x9) hb0 hi
  · exact hi.elim

theorem fill.outside (img : Mem) (base : BitVec 64) (callee : Nat → BitVec 64) (data : Nat → BitVec 64)
    (hl : Placed img base fill.fn.u.code callee data) (hd : Holds img fill.fn.u.data data) (s : State) (hp : Pre img base 0 s) (a0 : BitVec 64) (a1 : BitVec 32) (a2 : BitVec 32)
    (ha : ArgsAt s [.x a0, .w a1, .w a2] []) (hb0 : a0.toNat + a1.toNat < 2 ^ 64) (M : Mem) (hM : Lends img 0 s M)
    (hB : A64Safe.Covers ([(a0, a1.toNat)] : A64Safe.Bufs) M) (k : Nat) :
    A64Safe.Fine fill.fn fill.blocks s [.x a0, .w a1, .w a2] M k [] := by
  kernel_exact A64Safe.fine_plain fill.checked (by kernel_rfl) (by kernel_rfl) ⟨data, hl, hd⟩ hp rfl ha hM (fill.stays a0 a1 a2 hb0) (show a0 = a0 ∧ a1 = a1 ∧ a2 = a2 ∧ True from ⟨rfl, ⟨rfl, ⟨rfl, True.intro⟩⟩⟩) hB k

def callsum.fn : OFn where
  js := [0, 2]
  room := 48
  u := {
    code := [.word 0xa9bd7bfd#32, .word 0xf9000bf5#32, .word 0x910003fd#32, .word 0xa9024ff4#32, .word 0x34000141#32,
    .word 0xaa0003f4#32, .word 0x2a1f03f3#32, .word 0x2a0103f5#32, .word 0xb8404680#32, .call 0,
    .word 0xf10006b5#32, .word 0xb130013#32, .word 0x54ffff81#32, .word 0x14000002#32, .word 0x2a1f03f3#32,
    .word 0x2a1303e0#32, .word 0xa9424ff4#32, .word 0xf9400bf5#32, .word 0xa8c37bfd#32, .word 0xd65f03c0#32]
    sig := ⟨[.x, .w], .w, 48, [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], false, [], false⟩
    lo := 0
    size := 0
    heads := [
      ⟨0, [.x, .w], ⟨2, [(0, .full (.var .x 0)), (1, .low (.var .w 1))], .junk, 48, []⟩⟩,
      ⟨8, [.w, .x, .x], ⟨3, [(0, .junk), (1, .junk), (2, .junk), (3, .junk), (4, .junk), (5, .junk), (6, .junk), (7, .junk), (8, .junk), (9, .junk), (10, .junk), (11, .junk), (12, .junk), (13, .junk), (14, .junk), (15, .junk), (16, .junk), (17, .junk), (18, .junk), (19, .full (.var .w 0)), (20, .full (.var .x 1)), (21, .full (.var .x 2)), (29, .junk), (30, .junk)] ++ scratchD, .junk, 0, [⟨40, .x, .init 19⟩, ⟨32, .x, .init 20⟩, ⟨16, .x, .init 21⟩, ⟨8, .x, .init 30⟩, ⟨0, .x, .init 29⟩]⟩⟩]
    callees := []
    data := [] }

def callsum.blocks : List Blk :=
  [⟨[],
    .ite (.cmp .eq .w (.var .w 1) (.lit 0))
      (.ret (.lit 0))
      (.jump 1 [(.w, (.lit 0)), (.x, (.var .x 0)), (.x, (.var .w 1))])⟩,
   ⟨[
      .bind .x (.val (.bin .add (.var .x 1) (.lit 4))),
      .load 8 ⟨.w, false, .w⟩ (.var .x 1),
      .ask 9 0],
    .bind .x (.val (.bin .sub (.var .x 2) (.lit 1))) <|
    .bind .w (.val (.bin .add (.var .x 5) (.var .w 0))) <|
    .ite (.cmp .ne .x (.var .x 2) (.lit 1))
      (.jump 1 [(.w, (.var .w 8)), (.x, (.var .x 3)), (.x, (.var .x 7))])
      (.ret (.var .w 8))⟩]

theorem callsum.checked : callsum.fn.check callsum.blocks = true := by kernel_rfl

theorem callsum.whole : callsum.blocks.all A64Safe.plainB = true := by kernel_rfl

def callsum.bufs (a0 : BitVec 64) (a1 : BitVec 32) : A64Safe.Bufs := [(a0, 4 * a1.toNat)]

def callsum.inv (a0 : BitVec 64) (a1 : BitVec 32) : Nat → List Val → Prop
  | 0, [.x y0, .w y1] => y0 = a0 ∧ y1 = a1 ∧ True
  | 1, [.w x19, .x x20, .x x21] => 4 * a1.toNat = (x20 - a0).toNat + 4 * x21.toNat ∧ (x20 - a0).toNat + 4 ≤ 4 * a1.toNat ∧ True
  | _, _ => False

theorem callsum.vc0 {a0 : BitVec 64} {a1 : BitVec 32} (hb0 : a0.toNat + 4 * a1.toNat < 2 ^ 64) {y0 : BitVec 64} {y1 : BitVec 32} (h : y0 = a0 ∧ y1 = a1 ∧ True) :
  (((y1) = (0#32) → True) ∧
  (¬ ((y1) = (0#32)) → 4 * a1.toNat = ((y0) - a0).toNat + 4 * (y1.setWidth 64).toNat ∧ ((y0) - a0).toNat + 4 ≤ 4 * a1.toNat ∧ True)) := by
  obtain ⟨h0, h1, _⟩ := h
  out_vc

theorem callsum.vc1 {a0 : BitVec 64} {a1 : BitVec 32} (hb0 : a0.toNat + 4 * a1.toNat < 2 ^ 64) {x19 : BitVec 32} {x20 : BitVec 64} {x21 : BitVec 64} (h : 4 * a1.toNat = (x20 - a0).toNat + 4 * x21.toNat ∧ (x20 - a0).toNat + 4 ≤ 4 * a1.toNat ∧ True) :
  ∀ v3 : BitVec 64, v3 = (x20 + 4#64) →
  (((x20) - a0).toNat + 4 ≤ 4 * a1.toNat ∨ False) ∧ (∀ v4 : BitVec 32, v4.toNat < 4294967296 →
  ∀ v5 v6 : BitVec 64, ∀ v7 : BitVec 64, v7 = (x21 - 1#64) →
  ∀ v8 : BitVec 32, v8 = (v5.setWidth 32 + x19) →
  ((¬ (x21) = (1#64) → 4 * a1.toNat = ((v3) - a0).toNat + 4 * (v7).toNat ∧ ((v3) - a0).toNat + 4 ≤ 4 * a1.toNat ∧ True) ∧
  (¬ (¬ (x21) = (1#64)) → True))) := by
  obtain ⟨h0, h1, _⟩ := h
  first
  |
    out_ptr x20 a0
    out_vc
  |
    out_off x20 a0
    out_vo

theorem callsum.stays (a0 : BitVec 64) (a1 : BitVec 32) (hb0 : a0.toNat + 4 * a1.toNat < 2 ^ 64) : ∀ h as, callsum.inv a0 a1 h as → A64Safe.BlkP (callsum.bufs a0 a1) (callsum.inv a0 a1) (blockAt callsum.blocks h) as := by
  intro h as hi
  unfold callsum.inv at hi
  split at hi
  · rename_i y0 y1
    kernel_exact callsum.vc0 (a0 := a0) (a1 := a1) (y0 := y0) (y1 := y1) hb0 hi
  · rename_i x19 x20 x21
    kernel_exact callsum.vc1 (a0 := a0) (a1 := a1) (x19 := x19) (x20 := x20) (x21 := x21) hb0 hi
  · exact hi.elim

theorem callsum.outside (img : Mem) (base : BitVec 64) (callee : Nat → BitVec 64) (data : Nat → BitVec 64)
    (hl : Placed img base callsum.fn.u.code callee data) (hd : Holds img callsum.fn.u.data data) (s : State) (hp : Pre img base 48 s) (a0 : BitVec 64) (a1 : BitVec 32)
    (ha : ArgsAt s [.x a0, .w a1] []) (hb0 : a0.toNat + 4 * a1.toNat < 2 ^ 64) (M : Mem) (hM : Lends img 48 s M)
    (hB : A64Safe.Covers ([(a0, 4 * a1.toNat)] : A64Safe.Bufs) M) (hs : Strange img base callee callsum.fn M s) (k : Nat) :
    ∃ ans, Heard callsum.fn.u base s ans ∧ A64Safe.Fine callsum.fn callsum.blocks s [.x a0, .w a1] M k ans := by
  kernel_exact A64Safe.fine_ask callsum.checked (by kernel_rfl) ⟨data, hl, hd⟩ hp rfl ha hM (callsum.stays a0 a1 hb0) (show a0 = a0 ∧ a1 = a1 ∧ True from ⟨rfl, ⟨rfl, True.intro⟩⟩) hB hs k

def offbyone.start (u : Unsaid) : State :=
  A64Safe.poised 0x10000#64 0x7fff0000#64 0 [0x7000004080#64, 0x0#64]
    [0x11000429#32, 0x2a1f03e8#32, 0x7100053f#32, 0x52800029#32, 0x1a819529#32, 0xb080508#32, 0xb840440a#32,
    0xf1000529#32, 0xb080148#32, 0x54ffff81#32, 0x2a0803e0#32, 0xd65f03c0#32]
    [(0x7000004080#64, [])] (unsaid := u)

theorem offbyone.leaves (u : Unsaid) : ∃ i t, i < 2000 ∧ runN i (offbyone.start u) = some t ∧ t.pc = 0x10018#64 ∧ next1 t = none :=
  A64Safe.stops_run 2000 _ _ (by kernel_rfl)

def bytes4 (l : List Nat) : List (BitVec 8) := bytesOfWords (l.map (BitVec.ofNat 32))

def sum.at3 (n : Nat) (buf : List Nat) (u : Unsaid := {}) : State :=
  poised 0x10000#64 0x7fff0000#64 0 [0x50000#64, BitVec.ofNat 64 n] (sum.fn.u.code.filterMap fun c => match c with | .word w => some w | _ => none)
    [(0x50000#64, bytes4 buf)] (unsaid := u)

def x0At (k : Nat) (s : State) : Option (BitVec 64 × BitVec 64) := (runN k s).map fun t => (t.pc, gpr t 0)

theorem machine_sums (u : Unsaid) : x0At 17 (sum.at3 3 [5, 70, 900] u) = some (0#64, 975#64) := by kernel_rfl

theorem model_sums :
    (outer .w noCalls sum.blocks 9 0 [.x 0x50000#64, .w 3#32] noMem (layout [(0x50000#64, bytes4 [5, 70, 900])]) []).toOption.map (·.1) =
      some 975#32 := by kernel_rfl

theorem short_buffer_machine (u : Unsaid) : stopsAt 40 (sum.at3 3 [5, 70] u) = some 0x10010#64 := by kernel_rfl

theorem short_buffer_model :
    outer .w noCalls sum.blocks 9 0 [.x 0x50000#64, .w 3#32] noMem (layout [(0x50000#64, bytes4 [5, 70])]) [] = .error (.outside 4) := by kernel_rfl

theorem few_rounds :
    outer .w noCalls sum.blocks 2 0 [.x 0x50000#64, .w 3#32] noMem (layout [(0x50000#64, bytes4 [5, 70, 900])]) [] = .error .fuel := by kernel_rfl

theorem empty_answers_are_noticed :
    outer .w noCalls callsum.blocks 9 0 [.x 0x50000#64, .w 3#32] noMem (layout [(0x50000#64, bytes4 [5, 70, 900])]) [] = .error .asked := by
  kernel_rfl

def codeOf (o : OFn) : List (BitVec 32) := o.u.code.filterMap fun c => match c with | .word w => some w | _ => none

def sum.img : Mem := layout [(0x10000#64, bytesOfWords (codeOf sum.fn))]

def sum.buf : Mem := layout [(0x50000#64, bytes4 [5, 70, 900])]

theorem layout_one {p a : BitVec 64} {l : List (BitVec 8)} : layout [(p, l)] a = l[(a - p).toNat]? := by
  unfold layout
  cases l[(a - p).toNat]? <;> rfl

theorem get_some {α : Type} {l : List α} {i : Nat} : (l[i]?).isSome = true ↔ i < l.length := by
  rw [Option.isSome_iff_ne_none, ne_eq, List.getElem?_eq_none_iff]
  omega

theorem sum.placed (callee : Nat → BitVec 64) : Placed sum.img 0x10000#64 sum.fn.u.code callee fun _ => 0#64 := by
  intro i sl h
  have hi : i < 11 := (List.getElem?_eq_some_iff.1 h).1
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ => cases h; exact (by kernel_rfl : wordAt sum.img _ = some _)

theorem sum.pre : Pre sum.img 0x10000#64 0 (sum.at3 3 [5, 70, 900]) := by
  refine ⟨rfl, by decide, by decide, fun a b h => ?_, fun a b h c => absurd c (Nat.not_lt_zero _), fun a c => absurd c (Nat.not_lt_zero _)⟩
  unfold sum.img at h
  rw [layout_one] at h
  show layout ((0x10000#64, bytesOfWords (codeOf sum.fn)) :: _) a = some b
  unfold layout
  rw [h]

theorem sum.lends : Lends sum.img 0 (sum.at3 3 [5, 70, 900]) sum.buf := by
  have key (a : BitVec 64) (h : (sum.buf a).isSome = true) : sum.img a = none := by
    unfold sum.buf at h
    rw [layout_one, get_some] at h
    unfold sum.img
    rw [layout_one, List.getElem?_eq_none_iff]
    have h1 : (bytes4 [5, 70, 900]).length = 12 := by kernel_rfl
    have h2 : (bytesOfWords (codeOf sum.fn)).length = 44 := by kernel_rfl
    rw [h1] at h
    rw [h2]
    bv_omega
  refine ⟨fun a b h => ?_, fun a h c => absurd c (Nat.not_lt_zero _), key⟩
  have h1 := key a (by rw [h]; rfl)
  unfold sum.img at h1
  rw [layout_one] at h1
  show layout ((0x10000#64, bytesOfWords (codeOf sum.fn)) :: (_, []) :: _) a = some b
  unfold layout
  rw [h1]
  exact h

theorem sum.covers : Covers [(0x50000#64, 4 * (3#32).toNat)] sum.buf := by
  intro b hb x hx
  cases hb with
  | head =>
    unfold sum.buf
    rw [layout_one, get_some]
    exact hx
  | tail _ h => cases h

theorem hypotheses_can_be_met : ∃ j t, runN j (sum.at3 3 [5, 70, 900]) = some t ∧ (gpr t 0).setWidth 32 = 975#32 ∧ t.pc = 0#64 := by
  have h := sum.outside sum.img 0x10000#64 (fun _ => 0#64) (fun _ => 0#64) (sum.placed _) holds_nil _ sum.pre 0x50000#64 3#32
    (fun i v h => by
      match i with
      | 0 => cases h; exact (by kernel_rfl : gpr (sum.at3 3 [5, 70, 900]) 0 = 0x50000#64)
      | 1 => cases h; exact (by kernel_rfl : (gpr (sum.at3 3 [5, 70, 900]) 1).setWidth 32 = 3#32)
      | n + 2 => cases h)
    (by decide) sum.buf sum.lends sum.covers 9
  have hm : outer .w noCalls sum.blocks 9 0 [.x 0x50000#64, .w 3#32] noMem sum.buf [] = .ok (975#32, sum.buf) := by kernel_rfl
  obtain ⟨j, t, h1, h2, h3⟩ := h.2.2.2.1 _ _ hm
  exact ⟨j, t, h1, h2, h3.pc⟩

theorem own_cells_are_seen : plain (.load .w (.lit 0) (.ret (.var .w 0))) = false := by kernel_rfl

def patched (o : OFn) (i : Nat) (w : BitVec 32) : OFn := { o with u := { o.u with code := o.u.code.set i (.word w) } }

theorem other_step_refused : (patched sum.fn 4 0xb840850a#32).check sum.blocks = false := by kernel_rfl

theorem other_store_refused : (patched fill.fn 4 0x38002408#32).check fill.blocks = false := by kernel_rfl

theorem no_blocks_refused : sum.fn.check [] = false := by kernel_rfl

theorem small_room_refused : ({ callsum.fn with room := 32 } : OFn).check callsum.blocks = false := by kernel_rfl

theorem exact_refused : ({ sum.fn with u := { sum.fn.u with sig := { sum.fn.u.sig with exact := true } } } : OFn).check sum.blocks = false := by kernel_rfl

theorem one_more_is_not_inside :
    ¬ BlkP (sum.bufs 0x50000#64 3#32) (sum.inv 0x50000#64 3#32) (blockAt sum.blocks 1) [.w 0#32, .x 0x5000c#64, .x 1#64] := by
  intro h
  have h1 := (h _ rfl).1
  rcases h1 with h1 | h1
  · exact absurd h1 (by decide)
  · exact h1

theorem marked : callsum.fn.free = true := by kernel_rfl

theorem not_marked : sum.fn.free = false := by kernel_rfl

theorem stuck_callee_breaks_the_mark : ¬ Obeys noMem 4#64 0 { State.empty with pc := 4#64 } := by
  intro h
  obtain ⟨k, t, h1, _, h2⟩ := h rfl 0 _ [] rfl rfl rfl ⟨⟨0, Nat.le_refl 0, rfl, rfl, fun _ h => (by cases h)⟩, fun _ _ h => (by cases h), fun _ _ h => h⟩ rfl
  cases k with
  | zero =>
    cases h1
    exact absurd h2.pc (by decide)
  | succ k => cases h1

def lone : State := { State.empty with pc := 0x1000#64, mem := layout [(0x1000#64, bytesOfWords [0xd65f03c0#32])], gprs := fun r => if r = 30 then 0x2000#64 else 0#64 }

theorem lone_step : next1 lone = some (lone.setPc 0x2000#64) := by kernel_rfl

theorem lone_ends : next1 (lone.setPc 0x2000#64) = none := by kernel_rfl

theorem plain_return_obeys : Obeys noMem 0x1000#64 64 lone := by
  intro _ i s hb h hp ho _ _
  match i with
  | 0 =>
    cases h
    refine ⟨1, lone.setPc 0x2000#64, one' lone_step, fun _ => first, rfl, rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ h => (by cases h), fun _ _ h => h, fun h => (by cases h), rfl, fun _ h => (by cases h), ho⟩
  | 1 =>
    rw [one' lone_step] at h
    cases h
    exact absurd hp (by decide)
  | i + 2 =>
    have : runN (i + 2) lone = none := by
      show (next1 lone).bind (runN (i + 1)) = none
      rw [lone_step]
      show (next1 (lone.setPc 0x2000#64)).bind (runN i) = none
      rw [lone_ends]
      rfl
    rw [this] at h
    cases h
where
  first : Firsts lone 1 := fun j hj v hv hp _ => by
    obtain rfl : j = 0 := by omega
    cases hv
    exact absurd hp (by decide)
  one' {s t : State} (h : next1 s = some t) : runN 1 s = some t := by
    show (next1 s).bind (runN 0) = some t
    rw [h]
    rfl

def glob_rw.fn : OFn where
  js := [3]
  room := 0
  globs := [8]
  gmap := [(0, 0, 0)]
  u := {
    code := [.page 0 0, .memLo (.ldr .w false .w) 1 0 0, .memLo (.str .w .w) 1 0 0, .word 0x52800000#32, .word 0xd65f03c0#32]
    sig := ⟨[], .w, 0, [2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], false, [], false⟩
    lo := 0
    size := 0
    heads := [⟨0, [], ⟨0, [], .junk, 0, []⟩⟩]
    callees := []
    data := [] }

def glob_rw.blocks : List Blk :=
  [⟨[.load 1 ⟨.w, false, .w⟩ (.var .x 0),
     .store 2 .w (.var .x 0) .w (.var .w 1)],
    .ret (.lit 0)⟩]

theorem glob_rw.checked : glob_rw.fn.checkG glob_rw.blocks = true := by kernel_rfl

theorem glob_rw.bad_gmap : ({ glob_rw.fn with gmap := [(0, 1, 0)] }).checkG glob_rw.blocks = false := by kernel_rfl

theorem glob_rw.outside (img : Mem) (base : BitVec 64) (callee : Nat → BitVec 64) (data : Nat → BitVec 64)
    (hl : Placed img base glob_rw.fn.u.code callee data) (hd : Holds img glob_rw.fn.u.data data)
    (g0 : BitVec 64) (hgmap : GMapOk glob_rw.fn [g0] data)
    (s : State) (hp : Pre img base 0 s) (ha : ArgsAt s [] [])
    (M : Mem) (hM : Lends img 0 s M)
    (hB : A64Safe.Covers ([(g0, 8)] : A64Safe.Bufs) M) (k : Nat) :
    A64Safe.FineG glob_rw.fn glob_rw.blocks s [] [g0] M k [] := by
  have hst : ∀ h as, (fun (h : Nat) (as : List Val) => match h, as with | 0, [.x y0] => y0 = g0 | _, _ => False) h as →
      A64Safe.BlkP ([(g0, 8)] : A64Safe.Bufs) (fun (h : Nat) (as : List Val) => match h, as with | 0, [.x y0] => y0 = g0 | _, _ => False) (blockAt glob_rw.blocks h) as := by
    intro h as hi
    cases h with
    | zero =>
      cases as with
      | nil => exact hi.elim
      | cons v rest =>
        cases v with
        | w _ => exact hi.elim
        | x y0 =>
          cases rest with
          | nil =>
            change y0 = g0 at hi
            subst y0
            refine ⟨Or.inl ?_, fun _ _ => ⟨Or.inl ?_, trivial⟩⟩ <;> simp [E.ev, envOf, Env.set, of64, Val.at64, MemWidth.bytes]
          | cons _ _ => exact hi.elim
    | succ _ => exact hi.elim
  exact A64Safe.fine_plain_g glob_rw.checked rfl rfl ⟨data, hl, hd, hgmap⟩ hp rfl ha hM hst rfl hB k

def pac_out.fn : OFn where
  js := [3]
  room := 0
  u := {
    code := [.word 0xd503233f#32, .word 0xb9000001#32, .word 0xd50323bf#32, .word 0xd65f03c0#32]
    sig := ⟨[.x, .w], .x, 0, [2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], false, [], false⟩
    lo := 0
    size := 0
    heads := [⟨0, [.x, .w], ⟨2, [(0, .full (.var .x 0)), (1, .low (.var .w 1))], .junk, 0, []⟩⟩]
    callees := []
    data := [] }

def pac_out.blocks : List Blk :=
  [⟨[.store 1 .w (.var .x 0) .w (.var .w 1)], .ret (.var .x 0)⟩]

theorem pac_out.checked : pac_out.fn.check pac_out.blocks = true := by kernel_rfl

def tail_out.fn : OFn where
  js := [0]
  room := 0
  u := {
    code := [.tail 0]
    sig := ⟨[.x], .x, 0, [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 72, 73, 74, 75, 76, 77, 78, 79], false, [], false⟩
    lo := 0
    size := 0
    heads := [⟨0, [.x], ⟨1, [(0, .full (.var .x 0))], .junk, 0, []⟩⟩]
    callees := []
    data := [] }

def tail_out.blocks : List Blk :=
  [⟨[.ask 0 0], .ret (.var .x 1)⟩]

theorem tail_out.checked : tail_out.fn.check tail_out.blocks = true := by kernel_rfl

theorem tail_out.marked : tail_out.fn.free = true := by kernel_rfl

theorem tail_out.bad_keep : ({ tail_out.fn with u := { tail_out.fn.u with sig := { tail_out.fn.u.sig with keep := 30 :: tail_out.fn.u.sig.keep } } }).check tail_out.blocks = false := by kernel_rfl

def field_ok.fn : OFn where
  js := [2]
  room := 0
  u := {
    code := [.word 0xf9400001#32, .word 0xb9400020#32, .word 0xd65f03c0#32]
    sig := ⟨[.x], .w, 0, [2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], false, [], false⟩
    lo := 0
    size := 0
    heads := [⟨0, [.x], ⟨1, [(0, .full (.var .x 0))], .junk, 0, []⟩⟩]
    callees := []
    data := [] }

def field_ok.blocks : List Blk :=
  [⟨[.load 0 ⟨.x, false, .x⟩ (.var .x 0),
     .load 1 ⟨.w, false, .w⟩ (.var .x 1)],
    .ret (.var .w 2)⟩]

theorem field_ok.checked : field_ok.fn.check field_ok.blocks = true := by kernel_rfl

theorem field_ok.outside (img : Mem) (base : BitVec 64) (callee : Nat → BitVec 64) (data : Nat → BitVec 64)
    (hl : Placed img base field_ok.fn.u.code callee data) (hd : Holds img field_ok.fn.u.data data)
    (a0 f0 : BitVec 64) (s : State) (hp : Pre img base 0 s) (ha : ArgsAt s [.x a0] [])
    (M : Mem) (hM : Lends img 0 s M)
    (hB : A64Safe.Covers ([(a0, 8), (f0, 4)] : A64Safe.Bufs) M)
    (hf0 : dwordAt M (a0 + 0#64) = some f0) (k : Nat) :
    A64Safe.Fine field_ok.fn field_ok.blocks s [.x a0] M k [] := by
  have hst : ∀ h as, (fun (h : Nat) (as : List Val) => match h, as with | 0, [.x y0] => y0 = a0 | _, _ => False) h as →
      A64Safe.BlkP ([(a0, 8), (f0, 4)] : A64Safe.Bufs) (fun (h : Nat) (as : List Val) => match h, as with | 0, [.x y0] => y0 = a0 | _, _ => False) (blockAt field_ok.blocks h) as [(a0 + 0#64, f0)] := by
    intro h as hi
    cases h with
    | zero =>
      cases as with
      | nil => exact hi.elim
      | cons v rest =>
        cases v with
        | w _ => exact hi.elim
        | x y0 =>
          cases rest with
          | nil =>
            change y0 = a0 at hi
            subst a0
            refine ⟨Or.inl (by change (y0 - y0).toNat + 8 ≤ 8; bv_omega), fun v hfeq _ => ?_⟩
            have hv : v = f0 := A64Safe.fieldEq_iff.1 hfeq (y0 + 0#64, f0) List.mem_cons_self (by change y0 = y0 + 0#64; simp)
            subst v
            refine ⟨Or.inr (Or.inl (by simp [E.ev, envOf, Env.set, of64, Val.mk, Val.at64, MemWidth.bytes])), fun _ _ => trivial⟩
          | cons _ _ => exact hi.elim
    | succ _ => exact hi.elim
  exact A64Safe.fine_plain_fields field_ok.checked rfl rfl ⟨data, hl, hd⟩ hp rfl ha hM hst rfl hB
    (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; exact hf0) k

theorem turned_step {a0 a1 x0 x8 x9 : BitVec 64} (hb0 : a0.toNat + a1.toNat < 2 ^ 64)
    (h : a1.toNat = (x8 - a0).toNat + (x9 - a0).toNat ∧ (x8 - a0).toNat + 1 ≤ a1.toNat ∧ (x9 - a0).toNat + 1 ≤ a1.toNat ∧ True) :
    (((x8) - a0).toNat + 1 ≤ a1.toNat ∨ False) ∧ (∀ v3 : BitVec 32, v3.toNat < 256 →
    (((x9 + 0xffffffffffffffff#64) - a0).toNat + 1 ≤ a1.toNat ∨ False) ∧ (∀ v4 : BitVec 32, v4.toNat < 256 →
    (((x9 + 0xffffffffffffffff#64) - a0).toNat + 1 ≤ a1.toNat ∨ False) ∧ ((((x8) - a0).toNat + 1 ≤ a1.toNat ∨ False) ∧
    (∀ v5 : BitVec 64, v5 = (x8 + 0xffffffffffffffff#64) → ∀ v6 : BitVec 64, v6 = (x9 + 1#64) →
    (((x9).toNat < (v5).toNat → a1.toNat = ((v5) - a0).toNat + ((v6) - a0).toNat ∧ ((v5) - a0).toNat + 1 ≤ a1.toNat ∧ ((v6) - a0).toNat + 1 ≤ a1.toNat ∧ True) ∧
    (¬ ((x9).toNat < (v5).toNat) → True)))))) := by
  obtain ⟨h0, h1, h2, _⟩ := h
  first
  |
    out_ptr x8 a0
    out_ptr x9 a0
    out_vc
  |
    out_off x0 a0
    out_off x8 a0
    out_off x9 a0
    out_vo

end A64Safe.OutTest
