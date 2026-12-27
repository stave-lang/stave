import A64Run

set_option autoImplicit false
set_option linter.unusedVariables false

open A64 A64Run

def f_5_31.code : List Slot :=
  [.word 0xd282aaa1#32, .word 0xca010001#32, .word 0x52848483#32, .word 0x528f37c2#32, .word 0x72b73102#32,
    .word 0x1ac12463#32, .word 0x6b02003f#32, .word 0x54000809#32, .word 0x5282eac2#32, .word 0xb020063#32,
    .word 0xd369a022#32, .word 0xca010061#32, .word 0xeb02001f#32, .word 0x540001e0#32, .word 0xd2839964#32,
    .word 0x528000a2#32, .word 0x9b047c21#32, .word 0x313f683f#32, .word 0x540000a8#32, .word 0xeb00007f#32,
    .word 0x54000560#32, .word 0x71000442#32, .word 0x54ffff61#32, .word 0xca010060#32, .word 0x528019e1#32,
    .word 0x72a0f581#32, .word 0x4a010000#32, .word 0xd65f03c0#32, .word 0xd284a1e2#32, .word 0xd284a2a5#32,
    .word 0x12835ce4#32, .word 0x9b027c22#32, .word 0x52840121#32, .word 0xb010041#32, .word 0xca020021#32,
    .word 0x9b057c21#32, .word 0x6b04003f#32, .word 0x54000588#32, .word 0xd2987104#32, .word 0xd281ec65#32,
    .word 0xf2b36524#32, .word 0xf2c03c84#32, .word 0xca040021#32, .word 0x92407c02#32, .word 0xca050042#32,
    .word 0x8b010421#32, .word 0x8b010c21#32, .word 0x8b010c21#32, .word 0xca040021#32, .word 0x8b010421#32,
    .word 0x8b010c21#32, .word 0x8b010c21#32, .word 0xca040021#32, .word 0x8b010421#32, .word 0x8b010c21#32,
    .word 0x8b010c21#32, .word 0xca040021#32, .word 0x8b010421#32, .word 0x8b010c21#32, .word 0x8b010c21#32,
    .word 0xca010041#32, .word 0xca010061#32, .word 0x17ffffd0#32, .word 0xaa0303e1#32, .word 0x71000442#32,
    .word 0x54fffa41#32, .word 0xca010060#32, .word 0x528019e1#32, .word 0x72a0f581#32, .word 0x4a010000#32,
    .word 0xd65f03c0#32, .word 0x110cc863#32, .word 0x528366a2#32, .word 0x6b02003f#32, .word 0x54fff808#32,
    .word 0xd2ba5002#32, .word 0xd296b4a1#32, .word 0xf2c96b42#32, .word 0xf2a052c1#32, .word 0xf2e00022#32,
    .word 0x17ffffbb#32, .word 0xd283b764#32, .word 0x52924462#32, .word 0xca040064#32, .word 0x72a336e2#32,
    .word 0xaa0303e5#32, .word 0x9ba27c84#32, .word 0x17ffffd3#32]

def f_5_31.unit : Fn where
  code := f_5_31.code
  sig := ⟨[.x], .w, 0, [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x], ⟨1, [(0, .full (.var .x 0))], .junk, 0, []⟩⟩,
    ⟨11, [.x, .x, .x, .w], ⟨4, [(0, .full (.var .x 0)), (1, .full (.var .x 1)), (2, .full (.var .x 2)), (3, .full (.var .w 3))], .junk, 0, []⟩⟩,
    ⟨17, [.x, .x, .w, .w], ⟨4, [(0, .full (.var .x 0)), (1, .full (.var .x 1)), (2, .full (.var .w 2)), (3, .full (.var .w 3)), (4, .junk), (5, .junk)], .junk, 0, []⟩⟩,
    ⟨19, [.x, .x, .w, .w], ⟨4, [(0, .full (.var .x 0)), (1, .full (.var .x 1)), (2, .full (.var .w 2)), (3, .full (.var .w 3)), (4, .junk), (5, .junk)], .junk, 0, []⟩⟩,
    ⟨42, [.x, .x, .w, .x, .w], ⟨5, [(0, .full (.var .x 0)), (1, .full (.var .x 1)), (2, .junk), (3, .full (.var .w 2)), (4, .full (.var .x 3)), (5, .full (.var .w 4))], .junk, 0, []⟩⟩]
  callees := []

mutual

def f_5_31.L44 (x0 : BitVec 64) (x1 : BitVec 64) (w2 : BitVec 32) (w3 : BitVec 32) : Option (BitVec 32) :=
  if (BitVec.uaddOverflow (x1.setWidth 32) (0xfda#32)) && ((x1.setWidth 32 + 0xfda#32) != 0#32) then
    some ((w3.setWidth 64 ^^^ x1).setWidth 32 ^^^ 0x7ac00cf#32)
  else
    f_5_31.L4c x0 x1 w2 w3
partial_fixpoint

def f_5_31.L4c (x0 : BitVec 64) (x1 : BitVec 64) (w2 : BitVec 32) (w3 : BitVec 32) : Option (BitVec 32) :=
  if w3.setWidth 64 == x0 then
    if w2 != 1#32 then
      f_5_31.L4c x0 (w3.setWidth 64) (w2 - 1#32) w3
    else
      let v6 : BitVec 32 := (w3.setWidth 64 ^^^ w3.setWidth 64).setWidth 32 ^^^ 0x7ac00cf#32
      some v6
  else
    if w2 != 1#32 then
      f_5_31.L44 x0 x1 (w2 - 1#32) w3
    else
      some ((w3.setWidth 64 ^^^ x1).setWidth 32 ^^^ 0x7ac00cf#32)
partial_fixpoint

end

def f_5_31.La8 (x0 : BitVec 64) (x1 : BitVec 64) (w3 : BitVec 32) (x4 : BitVec 64) (w5 : BitVec 32) : Option (BitVec 32) :=
  let v5 : BitVec 64 := x1 ^^^ x4
  let v8 : BitVec 64 := v5 + (v5 <<< 1)
  let v9 : BitVec 64 := v8 + (v8 <<< 3)
  let v11 : BitVec 64 := (v9 + (v9 <<< 3)) ^^^ x4
  let v12 : BitVec 64 := v11 + (v11 <<< 1)
  let v13 : BitVec 64 := v12 + (v12 <<< 3)
  let v15 : BitVec 64 := (v13 + (v13 <<< 3)) ^^^ x4
  let v16 : BitVec 64 := v15 + (v15 <<< 1)
  let v17 : BitVec 64 := v16 + (v16 <<< 3)
  let v19 : BitVec 64 := (v17 + (v17 <<< 3)) ^^^ x4
  let v20 : BitVec 64 := v19 + (v19 <<< 1)
  let v21 : BitVec 64 := v20 + (v20 <<< 3)
  let v23 : BitVec 64 := ((x0 &&& 0xffffffff#64) ^^^ w5.setWidth 64) ^^^ (v21 + (v21 <<< 3))
  f_5_31.L44 x0 ((w3.setWidth 64 ^^^ v23) * 0x1ccb#64) (5#32) w3

def f_5_31.L2c (x0 : BitVec 64) (x1 : BitVec 64) (x2 : BitVec 64) (w3 : BitVec 32) : Option (BitVec 32) :=
  let v4 : BitVec 64 := w3.setWidth 64 ^^^ x1
  if x0 == x2 then
    let v5 : BitVec 64 := v4 * 0x250f#64
    let v8 : BitVec 64 := ((v5.setWidth 32 + 0x2009#32).setWidth 64 ^^^ v5) * 0x2515#64
    if (0xffffe518#32).ult (v8.setWidth 32) then
      let v10 : BitVec 64 := ((w3.setWidth 64 ^^^ 0x1dbb#64).setWidth 32).setWidth 64 * 0x19b79223#64
      f_5_31.La8 x0 v8 w3 v10 w3
    else
      f_5_31.La8 x0 v8 w3 (0x1e49b29c388#64) (0xf63#32)
  else
    f_5_31.L44 x0 (v4 * 0x1ccb#64) (5#32) w3

def f_5_31 (x0 : BitVec 64) : Option (BitVec 32) :=
  let v1 : BitVec 64 := x0 ^^^ 0x1555#64
  let v2 : BitVec 32 := 0x2424#32 >>> ((v1.setWidth 32).toNat % 32)
  if (v1.setWidth 32).ule (0xb98879be#32) then
    let v3 : BitVec 32 := v2 + 0x332#32
    if (0x1b35#32).ult (v1.setWidth 32) then
      f_5_31.L2c x0 v1 (v1 <<< 23) v3
    else
      f_5_31.L2c x0 (0x296b5a5#64) (0x14b5ad2800000#64) v3
  else
    f_5_31.L2c x0 v1 (v1 <<< 23) (v2 + 0x1756#32)

def f_5_31.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base f_5_31.code fun _ => 0

lift_check f_5_31

theorem f_5_31.correct (img : Mem) (base : BitVec 64) (hl : f_5_31.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (x0 : BitVec 64) (h0 : gpr s 0 = x0) :
    (∀ r, f_5_31 x0 = some r → ∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = r ∧ Post 0 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    (f_5_31 x0 = none → ∀ k, (runN k s).isSome = true) := by
  have h := correct_of (f_5_31.meets hl) [.x x0] hp rfl ⟨h0, trivial⟩
  kernel_exact And.intro h.1 (h.2 rfl)

def f_10_28.code : List Slot :=
  [.word 0x5283b9c2#32, .word 0x52998be5#32, .word 0x4a020003#32, .word 0x72aad0a5#32, .word 0x4a020002#32,
    .word 0xd28438e4#32, .word 0x1b057c63#32, .word 0xd375d041#32, .word 0x9ac32021#32, .word 0xcb020021#32,
    .word 0xca020021#32, .word 0x9b047c21#32, .word 0x4a010000#32, .word 0xd65f03c0#32]

def f_10_28.unit : Fn where
  code := f_10_28.code
  sig := ⟨[.w], .w, 0, [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.w], ⟨1, [(0, .low (.var .w 0))], .junk, 0, []⟩⟩]
  callees := []

def f_10_28 (w0 : BitVec 32) : BitVec 32 :=
  let v2 : BitVec 32 := w0 ^^^ 0x1dce#32
  let v5 : BitVec 64 := (v2.setWidth 64 <<< 11) <<< ((((w0 ^^^ 0x1dce#32) * 0x5685cc5f#32).setWidth 64).toNat % 64)
  let v9 : BitVec 32 := w0 ^^^ (((v5 - v2.setWidth 64) ^^^ v2.setWidth 64) * 0x21c7#64).setWidth 32
  v9

def f_10_28.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base f_10_28.code fun _ => 0

lift_check f_10_28

theorem f_10_28.correct (img : Mem) (base : BitVec 64) (hl : f_10_28.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (w0 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = w0) :
    ∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = f_10_28 w0 ∧ Post 0 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (f_10_28.meets hl) [.w w0] hp rfl ⟨h0, trivial⟩).1 _ rfl

def f_14_16.code : List Slot :=
  [.word 0xa9bc7bfd#32, .word 0x910003fd#32, .word 0xa90153f3#32, .word 0x52817b93#32, .word 0x4a130013#32,
    .word 0xa9025bf5#32, .word 0xca010273#32, .word 0x72000815#32, .word 0x54000220#32, .word 0xaa0103f6#32,
    .word 0xa90363f7#32, .word 0x2a0103f8#32, .word 0x52800014#32, .word 0x928094d7#32, .word 0xd503201f#32,
    .word 0xd503201f#32, .word 0x2a1803e0#32, .call 0, .word 0x8b204260#32, .word 0x11000694#32,
    .word 0xca160000#32, .word 0xca170013#32, .word 0x6b1402bf#32, .word 0x54ffff21#32, .word 0xa94363f7#32,
    .word 0xd2800580#32, .word 0xca000273#32, .word 0xd28413e1#32, .word 0xa9425bf5#32, .word 0x52845cc0#32,
    .word 0x9b017e73#32, .word 0x4a130000#32, .word 0xa94153f3#32, .word 0xa8c47bfd#32, .word 0xd65f03c0#32]

def f_14_16.unit : Fn where
  code := f_14_16.code
  sig := ⟨[.w, .x], .w, 64, [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.w, .x], ⟨2, [(0, .low (.var .w 0)), (1, .full (.var .x 1))], .junk, 64, []⟩⟩,
    ⟨16, [.x, .w, .w, .x, .w], ⟨5, [(0, .junk), (1, .junk), (2, .junk), (3, .junk), (4, .junk), (5, .junk), (19, .full (.var .x 0)), (20, .full (.var .w 1)), (21, .full (.var .w 2)), (22, .full (.var .x 3)), (23, .full (.lit 18446744073709550425)), (24, .full (.var .w 4)), (29, .junk), (30, .junk)] ++ scratchD, .junk, 0, [⟨56, .x, .init 24⟩, ⟨48, .x, .init 23⟩, ⟨40, .x, .init 22⟩, ⟨32, .x, .init 21⟩, ⟨24, .x, .init 20⟩, ⟨16, .x, .init 19⟩, ⟨8, .x, .init 30⟩, ⟨0, .x, .init 29⟩]⟩⟩,
    ⟨25, [.x], ⟨1, [(0, .junk), (1, .junk), (2, .junk), (3, .junk), (4, .junk), (5, .junk), (19, .full (.var .x 0)), (20, .junk), (21, .junk), (22, .junk), (29, .junk), (30, .junk)] ++ scratchD, .junk, 0, [⟨40, .x, .init 22⟩, ⟨32, .x, .init 21⟩, ⟨24, .x, .init 20⟩, ⟨16, .x, .init 19⟩, ⟨8, .x, .init 30⟩, ⟨0, .x, .init 29⟩]⟩⟩]
  callees := [⟨f_10_28.unit.sig, true⟩]

def f_14_16.L64 (x19 : BitVec 64) : Option (BitVec 32) :=
  some (0x22e6#32 ^^^ ((x19 ^^^ 0x2c#64) * 0x209f#64).setWidth 32)

def f_14_16.L40 (x19 : BitVec 64) (w20 : BitVec 32) (w21 : BitVec 32) (x22 : BitVec 64) (w24 : BitVec 32) : Option (BitVec 32) :=
  let v5 : BitVec 32 := f_10_28 w24
  let v7 : BitVec 32 := w20 + 1#32
  let v9 : BitVec 64 := ((x19 + v5.setWidth 64) ^^^ x22) ^^^ 0xfffffffffffffb59#64
  if w21 != v7 then
    f_14_16.L40 v9 v7 w21 x22 w24
  else
    f_14_16.L64 v9
partial_fixpoint

def f_14_16 (w0 : BitVec 32) (x1 : BitVec 64) : Option (BitVec 32) :=
  let v3 : BitVec 64 := (w0 ^^^ 0xbdc#32).setWidth 64 ^^^ x1
  let v4 : BitVec 32 := w0 &&& 7#32
  if v4 == 0#32 then
    f_14_16.L64 v3
  else
    f_14_16.L40 v3 (0#32) v4 x1 (x1.setWidth 32)

def f_14_16.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  ∃ c0 : BitVec 64, Placed img base f_14_16.code (fun k => [c0].getD k 0) ∧
    f_10_28.Loaded img c0

lift_check f_14_16 f_10_28

theorem f_14_16.correct (img : Mem) (base : BitVec 64) (hl : f_14_16.Loaded img base) (s : State)
    (hp : Pre img base 64 s) (w0 : BitVec 32) (x1 : BitVec 64) (h0 : (gpr s 0).setWidth 32 = w0) (h1 : gpr s 1 = x1) :
    (∀ r, f_14_16 w0 x1 = some r → ∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = r ∧ Post 64 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    (f_14_16 w0 x1 = none → ∀ k, (runN k s).isSome = true) := by
  have h := correct_of (f_14_16.meets hl) [.w w0, .x x1] hp rfl ⟨h0, h1, trivial⟩
  kernel_exact And.intro h.1 (h.2 rfl)

def f_23_0.code : List Slot :=
  [.word 0x5112a407#32, .word 0xca020024#32, .word 0x4a0000e7#32, .word 0x5281e623#32, .word 0x4a030003#32,
    .word 0x720008e7#32, .word 0xca040063#32, .word 0x54000180#32, .word 0x12001428#32, .word 0x52800005#32,
    .word 0xd283f3c6#32, .word 0xb2400063#32, .word 0x110004a5#32, .word 0x9ac308c4#32, .word 0x9b039883#32,
    .word 0xca010063#32, .word 0x9ac82463#32, .word 0x6b0500ff#32, .word 0x54ffff21#32, .word 0xca230023#32,
    .word 0x52840924#32, .word 0xd2846265#32, .word 0xb040000#32, .word 0xca011424#32, .word 0xd2811586#32,
    .word 0x9b057c63#32, .word 0xca060084#32, .word 0x6b07001f#32, .word 0x54000200#32, .word 0x91361885#32,
    .word 0xd2849f40#32, .word 0xeb0200bf#32, .word 0x8b000040#32, .word 0xd288c4e2#32, .word 0x9a823000#32,
    .word 0xca030003#32, .word 0xd283f562#32, .word 0x9b027c63#32, .word 0xca000063#32, .word 0x9b027c63#32,
    .word 0xca000063#32, .word 0x9b027c63#32, .word 0xca000063#32, .word 0x9b027c63#32, .word 0xca040020#32,
    .word 0xca030000#32, .word 0xd65f03c0#32]

def f_23_0.unit : Fn where
  code := f_23_0.code
  sig := ⟨[.w, .x, .x], .x, 0, [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.w, .x, .x], ⟨3, [(0, .low (.var .w 0)), (1, .full (.var .x 1)), (2, .full (.var .x 2))], .junk, 0, []⟩⟩,
    ⟨11, [.w, .x, .x, .x, .w, .w, .w], ⟨7, [(0, .low (.var .w 0)), (1, .full (.var .x 1)), (2, .full (.var .x 2)), (3, .full (.var .x 3)), (4, .junk), (5, .full (.var .w 4)), (6, .full (.lit 8094)), (7, .full (.var .w 5)), (8, .full (.var .w 6))], .junk, 0, []⟩⟩,
    ⟨19, [.w, .x, .x, .x, .w], ⟨5, [(0, .low (.var .w 0)), (1, .full (.var .x 1)), (2, .full (.var .x 2)), (3, .full (.var .x 3)), (4, .junk), (5, .junk), (6, .junk), (7, .full (.var .w 4)), (8, .junk)], .junk, 0, []⟩⟩]
  callees := []

def f_23_0.L4c (w0 : BitVec 32) (x1 : BitVec 64) (x2 : BitVec 64) (x3 : BitVec 64) (w7 : BitVec 32) : Option (BitVec 64) :=
  let v8 : BitVec 64 := (x1 ^^^ (~~~x3)) * 0x2313#64
  let v9 : BitVec 64 := (x1 ^^^ (x1 <<< 5)) ^^^ 0x8ac#64
  if (w0 + 0x2049#32) == w7 then
    some ((x1 ^^^ v9) ^^^ v8)
  else
    let v12 : BitVec 64 := if (v9 + 0xd86#64).ult x2 then x2 + 0x24fa#64 else 0x4627#64
    let v18 : BitVec 64 := (((((v12 ^^^ v8) * 0x1fab#64) ^^^ v12) * 0x1fab#64) ^^^ v12) * 0x1fab#64
    some ((x1 ^^^ v9) ^^^ ((v18 ^^^ v12) * 0x1fab#64))

def f_23_0.L2c (w0 : BitVec 32) (x1 : BitVec 64) (x2 : BitVec 64) (x3 : BitVec 64) (w5 : BitVec 32) (w7 : BitVec 32) (w8 : BitVec 32) : Option (BitVec 64) :=
  let v7 : BitVec 64 := x3 ||| 1#64
  let v8 : BitVec 32 := w5 + 1#32
  let v12 : BitVec 64 := ((0x1f9e#64 - ((0x1f9e#64 / v7) * v7)) ^^^ x1) >>> ((w8.setWidth 64).toNat % 64)
  if w7 != v8 then
    f_23_0.L2c w0 x1 x2 v12 v8 w7 w8
  else
    f_23_0.L4c w0 x1 x2 v12 w7
partial_fixpoint

def f_23_0 (w0 : BitVec 32) (x1 : BitVec 64) (x2 : BitVec 64) : Option (BitVec 64) :=
  let v7 : BitVec 32 := ((w0 - 0x4a9#32) ^^^ w0) &&& 7#32
  let v8 : BitVec 64 := (w0 ^^^ 0xf31#32).setWidth 64 ^^^ (x1 ^^^ x2)
  if v7 == 0#32 then
    f_23_0.L4c w0 x1 x2 v8 v7
  else
    f_23_0.L2c w0 x1 x2 v8 (0#32) v7 (x1.setWidth 32 &&& 0x3f#32)

def f_23_0.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base f_23_0.code fun _ => 0

lift_check f_23_0

theorem f_23_0.correct (img : Mem) (base : BitVec 64) (hl : f_23_0.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (w0 : BitVec 32) (x1 : BitVec 64) (x2 : BitVec 64) (h0 : (gpr s 0).setWidth 32 = w0) (h1 : gpr s 1 = x1) (h2 : gpr s 2 = x2) :
    (∀ r, f_23_0 w0 x1 x2 = some r → ∃ k t, runN k s = some t ∧ gpr t 0 = r ∧ Post 0 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    (f_23_0 w0 x1 x2 = none → ∀ k, (runN k s).isSome = true) := by
  have h := correct_of (f_23_0.meets hl) [.w w0, .x x1, .x x2] hp rfl ⟨h0, h1, h2, trivial⟩
  kernel_exact And.intro h.1 (h.2 rfl)

