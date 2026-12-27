import A64Run

set_option autoImplicit false
set_option linter.unusedVariables false

open A64 A64Run

def f_6_14.code : List Slot :=
  [.word 0xd29829e1#32, .word 0xd28d9b82#32, .word 0xf2b35a61#32, .word 0xf2ada6a2#32, .word 0xf2d0de01#32,
    .word 0xf2d9caa2#32, .word 0xf2ef5481#32, .word 0x8b010001#32, .word 0xd287e1c0#32, .word 0xca000021#32,
    .word 0xb2400021#32, .word 0xf2fcb442#32, .word 0xd2830983#32, .word 0x9ac10840#32, .word 0x9b018800#32,
    .word 0xca030000#32, .word 0x11189c01#32, .word 0x4a000020#32, .word 0xd65f03c0#32]

def f_6_14.unit : Fn where
  code := f_6_14.code
  sig := ⟨[.x], .w, 0, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x], ⟨1, [(0, .full (.var .x 0))], .junk, 0, []⟩⟩]
  callees := []

def f_6_14 (x0 : BitVec 64) : BitVec 32 :=
  let v3 : BitVec 64 := ((x0 + 0x7aa486f09ad3c14f#64) ^^^ 0x3f0e#64) ||| 1#64
  let v6 : BitVec 64 := (0xe5a2ce556d356cdc#64 - ((0xe5a2ce556d356cdc#64 / v3) * v3)) ^^^ 0x184c#64
  (v6.setWidth 32 + 0x627#32) ^^^ v6.setWidth 32

def f_6_14.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base f_6_14.code fun _ => 0

lift_check f_6_14

theorem f_6_14.correct (img : Mem) (base : BitVec 64) (hl : f_6_14.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (x0 : BitVec 64) (h0 : gpr s 0 = x0) :
    ∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = f_6_14 x0 ∧ Post 0 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (f_6_14.meets hl) [.x x0] hp rfl ⟨h0, trivial⟩).1 _ rfl

def f_45_14.code : List Slot :=
  [.word 0x5283d5a3#32, .word 0xd294a6a6#32, .word 0x4a010063#32, .word 0xd28381e2#32, .word 0xf2a08886#32,
    .word 0x8a020022#32, .word 0x9ac32423#32, .word 0xf2d19206#32, .word 0xca020063#32, .word 0xf2e51486#32,
    .word 0xd2841724#32, .word 0xd2885962#32, .word 0xf2a76ca2#32, .word 0x912a9c25#32, .word 0x9b067c63#32,
    .word 0xf2c0af22#32, .word 0xf2e977c2#32, .word 0xaa0100a7#32, .word 0xca010063#32, .word 0xd280bae8#32,
    .word 0xca040063#32, .word 0xca0800e8#32, .word 0x9bc27c22#32, .word 0xb240010b#32, .word 0x8b031064#32,
    .word 0xd283c6aa#32, .word 0x52827ce6#32, .word 0x5281da29#32, .word 0x8b040464#32, .word 0x4a090009#32,
    .word 0x4a060006#32, .word 0xd34afc42#32, .word 0xd37be884#32, .word 0xa0900c6#32, .word 0xcb030084#32,
    .word 0x120008c6#32, .word 0x8a240024#32, .word 0xd281b0a9#32, .word 0x9acb094a#32, .word 0xd28115ab#32,
    .word 0x8b041483#32, .word 0x9b098442#32, .word 0x8a2100a9#32, .word 0x1b067c0c#32, .word 0xd378dc63#32,
    .word 0x52821fc5#32, .word 0xcb040063#32, .word 0xcb0a0042#32, .word 0xca090063#32, .word 0x4b0600a5#32,
    .word 0xd27d0863#32, .word 0xca0900e7#32, .word 0x9b0c7c42#32, .word 0xd2833064#32, .word 0x1ac020a0#32,
    .word 0xca0400e7#32, .word 0x9b0b7c63#32, .word 0x2a2003e4#32, .word 0x92407d05#32, .word 0x8b070087#32,
    .word 0xca020063#32, .word 0x8a020024#32, .word 0xeb02011f#32, .word 0xca0200a5#32, .word 0x8b422862#32,
    .word 0x5a8010c0#32, .word 0xca0200e2#32, .word 0xd354fc83#32, .word 0xca0200a2#32, .word 0xd282f1a4#32,
    .word 0x8b020002#32, .word 0x9ac12460#32, .word 0xca020000#32, .word 0xca040000#32, .word 0xd65f03c0#32]

def f_45_14.unit : Fn where
  code := f_45_14.code
  sig := ⟨[.w, .x], .x, 0, [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.w, .x], ⟨2, [(0, .low (.var .w 0)), (1, .full (.var .x 1))], .junk, 0, []⟩⟩]
  callees := []

def f_45_14 (w0 : BitVec 32) (x1 : BitVec 64) : BitVec 64 :=
  let v4 : BitVec 64 := x1 >>> (((0x1ead#32 ^^^ x1.setWidth 32).setWidth 64).toNat % 64)
  let v6 : BitVec 64 := x1 + 0xaa7#64
  let v8 : BitVec 64 := v6 ||| x1
  let v10 : BitVec 64 := (((v4 ^^^ (x1 &&& 0x1c0f#64)) * 0x28a48c900444a535#64) ^^^ x1) ^^^ 0x20b9#64
  let v11 : BitVec 64 := v8 ^^^ 0x5d7#64
  let v22 : BitVec 32 := ((w0 ^^^ 0x13e7#32) &&& (w0 ^^^ 0xed1#32)) &&& 7#32
  let v23 : BitVec 64 := x1 &&& (~~~(((v10 + ((v10 + (v10 <<< 4)) <<< 1)) <<< 5) - v10))
  let v27 : BitVec 64 := v6 &&& (~~~x1)
  let v31 : BitVec 64 := (x1 - ((umulh x1 (0x4bbe05793b6542cb#64) >>> 10) * 0xd85#64)) - (0x1e35#64 / (v11 ||| 1#64))
  let v36 : BitVec 64 := v31 * (w0 * v22).setWidth 64
  let v37 : BitVec 32 := (0x10fe#32 - v22) <<< (w0.toNat % 32)
  let v39 : BitVec 64 := (((((v23 + (v23 <<< 5)) <<< 8) - v23) ^^^ v27) ^^^ 0x38#64) * 0x8ad#64
  let v47 : BitVec 32 := if v11 != v36 then v22 else ~~~v37
  let v48 : BitVec 64 := ((~~~v37).setWidth 64 + ((v8 ^^^ v27) ^^^ 0x1983#64)) ^^^ ((v39 ^^^ v36) + (v36 >>> 10))
  let v51 : BitVec 64 := v47.setWidth 64 + (((v11 &&& 0xffffffff#64) ^^^ v36) ^^^ v48)
  let v54 : BitVec 64 := ((((x1 &&& v36) >>> 20) >>> (x1.toNat % 64)) ^^^ v51) ^^^ 0x178d#64
  v54

def f_45_14.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base f_45_14.code fun _ => 0

lift_check f_45_14

theorem f_45_14.correct (img : Mem) (base : BitVec 64) (hl : f_45_14.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (w0 : BitVec 32) (x1 : BitVec 64) (h0 : (gpr s 0).setWidth 32 = w0) (h1 : gpr s 1 = x1) :
    ∃ k t, runN k s = some t ∧ gpr t 0 = f_45_14 w0 x1 ∧ Post 0 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (f_45_14.meets hl) [.w w0, .x x1] hp rfl ⟨h0, h1, trivial⟩).1 _ rfl

def f_58_27.code : List Slot :=
  [.word 0x528204a4#32, .word 0x4a040004#32, .word 0xca010084#32, .word 0xd28245a2#32, .word 0x52824223#32,
    .word 0x8b020085#32, .word 0xb030022#32, .word 0x9ac12083#32, .word 0xeb0100bf#32, .word 0xaa012863#32,
    .word 0xcb030023#32, .word 0xd282afa6#32, .word 0x9a861026#32, .word 0x5284a345#32, .word 0x8b060063#32,
    .word 0x4a0100a5#32, .word 0xca040063#32, .word 0x2a050042#32, .word 0xd2897627#32, .word 0x52881d24#32,
    .word 0x8b030c65#32, .word 0xf2a5a1c7#32, .word 0x9ac22422#32, .word 0xf2d2ce07#32, .word 0x8b052463#32,
    .word 0xf2e0ff27#32, .word 0xca030042#32, .word 0x72a02384#32, .word 0x4a040004#32, .word 0x528281e8#32,
    .word 0xd2817726#32, .word 0x5284b145#32, .word 0x9b077c42#32, .word 0x9ba87c83#32, .word 0xca017842#32,
    .word 0x8a230023#32, .word 0x8b030464#32, .word 0x9b067c42#32, .word 0x8b040863#32, .word 0xd27cf463#32,
    .word 0xca010041#32, .word 0xca010061#32, .word 0x4a010000#32, .word 0x4a050000#32, .word 0xd65f03c0#32]

def f_58_27.unit : Fn where
  code := f_58_27.code
  sig := ⟨[.w, .x], .w, 0, [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.w, .x], ⟨2, [(0, .low (.var .w 0)), (1, .full (.var .x 1))], .junk, 0, []⟩⟩]
  callees := []

def f_58_27 (w0 : BitVec 32) (x1 : BitVec 64) : BitVec 32 :=
  let v3 : BitVec 64 := (w0 ^^^ 0x1025#32).setWidth 64 ^^^ x1
  let v9 : BitVec 64 := if (v3 + 0x122d#64) != x1 then x1 else 0x157d#64
  let v12 : BitVec 64 := ((x1 - ((v3 <<< (x1.toNat % 64)) ||| (x1 <<< 10))) + v9) ^^^ v3
  let v13 : BitVec 32 := (x1.setWidth 32 + 0x1211#32) ||| (0x251a#32 ^^^ x1.setWidth 32)
  let v17 : BitVec 64 := (x1 >>> ((v13.setWidth 64).toNat % 64)) ^^^ (v12 + ((v12 + (v12 <<< 3)) <<< 9))
  let v22 : BitVec 64 := x1 &&& (~~~((w0 ^^^ 0x11c40e9#32).setWidth 64 * 0x140f#64))
  let v26 : BitVec 64 := (v22 + ((v22 + (v22 <<< 1)) <<< 2)) ^^^ 0xfffffffffffffff3#64
  let v27 : BitVec 64 := (((v17 * 0x7f996702d0e4bb1#64) ^^^ (x1 <<< 30)) * 0xbb9#64) ^^^ x1
  (w0 ^^^ (v26 ^^^ v27).setWidth 32) ^^^ 0x258a#32

def f_58_27.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base f_58_27.code fun _ => 0

lift_check f_58_27

theorem f_58_27.correct (img : Mem) (base : BitVec 64) (hl : f_58_27.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (w0 : BitVec 32) (x1 : BitVec 64) (h0 : (gpr s 0).setWidth 32 = w0) (h1 : gpr s 1 = x1) :
    ∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = f_58_27 w0 x1 ∧ Post 0 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (f_58_27.meets hl) [.w w0, .x x1] hp rfl ⟨h0, h1, trivial⟩).1 _ rfl

