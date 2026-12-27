import A64Run

set_option autoImplicit false
set_option linter.unusedVariables false

open A64 A64Run

def f_1_3.code : List Slot :=
  [.word 0xd2926ca5#32, .word 0x2a0003e3#32, .word 0xf2b209e5#32, .word 0x2a0203e4#32, .word 0xf2d55da5#32,
    .word 0xca010084#32, .word 0xf2e16705#32, .word 0xca050063#32, .word 0xca040063#32, .word 0x9284b425#32,
    .word 0x91000467#32, .word 0xd2800084#32, .word 0xeb05007f#32, .word 0x540000c9#32, .word 0xd28000e5#32,
    .word 0x9ac50865#32, .word 0xd37df0a4#32, .word 0xcb050084#32, .word 0xcb040064#32, .word 0xca040063#32,
    .word 0xd298f7e4#32, .word 0xf2a930e4#32, .word 0x5281b546#32, .word 0xf2c8b5e4#32, .word 0x2a060006#32,
    .word 0xf2ec2f64#32, .word 0x1ac02045#32, .word 0x9b047c64#32, .word 0x1b067ca5#32, .word 0x9136fc86#32,
    .word 0xeb0100df#32, .word 0x540014e9#32, .word 0xcb070088#32, .word 0xab080026#32, .word 0x54001822#32,
    .word 0xd298f404#32, .word 0xf2b17c44#32, .word 0xf2c15d84#32, .word 0xf2fede04#32, .word 0x9b047c63#32,
    .word 0xeb07007f#32, .word 0x529e3584#32, .word 0x72b415c4#32, .word 0x7a4490a0#32, .word 0x54000389#32,
    .word 0xd283a804#32, .word 0x8a040024#32, .word 0xca030084#32, .word 0x4b4574a8#32, .word 0x72000908#32,
    .word 0x8b041083#32, .word 0x8b030483#32, .word 0x8b032063#32, .word 0x54000240#32, .word 0xd2814ae4#32,
    .word 0xca040024#32, .word 0xd281b9c9#32, .word 0x8a27002a#32, .word 0xcb040129#32, .word 0x52800006#32,
    .word 0xd503201f#32, .word 0xd503201f#32, .word 0xd503201f#32, .word 0xca0a0063#32, .word 0x110004c6#32,
    .word 0x8b030c64#32, .word 0x8b040463#32, .word 0x8b032463#32, .word 0xca090063#32, .word 0x6b06011f#32,
    .word 0x54ffff21#32, .word 0xaa0103e8#32, .word 0xd1210066#32, .word 0xd28ef129#32, .word 0xf2a17a69#32,
    .word 0xd28d6424#32, .word 0xca464463#32, .word 0xf2cf40c9#32, .word 0xf2eca209#32, .word 0xf2b73ac4#32,
    .word 0xf2c7e184#32, .word 0xd299f1eb#32, .word 0x9b097c63#32, .word 0xf2e981e4#32, .word 0xf2a514cb#32,
    .word 0x8a040024#32, .word 0xca030083#32, .word 0xf2d13dcb#32, .word 0x1ac52445#32, .word 0xf2e5fa2b#32,
    .word 0x528435c6#32, .word 0x4a0600a6#32, .word 0x11212049#32, .word 0x110114cc#32, .word 0x6b05019f#32,
    .word 0x9b0b7c63#32, .word 0x52816505#32, .word 0x4a050125#32, .word 0xd282f184#32, .word 0xd282546c#32,
    .word 0x9a8c1084#32, .word 0x6b0200bf#32, .word 0x7a499002#32, .word 0xd282546a#32, .word 0xca0a0060#32,
    .word 0x8b000c02#32, .word 0x8b020800#32, .word 0x8b001002#32, .word 0xaa0203e5#32, .word 0x54000b63#32,
    .word 0xd28897ea#32, .word 0x528003a3#32, .word 0xf2b41f2a#32, .word 0xa010063#32, .word 0xf2d0c00a#32,
    .word 0x8b0100a2#32, .word 0x52800440#32, .word 0xf2ecc14a#32, .word 0x2a000063#32, .word 0xca0a00aa#32,
    .word 0xeb01015f#32, .word 0xd284af60#32, .word 0x9ac32442#32, .word 0xca050042#32, .word 0x9ac12400#32,
    .word 0xda871000#32, .word 0xca000042#32, .word 0xd2848765#32, .word 0xd2983583#32, .word 0xd378dc20#32,
    .word 0xf2bbd9c3#32, .word 0xcb01000b#32, .word 0x9b057c42#32, .word 0xf2db7783#32, .word 0xf2ecadc3#32,
    .word 0x8b030163#32, .word 0xca020063#32, .word 0xd28435ec#32, .word 0x1b067c8a#32, .word 0x5283e6c5#32,
    .word 0xa0500c5#32, .word 0x9b0c7c63#32, .word 0x6b09015f#32, .word 0x540005c9#32, .word 0xd282786c#32,
    .word 0xd2849482#32, .word 0xd28447ea#32, .word 0xca020002#32, .word 0xaa0a000a#32, .word 0xf2b0d2ec#32,
    .word 0x8b0a0042#32, .word 0xf2dfa26c#32, .word 0xf2e32b6c#32, .word 0xd28009aa#32, .word 0x9b0c7c42#32,
    .word 0xca030042#32, .word 0xca0a0042#32, .word 0x92836263#32, .word 0xeb03001f#32, .word 0x54000268#32,
    .word 0x9ac12083#32, .word 0xca020063#32, .word 0xd2866162#32, .word 0xd297976c#32, .word 0xf2abe542#32,
    .word 0xf2abb3ec#32, .word 0xf2c74182#32, .word 0xf2ca496c#32, .word 0xf2e60262#32, .word 0xf2e10a2c#32,
    .word 0x9b027c63#32, .word 0xb240006a#32, .word 0x9aca0822#32, .word 0x9b0a8442#32, .word 0x8a0b0042#32,
    .word 0xca030042#32, .word 0x9b0c7c42#32, .word 0xd27c0442#32, .word 0xca070108#32, .word 0xd2825463#32,
    .word 0xca020108#32, .word 0x8b294069#32, .word 0x8b264086#32, .word 0x8b090108#32, .word 0x8b0800c6#32,
    .word 0xca060000#32, .word 0x8b254000#32, .word 0xca010000#32, .word 0xd65f03c0#32, .word 0xd2821642#32,
    .word 0x9b027c22#32, .word 0x91015442#32, .word 0xeb03005f#32, .word 0x54000402#32, .word 0xca408463#32,
    .word 0xd283e9e2#32, .word 0x9b027c62#32, .word 0x17ffffd8#32, .word 0xd2800008#32, .word 0x17ffff5c#32,
    .word 0x529076c5#32, .word 0xd284dc60#32, .word 0x72a02425#32, .word 0xaa0000e0#32, .word 0x5283c9a3#32,
    .word 0xca020000#32, .word 0xd2819ca2#32, .word 0xd370bc2c#32, .word 0x1b031523#32, .word 0x4b060145#32,
    .word 0x9b027c00#32, .word 0x72000863#32, .word 0x54000140#32, .word 0x9282f54a#32, .word 0x52800002#32,
    .word 0xcb014d4a#32, .word 0xd284ccab#32, .word 0xca000140#32, .word 0x11000442#32, .word 0x9b0b7c00#32,
    .word 0x6b02007f#32, .word 0x54ffff81#32, .word 0xca000180#32, .word 0x8b254005#32, .word 0x17ffff8e#32,
    .word 0xca030000#32, .word 0xd65f03c0#32, .word 0xcb010083#32, .word 0x17ffff44#32]

def f_1_3.unit : Fn where
  code := f_1_3.code
  sig := ⟨[.w, .x, .w], .x, 0, [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.w, .x, .w], ⟨3, [(0, .low (.var .w 0)), (1, .full (.var .x 1)), (2, .low (.var .w 2))], .junk, 0, []⟩⟩,
    ⟨19, [.w, .x, .w, .x, .x, .x], ⟨6, [(0, .low (.var .w 0)), (1, .full (.var .x 1)), (2, .low (.var .w 2)), (3, .full (.var .x 3)), (4, .full (.var .x 4)), (5, .junk), (7, .full (.var .x 5))], .junk, 0, []⟩⟩,
    ⟨40, [.w, .x, .w, .x, .w, .x, .x], ⟨7, [(0, .low (.var .w 0)), (1, .full (.var .x 1)), (2, .low (.var .w 2)), (3, .full (.var .x 3)), (4, .junk), (5, .full (.var .w 4)), (6, .junk), (7, .full (.var .x 5)), (8, .full (.var .x 6))], .junk, 0, []⟩⟩,
    ⟨63, [.w, .x, .w, .x, .w, .w, .x, .w, .x, .x], ⟨10, [(0, .low (.var .w 0)), (1, .full (.var .x 1)), (2, .low (.var .w 2)), (3, .full (.var .x 3)), (4, .junk), (5, .full (.var .w 4)), (6, .full (.var .w 5)), (7, .full (.var .x 6)), (8, .full (.var .w 7)), (9, .full (.var .x 8)), (10, .full (.var .x 9))], .junk, 0, []⟩⟩,
    ⟨72, [.w, .x, .w, .x, .w, .x, .x], ⟨7, [(0, .low (.var .w 0)), (1, .full (.var .x 1)), (2, .low (.var .w 2)), (3, .full (.var .x 3)), (4, .junk), (5, .full (.var .w 4)), (6, .junk), (7, .full (.var .x 5)), (8, .full (.var .x 6)), (9, .junk), (10, .junk)], .junk, 0, []⟩⟩,
    ⟨110, [.x, .x, .x, .w, .x, .x, .w], ⟨7, [(0, .junk), (1, .full (.var .x 0)), (2, .junk), (3, .junk), (4, .full (.var .x 1)), (5, .full (.var .x 2)), (6, .full (.var .w 3)), (7, .full (.var .x 4)), (8, .full (.var .x 5)), (9, .full (.var .w 6)), (10, .junk), (11, .junk), (12, .junk)], .junk, 0, []⟩⟩,
    ⟨157, [.x, .x, .x, .x, .w, .w, .x, .x, .w, .x], ⟨10, [(0, .full (.var .x 0)), (1, .full (.var .x 1)), (2, .full (.var .x 2)), (3, .junk), (4, .full (.var .x 3)), (5, .full (.var .w 4)), (6, .full (.var .w 5)), (7, .full (.var .x 6)), (8, .full (.var .x 7)), (9, .full (.var .w 8)), (10, .junk), (11, .full (.var .x 9)), (12, .junk)], .junk, 0, []⟩⟩,
    ⟨178, [.x, .x, .x, .x, .w, .w, .x, .x, .w], ⟨9, [(0, .full (.var .x 0)), (1, .full (.var .x 1)), (2, .full (.var .x 2)), (3, .junk), (4, .full (.var .x 3)), (5, .full (.var .w 4)), (6, .full (.var .w 5)), (7, .full (.var .x 6)), (8, .full (.var .x 7)), (9, .full (.var .w 8)), (10, .junk), (11, .junk), (12, .junk)], .junk, 0, []⟩⟩,
    ⟨217, [.x, .x, .w, .w, .x, .w, .w, .x, .x, .w, .x, .x], ⟨12, [(0, .full (.var .x 0)), (1, .full (.var .x 1)), (2, .full (.var .w 2)), (3, .full (.var .w 3)), (4, .full (.var .x 4)), (5, .full (.var .w 5)), (6, .full (.var .w 6)), (7, .full (.var .x 7)), (8, .full (.var .x 8)), (9, .full (.var .w 9)), (10, .full (.var .x 10)), (11, .full (.lit 9829)), (12, .full (.var .x 11))], .junk, 0, []⟩⟩]
  callees := []

def f_1_3.L2c8 (x0 : BitVec 64) (x1 : BitVec 64) (x2 : BitVec 64) (x4 : BitVec 64) (w5 : BitVec 32) (w6 : BitVec 32) (x7 : BitVec 64) (x8 : BitVec 64) (w9 : BitVec 32) : Option (BitVec 64) :=
  let v14 : BitVec 64 := (x4 + w6.setWidth 64) + (((x8 ^^^ x7) ^^^ x2) + (0x12a3#64 + w9.setWidth 64))
  some (((x0 ^^^ v14) + w5.setWidth 64) ^^^ x1)

def f_1_3.L274 (x0 : BitVec 64) (x1 : BitVec 64) (x2 : BitVec 64) (x4 : BitVec 64) (w5 : BitVec 32) (w6 : BitVec 32) (x7 : BitVec 64) (x8 : BitVec 64) (w9 : BitVec 32) (x11 : BitVec 64) : Option (BitVec 64) :=
  if (0xffffffffffffe4ec#64).ult x0 then
    f_1_3.L2c8 x0 x1 x2 x4 w5 w6 x7 x8 w9
  else
    let v12 : BitVec 64 := ((x4 <<< (x1.toNat % 64)) ^^^ x2) * 0x30133a0c5f2a330b#64
    let v13 : BitVec 64 := v12 ||| 1#64
    let v18 : BitVec 64 := (((x1 - ((x1 / v13) * v13)) &&& x11) ^^^ v12) * 0x851524b5d9fbcbb#64
    f_1_3.L2c8 x0 x1 (v18 ^^^ 0x30#64) x4 w5 w6 x7 x8 w9

def f_1_3.L1b8 (x1 : BitVec 64) (x4 : BitVec 64) (x5 : BitVec 64) (w6 : BitVec 32) (x7 : BitVec 64) (x8 : BitVec 64) (w9 : BitVec 32) : Option (BitVec 64) :=
  let v11 : BitVec 64 := (x5 + x1) >>> ((((0x1d#32 &&& x1.setWidth 32) ||| 0x22#32).setWidth 64).toNat % 64)
  let v14 : BitVec 64 := if (x5 ^^^ 0x660a8600a0f944bf#64) != x1 then 0x257b#64 >>> (x1.toNat % 64) else ~~~x7
  let v16 : BitVec 64 := x1 <<< 8
  let v17 : BitVec 64 := v16 - x1
  let v20 : BitVec 64 := (v17 + 0x656edbbcdecec1ac#64) ^^^ (((v11 ^^^ x5) ^^^ v14) * 0x243b#64)
  let v22 : BitVec 32 := w6 &&& 0x1f36#32
  let v23 : BitVec 64 := v20 * 0x21af#64
  if (x4.setWidth 32 * w6).ule w9 then
    if v23.ule ((x1 * 0x10b2#64) + 0x55#64) then
      some (v16 ^^^ v23)
    else
      f_1_3.L274 v16 x1 ((v23 ^^^ (v16 >>> 33)) * 0x1f4f#64) x4 v22 w6 x7 x8 w9 v17
  else
    let v27 : BitVec 64 := ((v16 ^^^ 0x24a4#64) + (v16 ||| 0x223f#64)) * 0x195bfd13869713c3#64
    f_1_3.L274 v16 x1 ((v27 ^^^ v23) ^^^ 0x4d#64) x4 v22 w6 x7 x8 w9 v17

def f_1_3.L364 (x0 : BitVec 64) (x1 : BitVec 64) (w2 : BitVec 32) (w3 : BitVec 32) (x4 : BitVec 64) (w5 : BitVec 32) (w6 : BitVec 32) (x7 : BitVec 64) (x8 : BitVec 64) (w9 : BitVec 32) (x10 : BitVec 64) (x12 : BitVec 64) : Option (BitVec 64) :=
  let v13 : BitVec 32 := w2 + 1#32
  let v14 : BitVec 64 := (x10 ^^^ x0) * 0x2665#64
  if w3 != v13 then
    f_1_3.L364 v14 x1 v13 w3 x4 w5 w6 x7 x8 w9 x10 x12
  else
    f_1_3.L1b8 x1 x4 ((x12 ^^^ v14) + w5.setWidth 64) w6 x7 x8 w9
partial_fixpoint

def f_1_3.L120 (w0 : BitVec 32) (x1 : BitVec 64) (w2 : BitVec 32) (x3 : BitVec 64) (w5 : BitVec 32) (x7 : BitVec 64) (x8 : BitVec 64) : Option (BitVec 64) :=
  let v11 : BitVec 64 := (x1 &&& 0x4c0f3f0cb9d66b21#64) ^^^ ((x3 ^^^ ((x3 - 0x840#64) >>> 17)) * 0x65107a060bd37789#64)
  let v12 : BitVec 32 := w2 >>> (w5.toNat % 32)
  let v13 : BitVec 32 := v12 ^^^ 0x21ae#32
  let v14 : BitVec 32 := w2 + 0x848#32
  let v18 : BitVec 64 := if (v13 + 0x45#32) != v12 then 0x178c#64 else 0x12a3#64
  let v19 : BitVec 64 := (v11 * 0x2fd189ee28a6cf8f#64) ^^^ 0x12a3#64
  let v21 : BitVec 64 := v19 + ((v19 + (v19 <<< 3)) <<< 2)
  let v22 : BitVec 64 := v21 + (v21 <<< 4)
  if ((v14 ^^^ 0xb28#32).ule w2) && (w0.ult v14) then
    let v25 : BitVec 64 := x1 <<< 16
    let v27 : BitVec 32 := 0x12a3#32 - v13
    let v28 : BitVec 64 := ((x7 ||| 0x26e3#64) ^^^ v22) * 0xce5#64
    let v29 : BitVec 32 := (0x12183b6#32 + (v14 * 0x1e4d#32)) &&& 7#32
    if v29 == 0#32 then
      f_1_3.L1b8 x1 v18 ((v25 ^^^ v28) + v27.setWidth 64) v13 x7 x8 v14
    else
      f_1_3.L364 v28 x1 (0#32) v29 v18 v27 v13 x7 x8 v14 (0xffffffffffffe855#64 - (x1 <<< 19)) v25
  else
    f_1_3.L1b8 x1 v18 v22 v13 x7 x8 v14

def f_1_3.Lfc (w0 : BitVec 32) (x1 : BitVec 64) (w2 : BitVec 32) (x3 : BitVec 64) (w5 : BitVec 32) (w6 : BitVec 32) (x7 : BitVec 64) (w8 : BitVec 32) (x9 : BitVec 64) (x10 : BitVec 64) : Option (BitVec 64) :=
  let v10 : BitVec 64 := x3 ^^^ x10
  let v11 : BitVec 32 := w6 + 1#32
  let v13 : BitVec 64 := v10 + ((v10 + (v10 <<< 3)) <<< 1)
  let v15 : BitVec 64 := (v13 + (v13 <<< 9)) ^^^ x9
  if w8 != v11 then
    f_1_3.Lfc w0 x1 w2 v15 w5 v11 x7 w8 x9 x10
  else
    f_1_3.L120 w0 x1 w2 v15 w5 x7 x1
partial_fixpoint

def f_1_3.La0 (w0 : BitVec 32) (x1 : BitVec 64) (w2 : BitVec 32) (x3 : BitVec 64) (w5 : BitVec 32) (x7 : BitVec 64) (x8 : BitVec 64) : Option (BitVec 64) :=
  if (x7.ult x3) || (w5.ule (0xa0aef1ac#32)) then
    f_1_3.L120 w0 x1 w2 x3 w5 x7 x8
  else
    let v8 : BitVec 64 := (x1 &&& 0x1d40#64) ^^^ x3
    let v10 : BitVec 32 := (w5 - (w5 >>> 29)) &&& 7#32
    let v12 : BitVec 64 := v8 + ((v8 + (v8 <<< 4)) <<< 1)
    let v13 : BitVec 64 := v12 + (v12 <<< 8)
    if v10 == 0#32 then
      f_1_3.L120 w0 x1 w2 v13 w5 x7 x1
    else
      f_1_3.Lfc w0 x1 w2 v13 w5 (0#32) x7 v10 (0xdce#64 - (x1 ^^^ 0xa57#64)) (x1 &&& (~~~x7))

def f_1_3.L4c (w0 : BitVec 32) (x1 : BitVec 64) (w2 : BitVec 32) (x3 : BitVec 64) (x4 : BitVec 64) (x7 : BitVec 64) : Option (BitVec 64) :=
  let v6 : BitVec 64 := x3 ^^^ x4
  let v9 : BitVec 64 := v6 * 0x617b45af4987c7bf#64
  let v10 : BitVec 32 := (w2 <<< (w0.toNat % 32)) * (w0 ||| 0xdaa#32)
  if (v9 + 0xdbf#64).ule x1 then
    f_1_3.La0 w0 x1 w2 (v6 * 0xf6f00aec8be2c7a0#64) v10 x7 (0#64)
  else
    let v12 : BitVec 64 := v9 - x7
    if BitVec.uaddOverflow x1 v12 then
      f_1_3.La0 w0 x1 w2 (v9 - x1) v10 x7 v12
    else
      f_1_3.La0 w0 x1 w2 (v6 * 0xf6f00aec8be2c7a0#64) v10 x7 v12

def f_1_3 (w0 : BitVec 32) (x1 : BitVec 64) (w2 : BitVec 32) : Option (BitVec 64) :=
  let v5 : BitVec 64 := (w0.setWidth 64 ^^^ 0xb38aaed904f9365#64) ^^^ (w2.setWidth 64 ^^^ x1)
  let v6 : BitVec 64 := v5 + 1#64
  if v5.ule (0xffffffffffffda5e#64) then
    f_1_3.L4c w0 x1 w2 v5 (4#64) v6
  else
    let v7 : BitVec 64 := v5 / 7#64
    f_1_3.L4c w0 x1 w2 v5 (v5 - ((v7 <<< 3) - v7)) v6

def f_1_3.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base f_1_3.code fun _ => 0

lift_check f_1_3

theorem f_1_3.correct (img : Mem) (base : BitVec 64) (hl : f_1_3.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (w0 : BitVec 32) (x1 : BitVec 64) (w2 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = w0) (h1 : gpr s 1 = x1) (h2 : (gpr s 2).setWidth 32 = w2) :
    (∀ r, f_1_3 w0 x1 w2 = some r → ∃ k t, runN k s = some t ∧ gpr t 0 = r ∧ Post 0 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    (f_1_3 w0 x1 w2 = none → ∀ k, (runN k s).isSome = true) := by
  have h := correct_of (f_1_3.meets hl) [.w w0, .x x1, .w w2] hp rfl ⟨h0, h1, h2, trivial⟩
  kernel_exact And.intro h.1 (h.2 rfl)

def f_4_19.code : List Slot :=
  [.word 0xa9be7bfd#32, .word 0x53187c02#32, .word 0x1100a842#32, .word 0x910003fd#32, .word 0x12000842#32,
    .word 0xa90153f3#32, .word 0x2a0003f4#32, .word 0x6b02001f#32, .word 0x54000462#32, .word 0xd28aeaa4#32,
    .word 0xd292cf61#32, .word 0xf2aed344#32, .word 0xf2bd26e1#32, .word 0xf2dccaa4#32, .word 0x52830d73#32,
    .word 0xd297e323#32, .word 0xf2d19ac1#32, .word 0xf2e9a0e4#32, .word 0x72b464d3#32, .word 0xf2a00ce3#32,
    .word 0xf2e67be1#32, .word 0x2a1303f3#32, .word 0x2a0203e0#32, .word 0xca010273#32, .word 0x91190a73#32,
    .word 0xca040273#32, .word 0x8b53dc73#32, .word 0xca010273#32, .word 0x8b131a73#32, .word 0xaa1303e1#32,
    .call 0, .word 0x5280c2e2#32, .word 0xa130042#32, .word 0xeb13001f#32, .word 0xd2806b21#32,
    .word 0x9a818261#32, .word 0x1b137c42#32, .word 0x9ac22021#32, .word 0xca130021#32, .word 0x4a010280#32,
    .word 0xa94153f3#32, .word 0xa8c27bfd#32, .word 0xd65f03c0#32, .word 0xd29b4664#32, .word 0xd293a701#32,
    .word 0xf2af8bc4#32, .word 0xf2a33e41#32, .word 0xf2cd5a04#32, .word 0x5284b5d3#32, .word 0xd297dae3#32,
    .word 0xf2cd7f01#32, .word 0xf2f43ac4#32, .word 0x72be2733#32, .word 0xf2a00ce3#32, .word 0xf2e67be1#32,
    .word 0x17ffffde#32]

def f_4_19.unit : Fn where
  code := f_4_19.code
  sig := ⟨[.w], .w, 32, [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.w], ⟨1, [(0, .low (.var .w 0))], .junk, 32, []⟩⟩,
    ⟨21, [.x, .w, .w, .x, .w, .w], ⟨6, [(0, .junk), (1, .full (.var .x 0)), (2, .full (.var .w 1)), (3, .full (.var .w 2)), (4, .full (.var .x 3)), (19, .full (.var .w 4)), (20, .full (.var .w 5)), (29, .junk)], .junk, 0, [⟨24, .x, .init 20⟩, ⟨16, .x, .init 19⟩, ⟨8, .x, .init 30⟩, ⟨0, .x, .init 29⟩]⟩⟩]
  callees := [⟨f_1_3.unit.sig, false⟩]

def f_4_19.L54 (x1 : BitVec 64) (w2 : BitVec 32) (w3 : BitVec 32) (x4 : BitVec 64) (w19 : BitVec 32) (w20 : BitVec 32) : Option (BitVec 32) :=
  let v9 : BitVec 64 := w3.setWidth 64 + ((((w19.setWidth 64 ^^^ x1) + 0x642#64) ^^^ x4) >>> 55)
  let v10 : BitVec 64 := v9 ^^^ x1
  let v11 : BitVec 64 := v10 + (v10 <<< 6)
  f_1_3 w2 v11 w2 >>= fun (v12 : BitVec 64) =>
  let v14 : BitVec 64 := if v11.ult v12 then v11 else 0x359#64
  let v16 : BitVec 64 := v14 <<< ((((0x617#32 &&& v11.setWidth 32) * v11.setWidth 32).setWidth 64).toNat % 64)
  some (w20 ^^^ (v16 ^^^ v11).setWidth 32)

def f_4_19 (w0 : BitVec 32) : Option (BitVec 32) :=
  let v3 : BitVec 32 := ((w0 >>> 24) + 0x2a#32) &&& 7#32
  if v3.ule w0 then
    f_4_19.L54 (0x33df6bf819f29d38#64) v3 (0x67bed7#32) (0xa1d66ad07c5eda33#64) (0xf13925ae#32) w0
  else
    f_4_19.L54 (0x33df8cd6e937967b#64) v3 (0x67bf19#32) (0x4d07e655769a5755#64) (0xa326186b#32) w0

def f_4_19.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  ∃ c0 : BitVec 64, Placed img base f_4_19.code (fun k => [c0].getD k 0) ∧
    f_1_3.Loaded img c0

lift_check f_4_19 f_1_3

theorem f_4_19.correct (img : Mem) (base : BitVec 64) (hl : f_4_19.Loaded img base) (s : State)
    (hp : Pre img base 32 s) (w0 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = w0) :
    (∀ r, f_4_19 w0 = some r → ∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = r ∧ Post 32 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    (f_4_19 w0 = none → ∀ k, (runN k s).isSome = true) := by
  have h := correct_of (f_4_19.meets hl) [.w w0] hp rfl ⟨h0, trivial⟩
  kernel_exact And.intro h.1 (h.2 rfl)

def f_13_6.code : List Slot :=
  [.word 0x72000801#32, .word 0x54000100#32, .word 0x9ba07c20#32, .word 0xd28c87a1#32, .word 0xf2b962c1#32,
    .word 0xf2d5eca1#32, .word 0xf2e113c1#32, .word 0xca010000#32, .word 0xd65f03c0#32, .word 0xd28c87a0#32,
    .word 0xf2b962c0#32, .word 0xf2d5eca0#32, .word 0xf2e113c0#32, .word 0xd65f03c0#32]

def f_13_6.unit : Fn where
  code := f_13_6.code
  sig := ⟨[.w], .x, 0, [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.w], ⟨1, [(0, .low (.var .w 0))], .junk, 0, []⟩⟩]
  callees := []

def f_13_6 (w0 : BitVec 32) : BitVec 64 :=
  let v1 : BitVec 32 := w0 &&& 7#32
  if v1 == 0#32 then
    0x89eaf65cb16643d#64
  else
    (v1.setWidth 64 * w0.setWidth 64) ^^^ 0x89eaf65cb16643d#64

def f_13_6.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base f_13_6.code fun _ => 0

lift_check f_13_6

theorem f_13_6.correct (img : Mem) (base : BitVec 64) (hl : f_13_6.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (w0 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = w0) :
    ∃ k t, runN k s = some t ∧ gpr t 0 = f_13_6 w0 ∧ Post 0 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (f_13_6.meets hl) [.w w0] hp rfl ⟨h0, trivial⟩).1 _ rfl

def f_13_20.code : List Slot :=
  [.word 0xd2956b63#32, .word 0xd283f442#32, .word 0xf2ba6f63#32, .word 0x9ac02442#32, .word 0xf2dfd2a3#32,
    .word 0x12830624#32, .word 0xf2e04c23#32, .word 0xca030042#32, .word 0xb040023#32, .word 0x8b020c42#32,
    .word 0x72000863#32, .word 0x8b022842#32, .word 0x54000160#32, .word 0x52800004#32, .word 0xd28393a5#32,
    .word 0x8b0244a1#32, .word 0x11000484#32, .word 0xca020021#32, .word 0x8b010c21#32, .word 0xd37be822#32,
    .word 0xcb010042#32, .word 0x6b04007f#32, .word 0x54ffff21#32, .word 0xd297cea6#32, .word 0x8b020005#32,
    .word 0xf2b92226#32, .word 0xca0200a5#32, .word 0xf2c71da6#32, .word 0xd29398e1#32, .word 0xf2edb586#32,
    .word 0xf2a812a1#32, .word 0xf2dde1c1#32, .word 0xd2809944#32, .word 0x9b067ca5#32, .word 0x8a040004#32,
    .word 0xf2e02381#32, .word 0xca010084#32, .word 0x52806d41#32, .word 0x4a010061#32, .word 0x912e20a3#32,
    .word 0x4b0103e1#32, .word 0xca050065#32, .word 0xd283f443#32, .word 0xd2820d42#32, .word 0x8b030021#32,
    .word 0xaa020002#32, .word 0x92809943#32, .word 0x8a030003#32, .word 0x8b0508a0#32, .word 0xca030021#32,
    .word 0x8b0018a0#32, .word 0x8b000c00#32, .word 0xcb020003#32, .word 0xca000063#32, .word 0x8b030862#32,
    .word 0x8b020842#32, .word 0xd378dc42#32, .word 0xcb030042#32, .word 0xd343fc42#32, .word 0x9b027c80#32,
    .word 0xca000020#32, .word 0xd65f03c0#32]

def f_13_20.unit : Fn where
  code := f_13_20.code
  sig := ⟨[.x, .w], .x, 0, [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x, .w], ⟨2, [(0, .full (.var .x 0)), (1, .low (.var .w 1))], .junk, 0, []⟩⟩,
    ⟨15, [.x, .x, .w, .w], ⟨4, [(0, .full (.var .x 0)), (1, .junk), (2, .full (.var .x 1)), (3, .full (.var .w 2)), (4, .full (.var .w 3)), (5, .full (.lit 7325))], .junk, 0, []⟩⟩,
    ⟨23, [.x, .x, .w], ⟨3, [(0, .full (.var .x 0)), (1, .junk), (2, .full (.var .x 1)), (3, .full (.var .w 2)), (4, .junk), (5, .junk)], .junk, 0, []⟩⟩]
  callees := []

def f_13_20.L5c (x0 : BitVec 64) (x2 : BitVec 64) (w3 : BitVec 32) : Option (BitVec 64) :=
  let v5 : BitVec 64 := ((x0 + x2) ^^^ x2) * 0x6dac38edc911be75#64
  let v11 : BitVec 64 := (v5 + 0xb88#64) ^^^ v5
  let v16 : BitVec 64 := ((0#32 - (w3 ^^^ 0x36a#32)).setWidth 64 + 0x1fa2#64) ^^^ (x0 &&& 0xfffffffffffffb35#64)
  let v17 : BitVec 64 := v11 + ((v11 + (v11 <<< 2)) <<< 6)
  let v18 : BitVec 64 := v17 + (v17 <<< 3)
  let v20 : BitVec 64 := (v18 - (x0 ||| 0x106a#64)) ^^^ v18
  let v21 : BitVec 64 := v20 + (v20 <<< 2)
  let v26 : BitVec 64 := ((x0 &&& 0x4ca#64) ^^^ 0x11cef0e40959cc7#64) * ((((v21 + (v21 <<< 2)) <<< 8) - v20) >>> 3)
  some (v16 ^^^ v26)

def f_13_20.L3c (x0 : BitVec 64) (x2 : BitVec 64) (w3 : BitVec 32) (w4 : BitVec 32) : Option (BitVec 64) :=
  let v5 : BitVec 32 := w4 + 1#32
  let v6 : BitVec 64 := (0x1c9d#64 + (x2 <<< 17)) ^^^ x2
  let v7 : BitVec 64 := v6 + (v6 <<< 3)
  let v9 : BitVec 64 := (v7 <<< 5) - v7
  if w3 != v5 then
    f_13_20.L3c x0 v9 w3 v5
  else
    f_13_20.L5c x0 v9 w3
partial_fixpoint

def f_13_20 (x0 : BitVec 64) (w1 : BitVec 32) : Option (BitVec 64) :=
  let v3 : BitVec 64 := (0x1fa2#64 >>> (x0.toNat % 64)) ^^^ 0x261fe95d37bab5b#64
  let v5 : BitVec 64 := v3 + (v3 <<< 3)
  let v6 : BitVec 32 := (w1 + 0xffffe7ce#32) &&& 7#32
  let v7 : BitVec 64 := v5 + (v5 <<< 10)
  if v6 == 0#32 then
    f_13_20.L5c x0 v7 v6
  else
    f_13_20.L3c x0 v7 v6 (0#32)

def f_13_20.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base f_13_20.code fun _ => 0

lift_check f_13_20

theorem f_13_20.correct (img : Mem) (base : BitVec 64) (hl : f_13_20.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (x0 : BitVec 64) (w1 : BitVec 32) (h0 : gpr s 0 = x0) (h1 : (gpr s 1).setWidth 32 = w1) :
    (∀ r, f_13_20 x0 w1 = some r → ∃ k t, runN k s = some t ∧ gpr t 0 = r ∧ Post 0 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    (f_13_20 x0 w1 = none → ∀ k, (runN k s).isSome = true) := by
  have h := correct_of (f_13_20.meets hl) [.x x0, .w w1] hp rfl ⟨h0, h1, trivial⟩
  kernel_exact And.intro h.1 (h.2 rfl)

def f_13_54.code : List Slot :=
  [.word 0x5289d2e1#32, .word 0x5282dde4#32, .word 0x72a00161#32, .word 0x5280f543#32, .word 0x4a404c22#32,
    .word 0x4a030003#32, .word 0x2a010063#32, .word 0xd28396e8#32, .word 0x92808ac1#32, .word 0xd283dea7#32,
    .word 0x9ba47c42#32, .word 0xd2800586#32, .word 0xd2836ba5#32, .word 0xd289d2e0#32, .word 0xca030042#32,
    .word 0xf2a00160#32, .word 0xca032400#32, .word 0xd2838144#32, .word 0x9b087c42#32, .word 0xcb020021#32,
    .word 0xca020021#32, .word 0x9b077c21#32, .word 0xca032421#32, .word 0xca060021#32, .word 0x9b057c21#32,
    .word 0xca030021#32, .word 0xca010000#32, .word 0x91017400#32, .word 0xca040000#32, .word 0xd65f03c0#32]

def f_13_54.unit : Fn where
  code := f_13_54.code
  sig := ⟨[.w], .x, 0, [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.w], ⟨1, [(0, .low (.var .w 0))], .junk, 0, []⟩⟩]
  callees := []

def f_13_54 (w0 : BitVec 32) : BitVec 64 :=
  let v3 : BitVec 32 := (w0 ^^^ 0x7aa#32) ||| 0xb4e97#32
  let v5 : BitVec 64 := ((0xb4e97#32 ^^^ (w0 >>> 19)).setWidth 64 * 0x16ef#64) ^^^ v3.setWidth 64
  let v7 : BitVec 64 := v5 * 0x1cb7#64
  let v11 : BitVec 64 := (((0xfffffffffffffba9#64 - v7) ^^^ v7) * 0x1ef5#64) ^^^ (v3.setWidth 64 <<< 9)
  let v15 : BitVec 64 := (0xb4e97#64 ^^^ (v3.setWidth 64 <<< 9)) ^^^ (((v11 ^^^ 0x2c#64) * 0x1b5d#64) ^^^ v3.setWidth 64)
  (v15 + 0x5d#64) ^^^ 0x1c0a#64

def f_13_54.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base f_13_54.code fun _ => 0

lift_check f_13_54

theorem f_13_54.correct (img : Mem) (base : BitVec 64) (hl : f_13_54.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (w0 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = w0) :
    ∃ k t, runN k s = some t ∧ gpr t 0 = f_13_54 w0 ∧ Post 0 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (f_13_54.meets hl) [.w w0] hp rfl ⟨h0, trivial⟩).1 _ rfl

def f_30_46.code : List Slot :=
  [.word 0xa9be7bfd#32, .word 0x528000a1#32, .word 0x910003fd#32, .word 0xa90153f3#32, .word 0xaa0203f3#32,
    .word 0xb2400273#32, .word 0xaa0003f4#32, .call 0, .word 0x9ad30800#32, .word 0xeb14001f#32,
    .word 0x540000e2#32, .word 0x528000a0#32, .call 1, .word 0x52821500#32, .word 0xa94153f3#32,
    .word 0xa8c27bfd#32, .word 0xd65f03c0#32, .word 0x128183a0#32, .call 2, .word 0x528000a0#32, .call 1,
    .word 0x52821500#32, .word 0xa94153f3#32, .word 0xa8c27bfd#32, .word 0xd65f03c0#32]

def f_30_46.unit : Fn where
  code := f_30_46.code
  sig := ⟨[.x, .x, .x], .w, 32, [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x, .x, .x], ⟨3, [(0, .full (.var .x 0)), (1, .full (.var .x 1)), (2, .full (.var .x 2))], .junk, 32, []⟩⟩]
  callees := [⟨f_13_20.unit.sig, false⟩, ⟨f_13_54.unit.sig, true⟩, ⟨f_13_6.unit.sig, true⟩]

def f_30_46 (x0 : BitVec 64) (x1 : BitVec 64) (x2 : BitVec 64) : Option (BitVec 32) :=
  f_13_20 x0 (5#32) >>= fun (v4 : BitVec 64) =>
  if x0.ule (v4 / (x2 ||| 1#64)) then
    some (0x10a8#32)
  else
    some (0x10a8#32)

def f_30_46.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  ∃ c0 c1 c2 : BitVec 64, Placed img base f_30_46.code (fun k => [c0, c1, c2].getD k 0) ∧
    f_13_20.Loaded img c0 ∧ f_13_54.Loaded img c1 ∧ f_13_6.Loaded img c2

lift_check f_30_46 f_13_20 f_13_54 f_13_6

theorem f_30_46.correct (img : Mem) (base : BitVec 64) (hl : f_30_46.Loaded img base) (s : State)
    (hp : Pre img base 32 s) (x0 : BitVec 64) (x1 : BitVec 64) (x2 : BitVec 64) (h0 : gpr s 0 = x0) (h1 : gpr s 1 = x1) (h2 : gpr s 2 = x2) :
    (∀ r, f_30_46 x0 x1 x2 = some r → ∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = r ∧ Post 32 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    (f_30_46 x0 x1 x2 = none → ∀ k, (runN k s).isSome = true) := by
  have h := correct_of (f_30_46.meets hl) [.x x0, .x x1, .x x2] hp rfl ⟨h0, h1, h2, trivial⟩
  kernel_exact And.intro h.1 (h.2 rfl)

