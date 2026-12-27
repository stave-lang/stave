import A64Run

set_option autoImplicit false
set_option linter.unusedVariables false

open A64 A64Run

def f_0_40.code : List Slot :=
  [.word 0x2a0203e5#32, .word 0xd2817f23#32, .word 0xca0100a4#32, .word 0xca030003#32, .word 0xca040063#32,
    .word 0x92832d66#32, .word 0xd2978004#32, .word 0x8b0600a8#32, .word 0xca430463#32, .word 0xf2b957e4#32,
    .word 0xf2c31d44#32, .word 0xd2821d29#32, .word 0x8b030465#32, .word 0xf2f25724#32, .word 0x8a012884#32,
    .word 0x53185c27#32, .word 0x8b050ca5#32, .word 0x8b051c65#32, .word 0xca050084#32, .word 0x9b097c84#32,
    .word 0xf100fc9f#32, .word 0x540009c9#32, .word 0xd283b523#32, .word 0xca002084#32, .word 0xf2a0a483#32,
    .word 0xf2d4e503#32, .word 0xf2e5e5a3#32, .word 0x9b037c83#32, .word 0xeb08001f#32, .word 0x54000ba8#32,
    .word 0x91033824#32, .word 0xeb00009f#32, .word 0x54000200#32, .word 0x529ed3a4#32, .word 0x12820fa5#32,
    .word 0x72a27844#32, .word 0xb0400e4#32, .word 0x6b0500ff#32, .word 0x54000989#32, .word 0xd2832b25#32,
    .word 0xca050063#32, .word 0xd282eaa5#32, .word 0x9b057c63#32, .word 0xeb03001f#32, .word 0x540007e0#32,
    .word 0xd2825d25#32, .word 0xca050063#32, .word 0x8b244063#32, .word 0xd29d25e4#32, .word 0x5283b6e8#32,
    .word 0xf2bc27c4#32, .word 0x4a031d08#32, .word 0xf2d3a924#32, .word 0x5283fde6#32, .word 0xf2e5fb24#32,
    .word 0x8b040004#32, .word 0x8a036883#32, .word 0x9ba67d08#32, .word 0xd29e4529#32, .word 0x52814485#32,
    .word 0xf2b7f569#32, .word 0x4a0500e5#32, .word 0x9b032026#32, .word 0x5281f34a#32, .word 0xf2c8baa9#32,
    .word 0x9b037c04#32, .word 0x911d80c6#32, .word 0xf2e7a7c9#32, .word 0xca0800c6#32, .word 0x528dcfe8#32,
    .word 0x1b0a7ca5#32, .word 0x72afbaa8#32, .word 0x5282aa20#32, .word 0x2a000040#32, .word 0x9b097cc6#32,
    .word 0x2a080042#32, .word 0x52930368#32, .word 0x1ac020a5#32, .word 0x72aa9f28#32, .word 0x4a080042#32,
    .word 0x910208c8#32, .word 0x4b0500e9#32, .word 0xca063d08#32, .word 0x1b057ce7#32, .word 0xb2400108#32,
    .word 0xaa2403e4#32, .word 0x4a0900e7#32, .word 0xd2823c60#32, .word 0x4a070042#32, .word 0x9ac80887#32,
    .word 0x9b0890e4#32, .word 0xca0400c6#32, .word 0x8b060042#32, .word 0xca030042#32, .word 0xd27a0042#32,
    .word 0x8b254045#32, .word 0xca050021#32, .word 0xca000020#32, .word 0xd65f03c0#32, .word 0xb060046#32,
    .word 0x8b040005#32, .word 0xca080003#32, .word 0xca040063#32, .word 0x9ac62486#32, .word 0xca0500c6#32,
    .word 0xca060063#32, .word 0x17ffffb4#32, .word 0xd295e3a5#32, .word 0xf2b9db45#32, .word 0xf2db76c5#32,
    .word 0xf2ebaa05#32, .word 0x8b050005#32, .word 0xeb0800bf#32, .word 0x54fff782#32, .word 0x529b8f83#32,
    .word 0x72ab1ea3#32, .word 0x4a030083#32, .word 0x32000063#32, .word 0x1ac30843#32, .word 0x911b5c63#32,
    .word 0x8b244063#32, .word 0x17ffffb7#32, .word 0xca030003#32, .word 0xd282e765#32, .word 0xca050008#32,
    .word 0x8b030465#32, .word 0xd37ae4a4#32, .word 0xcb050084#32, .word 0x8b040463#32, .word 0x17ffff9d#32]

def f_0_40.unit : Fn where
  code := f_0_40.code
  sig := ⟨[.x, .x, .w], .x, 0, [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x, .x, .w], ⟨3, [(0, .full (.var .x 0)), (1, .full (.var .x 1)), (2, .low (.var .w 2))], .junk, 0, []⟩⟩,
    ⟨30, [.x, .x, .w, .x, .w, .x], ⟨6, [(0, .full (.var .x 0)), (1, .full (.var .x 1)), (2, .low (.var .w 2)), (3, .full (.var .x 3)), (4, .junk), (5, .junk), (6, .junk), (7, .full (.var .w 4)), (8, .full (.var .x 5)), (9, .junk)], .junk, 0, []⟩⟩,
    ⟨48, [.x, .x, .w, .x, .w], ⟨5, [(0, .full (.var .x 0)), (1, .full (.var .x 1)), (2, .low (.var .w 2)), (3, .full (.var .x 3)), (4, .junk), (5, .junk), (6, .junk), (7, .full (.var .w 4)), (8, .junk), (9, .junk)], .junk, 0, []⟩⟩,
    ⟨114, [.x, .x, .w, .w, .w], ⟨5, [(0, .full (.var .x 0)), (1, .full (.var .x 1)), (2, .low (.var .w 2)), (3, .junk), (4, .full (.var .w 3)), (5, .junk), (6, .junk), (7, .full (.var .w 4)), (8, .junk), (9, .junk)], .junk, 0, []⟩⟩]
  callees := []

def f_0_40.Lc0 (x0 : BitVec 64) (x1 : BitVec 64) (w2 : BitVec 32) (x3 : BitVec 64) (w7 : BitVec 32) : BitVec 64 :=
  let v7 : BitVec 64 := (x0 + 0x2fd99d49e13ee92f#64) &&& (x3 <<< 26)
  let v8 : BitVec 64 := (0x1db7#32 ^^^ (x3.setWidth 32 <<< 7)).setWidth 64 * 0x1fef#64
  let v16 : BitVec 64 := (((v8 + (x1 * v7)) + 0x760#64) ^^^ v8) * 0x3d3e45d5bfabf229#64
  let v18 : BitVec 32 := ((w7 ^^^ 0xa24#32) * 0xf9a#32) <<< ((w2 ||| 0x1551#32).toNat % 32)
  let v24 : BitVec 64 := ((v16 + 0x82#64) ^^^ (v16 <<< 15)) ||| 1#64
  let v25 : BitVec 64 := ~~~(x0 * v7)
  let v27 : BitVec 32 := ((w2 ||| 0x7dd56e7f#32) ^^^ 0x54f9981b#32) ^^^ ((w7 * v18) ^^^ (w7 - v18))
  let v32 : BitVec 64 := (v27.setWidth 64 + (v16 ^^^ (v25 - ((v25 / v24) * v24)))) ^^^ v7
  (x1 ^^^ ((v32 ^^^ 0x40#64) + v18.setWidth 64)) ^^^ 0x11e3#64

def f_0_40.L1c8 (x0 : BitVec 64) (x1 : BitVec 64) (w2 : BitVec 32) (w4 : BitVec 32) (w7 : BitVec 32) : BitVec 64 :=
  let v8 : BitVec 64 := (w2 / ((w4 ^^^ 0x58f5dc7c#32) ||| 1#32)).setWidth 64 + 0x6d7#64
  f_0_40.Lc0 x0 x1 w2 (v8 + w4.setWidth 64) w7

def f_0_40.L78 (x0 : BitVec 64) (x1 : BitVec 64) (w2 : BitVec 32) (x3 : BitVec 64) (w7 : BitVec 32) (x8 : BitVec 64) : BitVec 64 :=
  if (x1 + 0xce#64) == x0 then
    f_0_40.Lc0 x0 x1 w2 x3 w7
  else
    let v7 : BitVec 32 := w7 + 0x13c2f69d#32
    if w7.ule (0xffffef82#32) then
      f_0_40.L1c8 x0 x1 w2 v7 w7
    else
      let v9 : BitVec 64 := (x3 ^^^ 0x1959#64) * 0x1755#64
      if x0 == v9 then
        if x8.ule (x0 + 0x5d50dbb6cedaaf1d#64) then
          f_0_40.Lc0 x0 x1 w2 ((v9 ^^^ 0x12e9#64) + v7.setWidth 64) w7
        else
          f_0_40.L1c8 x0 x1 w2 v7 w7
      else
        f_0_40.Lc0 x0 x1 w2 ((v9 ^^^ 0x12e9#64) + v7.setWidth 64) w7

def f_0_40 (x0 : BitVec 64) (x1 : BitVec 64) (w2 : BitVec 32) : BitVec 64 :=
  let v5 : BitVec 64 := (x0 ^^^ 0xbf9#64) ^^^ (w2.setWidth 64 ^^^ x1)
  let v6 : BitVec 64 := w2.setWidth 64 + 0xffffffffffffe694#64
  let v7 : BitVec 64 := v5 ^^^ (v5 >>> 1)
  let v8 : BitVec 64 := v7 + (v7 <<< 1)
  let v10 : BitVec 32 := x1.setWidth 32 <<< 8
  let v13 : BitVec 64 := (0x92b918eacabfbc00#64 &&& (x1 <<< 10)) ^^^ (v7 + ((v8 + (v8 <<< 3)) <<< 7))
  let v14 : BitVec 64 := v13 * 0x10e9#64
  if v14.ule (0x3f#64) then
    let v20 : BitVec 64 := (v14 >>> (((w2 + 0xffffe694#32).setWidth 64).toNat % 64)) ^^^ (x0 + v14)
    f_0_40.L78 x0 x1 w2 (((x0 ^^^ v6) ^^^ v14) ^^^ v20) v10 v6
  else
    let v16 : BitVec 64 := (v14 ^^^ (x0 <<< 8)) * 0x2f2da72805241da9#64
    if v6.ult x0 then
      let v17 : BitVec 64 := x0 ^^^ v16
      let v19 : BitVec 64 := v17 + (v17 <<< 1)
      f_0_40.L78 x0 x1 w2 (v17 + (((v19 <<< 6) - v19) <<< 1)) v10 (x0 ^^^ 0x173b#64)
    else
      f_0_40.L78 x0 x1 w2 v16 v10 v6

def f_0_40.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base f_0_40.code fun _ => 0

lift_check f_0_40

theorem f_0_40.correct (img : Mem) (base : BitVec 64) (hl : f_0_40.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (x0 : BitVec 64) (x1 : BitVec 64) (w2 : BitVec 32) (h0 : gpr s 0 = x0) (h1 : gpr s 1 = x1) (h2 : (gpr s 2).setWidth 32 = w2) :
    ∃ k t, runN k s = some t ∧ gpr t 0 = f_0_40 x0 x1 w2 ∧ Post 0 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (f_0_40.meets hl) [.x x0, .x x1, .w w2] hp rfl ⟨h0, h1, h2, trivial⟩).1 _ rfl

def f_4_44.code : List Slot :=
  [.word 0x5282b603#32, .word 0x4a030003#32, .word 0xca020063#32, .word 0xd2802444#32, .word 0xca040024#32,
    .word 0xd2849865#32, .word 0xca040063#32, .word 0x9b057c63#32, .word 0xb126483f#32, .word 0x54000309#32,
    .word 0xd2836464#32, .word 0xaa040044#32, .word 0xca030084#32, .word 0xd2845285#32, .word 0xd2814343#32,
    .word 0x8a050045#32, .word 0x8b040484#32, .word 0x4a010042#32, .word 0x8a030023#32, .word 0xd2a3ed07#32,
    .word 0x8b040c84#32, .word 0xd284a726#32, .word 0x8b041081#32, .word 0x8b011021#32, .word 0xca070021#32,
    .word 0x9b067c21#32, .word 0xca0100a1#32, .word 0x8b011024#32, .word 0x8b040824#32, .word 0x8b040c24#32,
    .word 0x8b040821#32, .word 0x6b01005f#32, .word 0x54000109#32, .word 0xd2800121#32, .word 0xca010063#32,
    .word 0xd2842ce2#32, .word 0x2a0003e1#32, .word 0x9b027c60#32, .word 0xca010000#32, .word 0xd65f03c0#32,
    .word 0xd282dc60#32, .word 0xca000020#32, .word 0xd65f03c0#32]

def f_4_44.unit : Fn where
  code := f_4_44.code
  sig := ⟨[.w, .x, .x], .x, 0, [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.w, .x, .x], ⟨3, [(0, .low (.var .w 0)), (1, .full (.var .x 1)), (2, .full (.var .x 2))], .junk, 0, []⟩⟩,
    ⟨33, [.w, .x], ⟨2, [(0, .low (.var .w 0)), (1, .junk), (2, .junk), (3, .full (.var .x 1)), (4, .junk), (5, .junk), (6, .junk), (7, .junk)], .junk, 0, []⟩⟩]
  callees := []

def f_4_44.L84 (w0 : BitVec 32) (x3 : BitVec 64) : BitVec 64 :=
  ((x3 ^^^ 9#64) * 0x2167#64) ^^^ w0.setWidth 64

def f_4_44 (w0 : BitVec 32) (x1 : BitVec 64) (x2 : BitVec 64) : BitVec 64 :=
  let v6 : BitVec 64 := ((w0 ^^^ 0x15b0#32).setWidth 64 ^^^ x2) ^^^ (x1 ^^^ 0x122#64)
  let v7 : BitVec 64 := v6 * 0x24c3#64
  if (!(BitVec.uaddOverflow x1 (0x992#64))) || ((x1 + 0x992#64) == 0#64) then
    f_4_44.L84 w0 v7
  else
    let v9 : BitVec 64 := (x2 ||| 0x1b23#64) ^^^ v7
    let v11 : BitVec 64 := v9 + (v9 <<< 1)
    let v14 : BitVec 64 := v11 + (v11 <<< 3)
    let v15 : BitVec 64 := v14 + (v14 <<< 4)
    let v19 : BitVec 64 := (x2 &&& 0x2294#64) ^^^ (((v15 + (v15 <<< 4)) ^^^ 0x1f680000#64) * 0x2539#64)
    let v23 : BitVec 64 := v19 + ((v19 + ((v19 + ((v19 + (v19 <<< 4)) <<< 2)) <<< 3)) <<< 2)
    if (x2.setWidth 32 ^^^ x1.setWidth 32).ule (v23.setWidth 32) then
      v23 ^^^ 0x16e3#64
    else
      f_4_44.L84 w0 (x1 &&& 0xa1a#64)

def f_4_44.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base f_4_44.code fun _ => 0

lift_check f_4_44

theorem f_4_44.correct (img : Mem) (base : BitVec 64) (hl : f_4_44.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (w0 : BitVec 32) (x1 : BitVec 64) (x2 : BitVec 64) (h0 : (gpr s 0).setWidth 32 = w0) (h1 : gpr s 1 = x1) (h2 : gpr s 2 = x2) :
    ∃ k t, runN k s = some t ∧ gpr t 0 = f_4_44 w0 x1 x2 ∧ Post 0 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (f_4_44.meets hl) [.w w0, .x x1, .x x2] hp rfl ⟨h0, h1, h2, trivial⟩).1 _ rfl

def f_13_4.code : List Slot :=
  [.word 0xd29b6662#32, .word 0xd2837321#32, .word 0xf2a7c2c2#32, .word 0x8b010001#32, .word 0xf2d7fc22#32,
    .word 0xd2810884#32, .word 0xf2ed87e2#32, .word 0xca020002#32, .word 0xeb02003f#32, .word 0xd2825663#32,
    .word 0x9b027c01#32, .word 0x9a841021#32, .word 0xca020021#32, .word 0x5282be02#32, .word 0x9b037c21#32,
    .word 0xb020022#32, .word 0x712b045f#32, .word 0x54000568#32, .word 0x9ac12402#32, .word 0xeb02003f#32,
    .word 0x54000588#32, .word 0xd2bfff02#32, .word 0x8b020022#32, .word 0x9ac12403#32, .word 0xeb03005f#32,
    .word 0x54000548#32, .word 0xb26b2fe2#32, .word 0x8b020022#32, .word 0xeb03005f#32, .word 0x54000548#32,
    .word 0xd2bff602#32, .word 0xd2845363#32, .word 0xf2c00042#32, .word 0x8b020021#32, .word 0xd283d562#32,
    .word 0xeb02001f#32, .word 0x54000269#32, .word 0xd2a77802#32, .word 0xd2977ee6#32, .word 0xf2db9b82#32,
    .word 0xf2b49766#32, .word 0xf2f16442#32, .word 0xf2d34826#32, .word 0x8a035842#32, .word 0xf2e056e6#32,
    .word 0xca010042#32, .word 0xd282a1e5#32, .word 0x92407c01#32, .word 0xd2811ec4#32, .word 0xaa0303e0#32,
    .word 0x9b067c42#32, .word 0xd27d0442#32, .word 0x9b057c42#32, .word 0xca020021#32, .word 0xca040021#32,
    .word 0xca000021#32, .word 0x5281a620#32, .word 0x72adf360#32, .word 0x4a000020#32, .word 0xd65f03c0#32,
    .word 0x529e4fa0#32, .word 0x72a5e7a0#32, .word 0x4a010000#32, .word 0xd65f03c0#32, .word 0xd2800003#32,
    .word 0xd283d502#32, .word 0x17ffffe1#32, .word 0xaa0203e1#32, .word 0xd2817123#32, .word 0xd283d522#32,
    .word 0x17ffffdd#32, .word 0xaa0203e1#32, .word 0xd282e243#32, .word 0xd283d542#32, .word 0x17ffffd9#32]

def f_13_4.unit : Fn where
  code := f_13_4.code
  sig := ⟨[.x], .w, 0, [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x], ⟨1, [(0, .full (.var .x 0))], .junk, 0, []⟩⟩,
    ⟨35, [.x, .x, .w, .w], ⟨4, [(0, .full (.var .x 0)), (1, .full (.var .x 1)), (2, .full (.var .w 2)), (3, .full (.var .w 3)), (4, .junk)], .junk, 0, []⟩⟩]
  callees := []

def f_13_4.L8c (x0 : BitVec 64) (x1 : BitVec 64) (w2 : BitVec 32) (w3 : BitVec 32) : BitVec 32 :=
  if x0.ule (w2.setWidth 64) then
    (x1 ^^^ x0).setWidth 32 ^^^ 0x6f9b0d31#32
  else
    let v7 : BitVec 64 := ((0x8b22dcdc3bc00000#64 &&& (w3.setWidth 64 <<< 22)) ^^^ x1) * 0x2b79a41a4bbbbf7#64
    let v11 : BitVec 64 := ((x0 &&& 0xffffffff#64) ^^^ ((v7 ^^^ 0x18#64) * 0x150f#64)) ^^^ 0x8f6#64
    (v11 ^^^ w3.setWidth 64).setWidth 32 ^^^ 0x6f9b0d31#32

def f_13_4 (x0 : BitVec 64) : BitVec 32 :=
  let v2 : BitVec 64 := x0 ^^^ 0x6c3fbfe13e16db33#64
  let v4 : BitVec 64 := if (x0 + 0x1b99#64) != v2 then x0 * v2 else 0x844#64
  let v6 : BitVec 64 := (v4 ^^^ v2) * 0x12b3#64
  if (0xac1#32).ult (v6.setWidth 32 + 0x15f0#32) then
    0x2f3df27d#32 ^^^ v6.setWidth 32
  else
    if (x0 >>> (v6.toNat % 64)).ult v6 then
      f_13_4.L8c x0 v6 (0x1ea8#32) (0#32)
    else
      let v9 : BitVec 64 := v6 + 0xfff80000#64
      let v10 : BitVec 64 := x0 >>> (v6.toNat % 64)
      if v10.ult v9 then
        f_13_4.L8c x0 v9 (0x1ea9#32) (0xb89#32)
      else
        let v11 : BitVec 64 := v6 + 0x1ffe00000#64
        if v10.ult v11 then
          f_13_4.L8c x0 v11 (0x1eaa#32) (0x1712#32)
        else
          f_13_4.L8c x0 (v6 + 0x2ffb00000#64) (0x1eab#32) (0x229b#32)

def f_13_4.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base f_13_4.code fun _ => 0

lift_check f_13_4

theorem f_13_4.correct (img : Mem) (base : BitVec 64) (hl : f_13_4.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (x0 : BitVec 64) (h0 : gpr s 0 = x0) :
    ∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = f_13_4 x0 ∧ Post 0 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (f_13_4.meets hl) [.x x0] hp rfl ⟨h0, trivial⟩).1 _ rfl

def f_17_18.code : List Slot :=
  [.word 0x2a0103e1#32, .word 0x2a0303e3#32, .word 0xca020063#32, .word 0xca000024#32, .word 0xca030084#32,
    .word 0xd2810805#32, .word 0xca050085#32, .word 0xd28309e3#32, .word 0xaa030083#32, .word 0xd2809724#32,
    .word 0x8a45a463#32, .word 0xcb000063#32, .word 0xca050063#32, .word 0x9b047c63#32, .word 0xb13c207f#32,
    .word 0x540000a8#32, .word 0x928366c0#32, .word 0xeb00005f#32, .word 0x54000089#32, .word 0xca010063#32,
    .word 0xca220060#32, .word 0xd65f03c0#32, .word 0xaa0303e0#32, .word 0xeb03005f#32, .word 0x540000c0#32,
    .word 0xca030043#32, .word 0xd2818de4#32, .word 0xca000063#32, .word 0x9b047c63#32, .word 0x17fffff6#32,
    .word 0xd29ee6e0#32, .word 0xd28312a4#32, .word 0xf2b9eee0#32, .word 0xf2c65880#32, .word 0xf2f4d400#32,
    .word 0x9bc07c40#32, .word 0xd34cfc00#32, .word 0x9b048800#32, .word 0xaa2003e0#32, .word 0x17fffff2#32]

def f_17_18.unit : Fn where
  code := f_17_18.code
  sig := ⟨[.x, .w, .x, .w], .x, 0, [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x, .w, .x, .w], ⟨4, [(0, .full (.var .x 0)), (1, .low (.var .w 1)), (2, .full (.var .x 2)), (3, .low (.var .w 3))], .junk, 0, []⟩⟩]
  callees := []

def f_17_18 (x0 : BitVec 64) (w1 : BitVec 32) (x2 : BitVec 64) (w3 : BitVec 32) : BitVec 64 :=
  let v6 : BitVec 64 := (w1.setWidth 64 ^^^ x0) ^^^ (w3.setWidth 64 ^^^ x2)
  let v7 : BitVec 64 := v6 ^^^ 0x840#64
  let v12 : BitVec 64 := ((((v6 ||| 0x184f#64) &&& (v7 >>> 41)) - x0) ^^^ v7) * 0x4b9#64
  if (BitVec.uaddOverflow v12 (0xf08#64)) && ((v12 + 0xf08#64) != 0#64) then
    v12 ^^^ (~~~x2)
  else
    if x2.ule (0xffffffffffffe4c9#64) then
      if x2 == v12 then
        let v16 : BitVec 64 := ~~~(x2 - ((umulh x2 (0xa6a032c4cf77f737#64) >>> 12) * 0x1895#64))
        let v21 : BitVec 64 := ((((x2 ^^^ v12) ^^^ v16) * 0xc6f#64) ^^^ w1.setWidth 64) ^^^ (~~~x2)
        v21
      else
        let v17 : BitVec 64 := ((((x2 ^^^ v12) ^^^ v12) * 0xc6f#64) ^^^ w1.setWidth 64) ^^^ (~~~x2)
        v17
    else
      (v12 ^^^ w1.setWidth 64) ^^^ (~~~x2)

def f_17_18.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base f_17_18.code fun _ => 0

lift_check f_17_18

theorem f_17_18.correct (img : Mem) (base : BitVec 64) (hl : f_17_18.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (x0 : BitVec 64) (w1 : BitVec 32) (x2 : BitVec 64) (w3 : BitVec 32) (h0 : gpr s 0 = x0) (h1 : (gpr s 1).setWidth 32 = w1) (h2 : gpr s 2 = x2) (h3 : (gpr s 3).setWidth 32 = w3) :
    ∃ k t, runN k s = some t ∧ gpr t 0 = f_17_18 x0 w1 x2 w3 ∧ Post 0 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (f_17_18.meets hl) [.x x0, .w w1, .x x2, .w w3] hp rfl ⟨h0, h1, h2, h3, trivial⟩).1 _ rfl

