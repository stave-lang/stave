import A64Run

set_option autoImplicit false
set_option linter.unusedVariables false

open A64 A64Run

def f_2_19.code : List Slot :=
  [.word 0xd2800000#32, .word 0xd65f03c0#32]

def f_2_19.unit : Fn where
  code := f_2_19.code
  sig := ⟨[.x, .w], .x, 0, [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x, .w], ⟨2, [(0, .full (.var .x 0)), (1, .low (.var .w 1))], .junk, 0, []⟩⟩]
  callees := []

def f_2_19 (x0 : BitVec 64) (w1 : BitVec 32) : BitVec 64 :=
  0#64

def f_2_19.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base f_2_19.code fun _ => 0

lift_check f_2_19

theorem f_2_19.correct (img : Mem) (base : BitVec 64) (hl : f_2_19.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (x0 : BitVec 64) (w1 : BitVec 32) (h0 : gpr s 0 = x0) (h1 : (gpr s 1).setWidth 32 = w1) :
    ∃ k t, runN k s = some t ∧ gpr t 0 = f_2_19 x0 w1 ∧ Post 0 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (f_2_19.meets hl) [.x x0, .w w1] hp rfl ⟨h0, h1, trivial⟩).1 _ rfl

def f_11_12.code : List Slot :=
  [.word 0x5281ea82#32, .word 0x4a020002#32, .word 0xca010042#32, .word 0xd282fe04#32, .word 0xb005003#32,
    .word 0xca040042#32, .word 0xd37d3001#32, .word 0x530d3004#32, .word 0x8b020062#32, .word 0x8b040021#32,
    .word 0x8b020021#32, .word 0x5280ee03#32, .word 0x4a010000#32, .word 0x4a030000#32, .word 0xd65f03c0#32]

def f_11_12.unit : Fn where
  code := f_11_12.code
  sig := ⟨[.w, .x], .w, 0, [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.w, .x], ⟨2, [(0, .low (.var .w 0)), (1, .full (.var .x 1))], .junk, 0, []⟩⟩]
  callees := []

def f_11_12 (w0 : BitVec 32) (x1 : BitVec 64) : BitVec 32 :=
  let v8 : BitVec 64 := (w0 + (w0 <<< 20)).setWidth 64 + (((w0 ^^^ 0xf54#32).setWidth 64 ^^^ x1) ^^^ 0x17f0#64)
  let v9 : BitVec 64 := ((w0.setWidth 64 &&& 0x1fff#64) <<< 3) + (w0 <<< 19).setWidth 64
  (w0 ^^^ (v9 + v8).setWidth 32) ^^^ 0x770#32

def f_11_12.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base f_11_12.code fun _ => 0

lift_check f_11_12

theorem f_11_12.correct (img : Mem) (base : BitVec 64) (hl : f_11_12.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (w0 : BitVec 32) (x1 : BitVec 64) (h0 : (gpr s 0).setWidth 32 = w0) (h1 : gpr s 1 = x1) :
    ∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = f_11_12 w0 x1 ∧ Post 0 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (f_11_12.meets hl) [.w w0, .x x1] hp rfl ⟨h0, h1, trivial⟩).1 _ rfl

def f_20_9.code : List Slot :=
  [.word 0xa9b47bfd#32, .word 0x910003fd#32, .word 0xa90153f3#32, .word 0x72000854#32, .word 0xa9025bf5#32,
    .word 0x2a0203f6#32, .word 0xaa0003f5#32, .word 0xa90363f7#32, .word 0xaa0103f7#32, .word 0x54000160#32,
    .word 0x52961938#32, .word 0x52800013#32, .word 0x72ad2f78#32, .word 0x4b140318#32, .word 0x2a1803e1#32,
    .word 0xaa1503e0#32, .word 0x11000673#32, .call 0, .word 0x6b13029f#32, .word 0x54ffff61#32,
    .word 0xd282d5a1#32, .word 0x8b0102a0#32, .word 0xca010000#32, .word 0x11002694#32, .word 0x910103e2#32,
    .word 0xa9047fff#32, .word 0x8b000c04#32, .word 0xd37d0e94#32, .word 0xd283d5e5#32, .word 0xd37be883#32,
    .word 0xd282b941#32, .word 0xcb040063#32, .word 0xcb150021#32, .word 0xf8346845#32, .word 0x927d72c2#32,
    .word 0x8b030803#32, .word 0xd28281a4#32, .word 0xca010063#32, .word 0xf94023e0#32, .word 0x9b040863#32,
    .word 0xca0002e0#32, .word 0xca030000#32, .word 0xa94153f3#32, .word 0x4a564c00#32, .word 0xa9425bf5#32,
    .word 0xa94363f7#32, .word 0xa8cc7bfd#32, .word 0xd65f03c0#32]

def f_20_9.unit : Fn where
  code := f_20_9.code
  sig := ⟨[.x, .x, .w], .w, 192, [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], false, [], false⟩
  lo := 64
  size := 128
  heads := [
    ⟨0, [.x, .x, .w], ⟨3, [(0, .full (.var .x 0)), (1, .full (.var .x 1)), (2, .low (.var .w 2))], .junk, 192, []⟩⟩,
    ⟨14, [.w, .w, .x, .w, .x, .w], ⟨6, [(0, .junk), (1, .junk), (2, .junk), (19, .full (.var .w 0)), (20, .full (.var .w 1)), (21, .full (.var .x 2)), (22, .full (.var .w 3)), (23, .full (.var .x 4)), (24, .full (.var .w 5)), (29, .junk), (30, .junk)] ++ scratchD, .junk, 0, [⟨56, .x, .init 24⟩, ⟨48, .x, .init 23⟩, ⟨40, .x, .init 22⟩, ⟨32, .x, .init 21⟩, ⟨24, .x, .init 20⟩, ⟨16, .x, .init 19⟩, ⟨8, .x, .init 30⟩, ⟨0, .x, .init 29⟩]⟩⟩,
    ⟨20, [.w, .x, .w, .x], ⟨4, [(0, .junk), (1, .junk), (2, .junk), (19, .junk), (20, .full (.var .w 0)), (21, .full (.var .x 1)), (22, .full (.var .w 2)), (23, .full (.var .x 3)), (24, .junk), (29, .junk), (30, .junk)] ++ scratchD, .junk, 0, [⟨56, .x, .init 24⟩, ⟨48, .x, .init 23⟩, ⟨40, .x, .init 22⟩, ⟨32, .x, .init 21⟩, ⟨24, .x, .init 20⟩, ⟨16, .x, .init 19⟩, ⟨8, .x, .init 30⟩, ⟨0, .x, .init 29⟩]⟩⟩]
  callees := [⟨f_2_19.unit.sig, true⟩]

def f_20_9.L50 (w20 : BitVec 32) (x21 : BitVec 64) (w22 : BitVec 32) (x23 : BitVec 64) (m : Mem) : Option (BitVec 32) :=
  let v5 : BitVec 64 := (x21 + 0x16ad#64) ^^^ 0x16ad#64
  st64 128 m (0#64) (0#64) >>= fun (m : Mem) =>
  st64 128 m (8#64) (0#64) >>= fun (m : Mem) =>
  let v7 : BitVec 64 := v5 + (v5 <<< 3)
  st64 128 m (((w20 + 9#32).setWidth 64 &&& 0xf#64) <<< 3) (0x1eaf#64) >>= fun (m : Mem) =>
  ld64 m (0#64) >>= fun (v15 : BitVec 64) =>
  let v16 : BitVec 64 := (w22.setWidth 64 &&& 0xfffffff8#64) + (((v5 + (((v7 <<< 5) - v7) <<< 2)) ^^^ (0x15ca#64 - x21)) * 0x140d#64)
  some (((x23 ^^^ v15) ^^^ v16).setWidth 32 ^^^ (w22 >>> 19))

def f_20_9.L38 (w19 : BitVec 32) (w20 : BitVec 32) (x21 : BitVec 64) (w22 : BitVec 32) (x23 : BitVec 64) (w24 : BitVec 32) (m : Mem) : Option (BitVec 32) :=
  let v6 : BitVec 32 := w19 + 1#32
  if w20 != v6 then
    f_20_9.L38 v6 w20 x21 w22 x23 w24 m
  else
    f_20_9.L50 w20 x21 w22 x23 m
partial_fixpoint

def f_20_9.start (x0 : BitVec 64) (x1 : BitVec 64) (w2 : BitVec 32) (m : Mem) : Option (BitVec 32) :=
  let v3 : BitVec 32 := w2 &&& 7#32
  if v3 == 0#32 then
    f_20_9.L50 v3 x0 w2 x1 m
  else
    f_20_9.L38 (0#32) v3 x0 w2 x1 (0x697bb0c9#32 - v3) m

def f_20_9 (x0 : BitVec 64) (x1 : BitVec 64) (w2 : BitVec 32) : Option (BitVec 32) :=
  f_20_9.start x0 x1 w2 noMem

def f_20_9.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  ∃ c0 : BitVec 64, Placed img base f_20_9.code (fun k => [c0].getD k 0) ∧
    f_2_19.Loaded img c0

lift_check f_20_9 f_2_19

theorem f_20_9.correct (img : Mem) (base : BitVec 64) (hl : f_20_9.Loaded img base) (s : State)
    (hp : Pre img base 192 s) (x0 : BitVec 64) (x1 : BitVec 64) (w2 : BitVec 32) (h0 : gpr s 0 = x0) (h1 : gpr s 1 = x1) (h2 : (gpr s 2).setWidth 32 = w2) :
    ∀ r, f_20_9 x0 x1 w2 = some r → ∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = r ∧ Post 192 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (f_20_9.meets hl) [.x x0, .x x1, .w w2] hp rfl ⟨h0, h1, h2, trivial⟩).1

def f_32_24.code : List Slot :=
  [.word 0xa9b57bfd#32, .word 0x910003fd#32, .word 0xa90153f3#32, .word 0x531e7414#32, .word 0xaa0103f3#32,
    .word 0x4b000294#32, .word 0xd283cc01#32, .word 0x1116ce94#32, .word 0xcb130021#32, .word 0xf90013f5#32,
    .word 0x5283db95#32, .word 0x4a150015#32, .call 0, .word 0x9100c3e2#32, .word 0x528000a1#32,
    .word 0xa010281#32, .word 0xa9037fff#32, .word 0xaa3303e3#32, .word 0xca1302b5#32, .word 0xf8217843#32,
    .word 0x8b3442b4#32, .word 0x8b204280#32, .word 0xd28386a2#32, .word 0xf9401be1#32, .word 0xf94013f5#32,
    .word 0xca131833#32, .word 0xca000273#32, .word 0xb2400261#32, .word 0x9ac10840#32, .word 0x9b018800#32,
    .word 0xca130000#32, .word 0xa94153f3#32, .word 0xa8cb7bfd#32, .word 0xd65f03c0#32]

def f_32_24.unit : Fn where
  code := f_32_24.code
  sig := ⟨[.w, .x], .x, 176, [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], false, [], false⟩
  lo := 40
  size := 136
  heads := [
    ⟨0, [.w, .x], ⟨2, [(0, .low (.var .w 0)), (1, .full (.var .x 1))], .junk, 176, []⟩⟩]
  callees := [⟨f_11_12.unit.sig, true⟩]

def f_32_24.start (w0 : BitVec 32) (x1 : BitVec 64) (m : Mem) : Option (BitVec 64) :=
  let v4 : BitVec 32 := ((w0 <<< 2) - w0) + 0x5b3#32
  let v7 : BitVec 32 := f_11_12 w0 (0x1e60#64 - x1)
  st64 136 m (8#64) (0#64) >>= fun (m : Mem) =>
  st64 136 m (0x10#64) (0#64) >>= fun (m : Mem) =>
  st64 136 m (8#64 + ((v4 &&& 5#32).setWidth 64 <<< 3)) (~~~x1) >>= fun (m : Mem) =>
  let v12 : BitVec 64 := (((w0 ^^^ 0x1edc#32).setWidth 64 ^^^ x1) + v4.setWidth 64) + v7.setWidth 64
  ld64 m (8#64) >>= fun (v13 : BitVec 64) =>
  let v15 : BitVec 64 := (v13 ^^^ (x1 <<< 6)) ^^^ v12
  let v16 : BitVec 64 := v15 ||| 1#64
  some ((0x1c35#64 - ((0x1c35#64 / v16) * v16)) ^^^ v15)

def f_32_24 (w0 : BitVec 32) (x1 : BitVec 64) : Option (BitVec 64) :=
  f_32_24.start w0 x1 noMem

def f_32_24.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  ∃ c0 : BitVec 64, Placed img base f_32_24.code (fun k => [c0].getD k 0) ∧
    f_11_12.Loaded img c0

lift_check f_32_24 f_11_12

theorem f_32_24.correct (img : Mem) (base : BitVec 64) (hl : f_32_24.Loaded img base) (s : State)
    (hp : Pre img base 176 s) (w0 : BitVec 32) (x1 : BitVec 64) (h0 : (gpr s 0).setWidth 32 = w0) (h1 : gpr s 1 = x1) :
    ∀ r, f_32_24 w0 x1 = some r → ∃ k t, runN k s = some t ∧ gpr t 0 = r ∧ Post 176 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (f_32_24.meets hl) [.w w0, .x x1] hp rfl ⟨h0, h1, trivial⟩).1

def f_36_12.code : List Slot :=
  [.word 0xd10083ff#32, .word 0xd37e0404#32, .word 0x5281cc85#32, .word 0x5280da23#32, .word 0x5282a8c1#32,
    .word 0x4a010001#32, .word 0xa9007fff#32, .word 0x2a030021#32, .word 0xd293c503#32, .word 0xb8246be5#32,
    .word 0xf2a11163#32, .word 0xf2cbede3#32, .word 0xb94003e2#32, .word 0xf2e19463#32, .word 0x910083ff#32,
    .word 0x8b020021#32, .word 0xca030021#32, .word 0x4a010000#32, .word 0xd65f03c0#32]

def f_36_12.unit : Fn where
  code := f_36_12.code
  sig := ⟨[.w], .w, 32, [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], false, [], false⟩
  lo := 0
  size := 32
  heads := [
    ⟨0, [.w], ⟨1, [(0, .low (.var .w 0))], .junk, 32, []⟩⟩]
  callees := []

def f_36_12.start (w0 : BitVec 32) (m : Mem) : Option (BitVec 32) :=
  st64 32 m (0#64) (0#64) >>= fun (m : Mem) =>
  st64 32 m (8#64) (0#64) >>= fun (m : Mem) =>
  st32 32 m ((w0.setWidth 64 &&& 3#64) <<< 2) (0xe64#32) >>= fun (m : Mem) =>
  ld32 m (0#64) >>= fun (v4 : BitVec 32) =>
  let v5 : BitVec 64 := ((w0 ^^^ 0x1546#32) ||| 0x6d1#32).setWidth 64 + v4.setWidth 64
  some (w0 ^^^ (v5 ^^^ 0xca35f6f088b9e28#64).setWidth 32)

def f_36_12 (w0 : BitVec 32) : Option (BitVec 32) :=
  f_36_12.start w0 noMem

def f_36_12.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base f_36_12.code fun _ => 0

lift_check f_36_12

theorem f_36_12.correct (img : Mem) (base : BitVec 64) (hl : f_36_12.Loaded img base) (s : State)
    (hp : Pre img base 32 s) (w0 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = w0) :
    ∀ r, f_36_12 w0 = some r → ∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = r ∧ Post 32 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (f_36_12.meets hl) [.w w0] hp rfl ⟨h0, trivial⟩).1

def f_63_40.code : List Slot :=
  [.word 0xd10083ff#32, .word 0xd374fc44#32, .word 0x910013e6#32, .word 0xca429884#32, .word 0x52820de5#32,
    .word 0x528226a3#32, .word 0xa030003#32, .word 0xb90003e3#32, .word 0xa9007cdf#32, .word 0x9ba57c85#32,
    .word 0x528b6544#32, .word 0xf80143ff#32, .word 0x2a0003e6#32, .word 0xb9001fff#32, .word 0x72bc9e84#32,
    .word 0x6b04001f#32, .word 0x54000069#32, .word 0xd37e0804#32, .word 0xb8646be6#32, .word 0xd28250a7#32,
    .word 0x8a070027#32, .word 0x9ac22424#32, .word 0x8b070084#32, .word 0xca050084#32, .word 0xd2929fa5#32,
    .word 0xf2a52e45#32, .word 0xf137f83f#32, .word 0xf2cce265#32, .word 0x529b9e87#32, .word 0xf2ec4ee5#32,
    .word 0x72b2aae7#32, .word 0x7a4790c0#32, .word 0x9b057c84#32, .word 0x54000108#32, .word 0x2a0603e6#32,
    .word 0x5284a000#32, .word 0x8b2340c3#32, .word 0x910083ff#32, .word 0x8b040063#32, .word 0x4a030000#32,
    .word 0xd65f03c0#32, .word 0x528c3b65#32, .word 0x72ac4085#32, .word 0xb050000#32, .word 0x6b06001f#32,
    .word 0x54fffea9#32, .word 0x91360842#32, .word 0xeb01005f#32, .word 0x54fffe49#32, .word 0xb2400021#32,
    .word 0xd2803c02#32, .word 0x9ac10840#32, .word 0x9b018800#32, .word 0x8b000084#32, .word 0x17ffffec#32]

def f_63_40.unit : Fn where
  code := f_63_40.code
  sig := ⟨[.w, .x, .x], .w, 32, [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], false, [], false⟩
  lo := 0
  size := 32
  heads := [
    ⟨0, [.w, .x, .x], ⟨3, [(0, .low (.var .w 0)), (1, .full (.var .x 1)), (2, .full (.var .x 2))], .junk, 32, []⟩⟩,
    ⟨19, [.w, .x, .x, .w, .x, .w], ⟨6, [(0, .low (.var .w 0)), (1, .full (.var .x 1)), (2, .full (.var .x 2)), (3, .full (.var .w 3)), (4, .junk), (5, .full (.var .x 4)), (6, .full (.var .w 5))], .junk, 0, []⟩⟩,
    ⟨34, [.w, .x, .w], ⟨3, [(0, .junk), (1, .junk), (2, .junk), (3, .full (.var .w 0)), (4, .full (.var .x 1)), (5, .junk), (6, .full (.var .w 2)), (7, .junk)], .junk, 0, []⟩⟩]
  callees := []

def f_63_40.L88 (w3 : BitVec 32) (x4 : BitVec 64) (w6 : BitVec 32) (m : Mem) : Option (BitVec 32) :=
  let v5 : BitVec 32 := 0x2500#32 ^^^ ((w6.setWidth 64 + w3.setWidth 64) + x4).setWidth 32
  some v5

def f_63_40.L4c (w0 : BitVec 32) (x1 : BitVec 64) (x2 : BitVec 64) (w3 : BitVec 32) (x5 : BitVec 64) (w6 : BitVec 32) (m : Mem) : Option (BitVec 32) :=
  let v10 : BitVec 64 := (((x1 >>> (x2.toNat % 64)) + (x1 &&& 0x1285#64)) ^^^ x5) * 0x62776713297294fd#64
  if (x1.ule (0xdfe#64)) && ((0x9557dcf4#32).ult w6) then
    if (w0 + 0x620461db#32).ule w6 then
      f_63_40.L88 w3 v10 w6 m
    else
      if (x2 + 0xd82#64).ule x1 then
        f_63_40.L88 w3 v10 w6 m
      else
        let v13 : BitVec 64 := x1 ||| 1#64
        f_63_40.L88 w3 (v10 + (0x1e0#64 - ((0x1e0#64 / v13) * v13))) w6 m
  else
    f_63_40.L88 w3 v10 w6 m

def f_63_40.start (w0 : BitVec 32) (x1 : BitVec 64) (x2 : BitVec 64) (m : Mem) : Option (BitVec 32) :=
  let v5 : BitVec 32 := w0 &&& 0x1135#32
  st32 32 m (0#64) v5 >>= fun (m : Mem) =>
  st64 32 m (4#64) (0#64) >>= fun (m : Mem) =>
  st64 32 m (0xc#64) (0#64) >>= fun (m : Mem) =>
  let v6 : BitVec 64 := (((x2 >>> 52) ^^^ (x2 >>> 38)).setWidth 32).setWidth 64 * 0x106f#64
  st64 32 m (0x14#64) (0#64) >>= fun (m : Mem) =>
  st32 32 m (0x1c#64) (0#32) >>= fun (m : Mem) =>
  if w0.ule (0xe4f45b2a#32) then
    f_63_40.L4c w0 x1 x2 v5 v6 w0 m
  else
    ld32 m ((w0.setWidth 64 &&& 7#64) <<< 2) >>= fun (v8 : BitVec 32) =>
    f_63_40.L4c w0 x1 x2 v5 v6 v8 m

def f_63_40 (w0 : BitVec 32) (x1 : BitVec 64) (x2 : BitVec 64) : Option (BitVec 32) :=
  f_63_40.start w0 x1 x2 noMem

def f_63_40.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base f_63_40.code fun _ => 0

lift_check f_63_40

theorem f_63_40.correct (img : Mem) (base : BitVec 64) (hl : f_63_40.Loaded img base) (s : State)
    (hp : Pre img base 32 s) (w0 : BitVec 32) (x1 : BitVec 64) (x2 : BitVec 64) (h0 : (gpr s 0).setWidth 32 = w0) (h1 : gpr s 1 = x1) (h2 : gpr s 2 = x2) :
    ∀ r, f_63_40 w0 x1 x2 = some r → ∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = r ∧ Post 32 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (f_63_40.meets hl) [.w w0, .x x1, .x x2] hp rfl ⟨h0, h1, h2, trivial⟩).1

