import A64Run

set_option autoImplicit false
set_option linter.unusedVariables false

open A64 A64Run

def c_word.code : List Slot :=
  [.word 0xd10043ff#32, .word 0xf90007e0#32, .word 0x9b017c00#32, .word 0xb9400be1#32, .word 0x8b010000#32,
    .word 0x910043ff#32, .word 0xd65f03c0#32]

def c_word.unit : Fn where
  code := c_word.code
  sig := ⟨[.x, .x], .x, 16, [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x, .x], ⟨2, [(0, .full (.var .x 0)), (1, .full (.var .x 1))], .junk, 16, []⟩⟩]
  callees := []

def c_word (x0 : BitVec 64) (x1 : BitVec 64) : BitVec 64 :=
  (x0 * x1) + (x0.setWidth 32).setWidth 64

def c_word.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base c_word.code fun _ => 0

lift_check c_word

theorem c_word.correct (img : Mem) (base : BitVec 64) (hl : c_word.Loaded img base) (s : State)
    (hp : Pre img base 16 s) (x0 : BitVec 64) (x1 : BitVec 64) (h0 : gpr s 0 = x0) (h1 : gpr s 1 = x1) :
    ∃ k t, runN k s = some t ∧ gpr t 0 = c_word x0 x1 ∧ Post 16 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (c_word.meets hl) [.x x0, .x x1] hp rfl ⟨h0, h1, trivial⟩).1 _ rfl

def c_part.code : List Slot :=
  [.word 0xd10083ff#32, .word 0xf90007e0#32, .word 0xb90013e1#32, .word 0x394023e2#32, .word 0x794013e3#32,
    .word 0x394043e4#32, .word 0x784103e5#32, .word 0xb032040#32, .word 0x4a050084#32, .word 0xb040000#32,
    .word 0x910083ff#32, .word 0xd65f03c0#32]

def c_part.unit : Fn where
  code := c_part.code
  sig := ⟨[.x, .w], .w, 32, [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x, .w], ⟨2, [(0, .full (.var .x 0)), (1, .low (.var .w 1))], .junk, 32, []⟩⟩]
  callees := []

def c_part (x0 : BitVec 64) (w1 : BitVec 32) : BitVec 32 :=
  let v6 : BitVec 32 := (x0.setWidth 32 &&& 0xff#32) + ((x0.setWidth 32 &&& 0xffff#32) <<< 8)
  v6 + ((w1 &&& 0xff#32) ^^^ (w1 &&& 0xffff#32))

def c_part.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base c_part.code fun _ => 0

lift_check c_part

theorem c_part.correct (img : Mem) (base : BitVec 64) (hl : c_part.Loaded img base) (s : State)
    (hp : Pre img base 32 s) (x0 : BitVec 64) (w1 : BitVec 32) (h0 : gpr s 0 = x0) (h1 : (gpr s 1).setWidth 32 = w1) :
    ∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = c_part x0 w1 ∧ Post 32 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (c_part.meets hl) [.x x0, .w w1] hp rfl ⟨h0, h1, trivial⟩).1 _ rfl

def c_below.code : List Slot :=
  [.word 0xd100c3ff#32, .word 0x910043e2#32, .word 0xf90007e2#32, .word 0xa9017fff#32, .word 0xf94007e3#32,
    .word 0x92400004#32, .word 0xf8247861#32, .word 0xf9400be0#32, .word 0x9100c3ff#32, .word 0xd65f03c0#32]

def c_below.unit : Fn where
  code := c_below.code
  sig := ⟨[.x, .x], .x, 48, [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], false, [], false⟩
  lo := 16
  size := 32
  heads := [
    ⟨0, [.x, .x], ⟨2, [(0, .full (.var .x 0)), (1, .full (.var .x 1))], .junk, 48, []⟩⟩]
  callees := []

def c_below.start (x0 : BitVec 64) (x1 : BitVec 64) (m : Mem) : Option (BitVec 64) :=
  st64 32 m (0#64) (0#64) >>= fun (m : Mem) =>
  st64 32 m (8#64) (0#64) >>= fun (m : Mem) =>
  st64 32 m ((x0 &&& 1#64) <<< 3) x1 >>= fun (m : Mem) =>
  ld64 m (0#64) >>= fun (v3 : BitVec 64) =>
  some v3

def c_below (x0 : BitVec 64) (x1 : BitVec 64) : Option (BitVec 64) :=
  c_below.start x0 x1 noMem

def c_below.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base c_below.code fun _ => 0

lift_check c_below

theorem c_below.correct (img : Mem) (base : BitVec 64) (hl : c_below.Loaded img base) (s : State)
    (hp : Pre img base 48 s) (x0 : BitVec 64) (x1 : BitVec 64) (h0 : gpr s 0 = x0) (h1 : gpr s 1 = x1) :
    ∀ r, c_below x0 x1 = some r → ∃ k t, runN k s = some t ∧ gpr t 0 = r ∧ Post 48 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (c_below.meets hl) [.x x0, .x x1] hp rfl ⟨h0, h1, trivial⟩).1

def c_unread.code : List Slot :=
  [.word 0xd10043ff#32, .word 0xf90007e0#32, .word 0xd2800002#32, .word 0xb9400be3#32, .word 0x2a0103e5#32,
    .word 0x8b030042#32, .word 0x71000421#32, .word 0x54ffff88#32, .word 0xf90003e2#32, .word 0x92400844#32,
    .word 0x8b040c42#32, .word 0xf1000484#32, .word 0x54ffffc8#32, .word 0xaa0203e0#32, .word 0x910043ff#32,
    .word 0xd65f03c0#32]

def c_unread.unit : Fn where
  code := c_unread.code
  sig := ⟨[.x, .w], .x, 16, [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x, .w], ⟨2, [(0, .full (.var .x 0)), (1, .low (.var .w 1))], .junk, 16, []⟩⟩,
    ⟨3, [.w, .x, .x], ⟨3, [(0, .junk), (1, .low (.var .w 0)), (2, .full (.var .x 1)), (3, .junk), (5, .junk)], .junk, 0, [⟨8, .x, .full (.var .x 2)⟩]⟩⟩,
    ⟨10, [.x, .x], ⟨2, [(0, .junk), (1, .junk), (2, .full (.var .x 0)), (3, .junk), (4, .full (.var .x 1)), (5, .junk)], .junk, 0, []⟩⟩]
  callees := []

def c_unread.L28 (x2 : BitVec 64) (x4 : BitVec 64) : Option (BitVec 64) :=
  let v2 : BitVec 64 := x2 + (x4 <<< 3)
  if (1#64).ult x4 then
    c_unread.L28 v2 (x4 - 1#64)
  else
    some v2
partial_fixpoint

def c_unread.Lc (w1 : BitVec 32) (x2 : BitVec 64) (s8 : BitVec 64) : Option (BitVec 64) :=
  let v4 : BitVec 64 := x2 + (s8.setWidth 32).setWidth 64
  if (1#32).ult w1 then
    c_unread.Lc (w1 - 1#32) v4 s8
  else
    c_unread.L28 v4 (v4 &&& 7#64)
partial_fixpoint

def c_unread (x0 : BitVec 64) (w1 : BitVec 32) : Option (BitVec 64) :=
  c_unread.Lc w1 (0#64) x0

def c_unread.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base c_unread.code fun _ => 0

lift_check c_unread

theorem c_unread.correct (img : Mem) (base : BitVec 64) (hl : c_unread.Loaded img base) (s : State)
    (hp : Pre img base 16 s) (x0 : BitVec 64) (w1 : BitVec 32) (h0 : gpr s 0 = x0) (h1 : (gpr s 1).setWidth 32 = w1) :
    (∀ r, c_unread x0 w1 = some r → ∃ k t, runN k s = some t ∧ gpr t 0 = r ∧ Post 16 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    (c_unread x0 w1 = none → ∀ k, (runN k s).isSome = true) := by
  have h := correct_of (c_unread.meets hl) [.x x0, .w w1] hp rfl ⟨h0, h1, trivial⟩
  kernel_exact And.intro h.1 (h.2 rfl)

def c_step.code : List Slot :=
  [.word 0xd10043ff#32, .word 0xa9007fff#32, .word 0xd2800002#32, .word 0xb8226be0#32, .word 0xb000400#32,
    .word 0x91001042#32, .word 0xf100405f#32, .word 0x54ffff81#32, .word 0x92400421#32, .word 0xb8617be0#32,
    .word 0x910043ff#32, .word 0xd65f03c0#32]

def c_step.unit : Fn where
  code := c_step.code
  sig := ⟨[.w, .x], .w, 16, [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], false, [], false⟩
  lo := 0
  size := 16
  heads := [
    ⟨0, [.w, .x], ⟨2, [(0, .low (.var .w 0)), (1, .full (.var .x 1))], .junk, 16, []⟩⟩,
    ⟨3, [.w, .x, .x], ⟨3, [(0, .low (.var .w 0)), (1, .full (.var .x 1)), (2, .full (.var .x 2))], .junk, 0, []⟩⟩]
  callees := []

def c_step.Lc (w0 : BitVec 32) (x1 : BitVec 64) (x2 : BitVec 64) (m : Mem) : Option (BitVec 32) :=
  st32 16 m x2 w0 >>= fun (m : Mem) =>
  let v4 : BitVec 64 := x2 + 4#64
  if v4 != 0x10#64 then
    c_step.Lc (w0 + (w0 <<< 1)) x1 v4 m
  else
    ld32 m ((x1 &&& 3#64) <<< 2) >>= fun (v6 : BitVec 32) =>
    some v6
partial_fixpoint

def c_step.start (w0 : BitVec 32) (x1 : BitVec 64) (m : Mem) : Option (BitVec 32) :=
  st64 16 m (0#64) (0#64) >>= fun (m : Mem) =>
  st64 16 m (8#64) (0#64) >>= fun (m : Mem) =>
  c_step.Lc w0 x1 (0#64) m

def c_step (w0 : BitVec 32) (x1 : BitVec 64) : Option (BitVec 32) :=
  c_step.start w0 x1 noMem

def c_step.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base c_step.code fun _ => 0

lift_check c_step

theorem c_step.correct (img : Mem) (base : BitVec 64) (hl : c_step.Loaded img base) (s : State)
    (hp : Pre img base 16 s) (w0 : BitVec 32) (x1 : BitVec 64) (h0 : (gpr s 0).setWidth 32 = w0) (h1 : gpr s 1 = x1) :
    ∀ r, c_step w0 x1 = some r → ∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = r ∧ Post 16 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (c_step.meets hl) [.w w0, .x x1] hp rfl ⟨h0, h1, trivial⟩).1

