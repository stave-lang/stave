import A64Run

set_option autoImplicit false
set_option linter.unusedVariables false

open A64 A64Run

def c_half.code : List Slot :=
  [.page 0 0, .loadD 1 0 0, .word 0x1e610800#32, .word 0xd65f03c0#32]

def c_half.data : List (BitVec 64) :=
  [0x3fe0000000000000#64]

def c_half.unit : Fn where
  code := c_half.code
  sig := ⟨[.x], .x, 0, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [64], true⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x], ⟨1, [(64, .low (.var .x 0))], .junk, 0, []⟩⟩]
  callees := []
  data := c_half.data

def c_half (d0 : BitVec 64) : BitVec 64 :=
  let v1 : BitVec 64 := fmul64 d0 (0x3fe0000000000000#64)
  v1

def c_half.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  ∃ d0 : BitVec 64,
    Placed img base c_half.code (fun _ => 0) (fun k => [d0].getD k 0) ∧
    Holds img c_half.data (fun k => [d0].getD k 0)

lift_check c_half

theorem c_half.correct (img : Mem) (base : BitVec 64) (hl : c_half.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (d0 : BitVec 64) (h0 : low64 s 0 = d0) :
    ∃ k t, runN k s = some t ∧ low64 t 0 = c_half d0 ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (c_half.meets hl) [.x d0] hp rfl ⟨h0, trivial⟩).1 _ rfl

def c_pick.code : List Slot :=
  [.page 1 0, .page 2 1, .word 0x340000a0#32, .loadD 1 1 0, .word 0x1e610800#32, .word 0x51000400#32,
    .word 0x17fffffc#32, .loadD 2 2 1, .word 0x1e622800#32, .word 0xd65f03c0#32]

def c_pick.data : List (BitVec 64) :=
  [0x3ff8000000000000#64, 0xc000000000000000#64]

def c_pick.unit : Fn where
  code := c_pick.code
  sig := ⟨[.w, .x], .x, 0, [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [0, 64], true⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.w, .x], ⟨2, [(0, .low (.var .w 0)), (64, .low (.var .x 1))], .junk, 0, []⟩⟩,
    ⟨2, [.w, .x], ⟨2, [(0, .low (.var .w 0)), (1, .page 0), (2, .page 1), (64, .low (.var .x 1))] ++ scratchD, .junk, 0, []⟩⟩]
  callees := []
  data := c_pick.data

def c_pick.L8 (w0 : BitVec 32) (d0 : BitVec 64) : Option (BitVec 64) :=
  if w0 == 0#32 then
    let v2 : BitVec 64 := fadd64 d0 (0xc000000000000000#64)
    some v2
  else
    let v2 : BitVec 64 := fmul64 d0 (0x3ff8000000000000#64)
    c_pick.L8 (w0 - 1#32) v2
partial_fixpoint

def c_pick (w0 : BitVec 32) (d0 : BitVec 64) : Option (BitVec 64) :=
  c_pick.L8 w0 d0

def c_pick.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  ∃ d0 d1 : BitVec 64,
    Placed img base c_pick.code (fun _ => 0) (fun k => [d0, d1].getD k 0) ∧
    Holds img c_pick.data (fun k => [d0, d1].getD k 0)

lift_check c_pick

theorem c_pick.correct (img : Mem) (base : BitVec 64) (hl : c_pick.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (w0 : BitVec 32) (d0 : BitVec 64) (h0 : (gpr s 0).setWidth 32 = w0) (h1 : low64 s 0 = d0) :
    (∀ r, c_pick w0 d0 = some r → ∃ k t, runN k s = some t ∧ low64 t 0 = r ∧ Post 0 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    (c_pick w0 d0 = none → ∀ k, (runN k s).isSome = true) := by
  have h := correct_of (c_pick.meets hl) [.w w0, .x d0] hp rfl ⟨h0, h1, trivial⟩
  kernel_exact And.intro h.1 (h.2 rfl)

def c_twice.code : List Slot :=
  [.word 0xa9bf7bfd#32, .word 0x910003fd#32, .call 0, .page 0 0, .loadD 1 0 0, .word 0x1e612800#32,
    .word 0xa8c17bfd#32, .word 0xd65f03c0#32]

def c_twice.data : List (BitVec 64) :=
  [0x7ff0000000000000#64]

def c_twice.unit : Fn where
  code := c_twice.code
  sig := ⟨[.x], .x, 16, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [64], true⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x], ⟨1, [(64, .low (.var .x 0))], .junk, 16, []⟩⟩]
  callees := [⟨c_half.unit.sig, true⟩]
  data := c_twice.data

def c_twice (d0 : BitVec 64) : BitVec 64 :=
  let v1 : BitVec 64 := c_half d0
  let v2 : BitVec 64 := fadd64 v1 (0x7ff0000000000000#64)
  v2

def c_twice.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  ∃ c0 d0 : BitVec 64,
    Placed img base c_twice.code (fun k => [c0].getD k 0) (fun k => [d0].getD k 0) ∧
    Holds img c_twice.data (fun k => [d0].getD k 0) ∧
    c_half.Loaded img c0

lift_check c_twice c_half

theorem c_twice.correct (img : Mem) (base : BitVec 64) (hl : c_twice.Loaded img base) (s : State)
    (hp : Pre img base 16 s) (d0 : BitVec 64) (h0 : low64 s 0 = d0) :
    ∃ k t, runN k s = some t ∧ low64 t 0 = c_twice d0 ∧ Post 16 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (c_twice.meets hl) [.x d0] hp rfl ⟨h0, trivial⟩).1 _ rfl

