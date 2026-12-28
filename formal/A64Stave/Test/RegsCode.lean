import A64Run

set_option autoImplicit false
set_option linter.unusedVariables false

open A64 A64Run

def r_leaf.code : List Slot :=
  [.word 0x11000400#32, .word 0xd65f03c0#32]

def r_leaf.unit : Fn where
  code := r_leaf.code
  sig := ⟨[.w], .w, 0, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.w], ⟨1, [(0, .low (.var .w 0))], .junk, 0, []⟩⟩]
  callees := []

def r_leaf (w0 : BitVec 32) : BitVec 32 :=
  w0 + 1#32

def r_leaf.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base r_leaf.code fun _ => 0

lift_check r_leaf

theorem r_leaf.correct (img : Mem) (base : BitVec 64) (hl : r_leaf.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (w0 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = w0) :
    ∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = r_leaf w0 ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] s t := by
  kernel_exact (correct_of (r_leaf.meets hl) [.w w0] hp rfl ⟨h0, trivial⟩).1 _ rfl

def r_args.code : List Slot :=
  [.word 0xa9bf7bfd#32, .call 0, .word 0xb010000#32, .word 0xa8c17bfd#32, .word 0xd65f03c0#32]

def r_args.unit : Fn where
  code := r_args.code
  sig := ⟨[.w, .w], .w, 16, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.w, .w], ⟨2, [(0, .low (.var .w 0)), (1, .low (.var .w 1)), (129, .init 1)], .junk, 16, []⟩⟩]
  callees := [⟨r_leaf.unit.sig, true⟩]

def r_args (w0 : BitVec 32) (w1 : BitVec 32) : BitVec 32 :=
  let v2 : BitVec 32 := r_leaf w0
  v2 + w1

def r_args.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  ∃ c0 : BitVec 64, Placed img base r_args.code (fun k => [c0].getD k 0) ∧
    r_leaf.Loaded img c0

lift_check r_args r_leaf

theorem r_args.correct (img : Mem) (base : BitVec 64) (hl : r_args.Loaded img base) (s : State)
    (hp : Pre img base 16 s) (w0 : BitVec 32) (w1 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = w0) (h1 : (gpr s 1).setWidth 32 = w1) :
    ∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = r_args w0 w1 ∧ Post 16 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] s t := by
  kernel_exact (correct_of (r_args.meets hl) [.w w0, .w w1] hp rfl ⟨h0, h1, trivial⟩).1 _ rfl

def r_half.code : List Slot :=
  [.word 0x1e6c1001#32, .word 0x1e610800#32, .word 0xd65f03c0#32]

def r_half.unit : Fn where
  code := r_half.code
  sig := ⟨[.x], .x, 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95], true, [64], true⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x], ⟨1, [(64, .low (.var .x 0))], .junk, 0, []⟩⟩]
  callees := []

def r_half (d0 : BitVec 64) : BitVec 64 :=
  let v1 : BitVec 64 := fmul64 d0 (0x3fe0000000000000#64)
  v1

def r_half.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base r_half.code fun _ => 0

lift_check r_half

theorem r_half.correct (img : Mem) (base : BitVec 64) (hl : r_half.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (d0 : BitVec 64) (h0 : low64 s 0 = d0) :
    ∃ k t, runN k s = some t ∧ low64 t 0 = r_half d0 ∧ Post 0 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] s t := by
  kernel_exact (correct_of (r_half.meets hl) [.x d0] hp rfl ⟨h0, trivial⟩).1 _ rfl

def r_float.code : List Slot :=
  [.word 0xa9bf7bfd#32, .word 0x1e604002#32, .call 0, .word 0x1e622800#32, .word 0xa8c17bfd#32,
    .word 0xd65f03c0#32]

def r_float.unit : Fn where
  code := r_float.code
  sig := ⟨[.x], .x, 16, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95], true, [64], true⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x], ⟨1, [(64, .low (.var .x 0))], .junk, 16, []⟩⟩]
  callees := [⟨r_half.unit.sig, true⟩]

def r_float (d0 : BitVec 64) : BitVec 64 :=
  let v1 : BitVec 64 := r_half d0
  let v2 : BitVec 64 := fadd64 v1 d0
  v2

def r_float.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  ∃ c0 : BitVec 64, Placed img base r_float.code (fun k => [c0].getD k 0) ∧
    r_half.Loaded img c0

lift_check r_float r_half

theorem r_float.correct (img : Mem) (base : BitVec 64) (hl : r_float.Loaded img base) (s : State)
    (hp : Pre img base 16 s) (d0 : BitVec 64) (h0 : low64 s 0 = d0) :
    ∃ k t, runN k s = some t ∧ low64 t 0 = r_float d0 ∧ Post 16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] s t := by
  kernel_exact (correct_of (r_float.meets hl) [.x d0] hp rfl ⟨h0, trivial⟩).1 _ rfl

def r_sum16.code : List Slot :=
  [.page 1 0, .loadQ 31 1 0, .word 0x5ef1bbff#32, .word 0x9e6603e1#32, .word 0x8b010000#32,
    .word 0xd65f03c0#32]

def r_sum16.data : List (BitVec 64) :=
  [0x0000000000000003#64, 0x0000000100000004#64]

def r_sum16.unit : Fn where
  code := r_sum16.code
  sig := ⟨[.x], .x, 0, [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x], ⟨1, [(0, .full (.var .x 0))], .junk, 0, []⟩⟩]
  callees := []
  data := r_sum16.data

def r_sum16 (x0 : BitVec 64) : BitVec 64 :=
  x0 + 0x100000007#64

def r_sum16.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  ∃ d0 d1 : BitVec 64,
    Placed img base r_sum16.code (fun _ => 0) (fun k => [d0, d1].getD k 0) ∧
    Holds img r_sum16.data (fun k => [d0, d1].getD k 0)

lift_check r_sum16

theorem r_sum16.correct (img : Mem) (base : BitVec 64) (hl : r_sum16.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (x0 : BitVec 64) (h0 : gpr s 0 = x0) :
    ∃ k t, runN k s = some t ∧ gpr t 0 = r_sum16 x0 ∧ Post 0 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] s t := by
  kernel_exact (correct_of (r_sum16.meets hl) [.x x0] hp rfl ⟨h0, trivial⟩).1 _ rfl

def r_zero.code : List Slot :=
  [.word 0x6f00e400#32, .word 0x6ee0f800#32, .word 0xd65f03c0#32]

def r_zero.unit : Fn where
  code := r_zero.code
  sig := ⟨[], .x, 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95], true, [], true⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [], ⟨0, [], .junk, 0, []⟩⟩]
  callees := []

def r_zero : BitVec 64 :=
  0x8000000000000000#64

def r_zero.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base r_zero.code fun _ => 0

lift_check r_zero

theorem r_zero.correct (img : Mem) (base : BitVec 64) (hl : r_zero.Loaded img base) (s : State)
    (hp : Pre img base 0 s) :
    ∃ k t, runN k s = some t ∧ low64 t 0 = r_zero ∧ Post 0 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] s t := by
  kernel_exact (correct_of (r_zero.meets hl) [] hp rfl trivial).1 _ rfl

def r_tail.code : List Slot :=
  [.word 0x7100043f#32, .word 0x54000048#32, .tail 0, .word 0x52800000#32, .word 0xd65f03c0#32]

def r_tail.unit : Fn where
  code := r_tail.code
  sig := ⟨[.w, .w], .w, 0, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.w, .w], ⟨2, [(0, .low (.var .w 0)), (1, .low (.var .w 1)), (129, .init 1)], .junk, 0, []⟩⟩]
  callees := [⟨r_leaf.unit.sig, true⟩]

def r_tail (w0 : BitVec 32) (w1 : BitVec 32) : BitVec 32 :=
  if (1#32).ult w1 then
    0#32
  else
    let v2 : BitVec 32 := r_leaf w0
    v2

def r_tail.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  ∃ c0 : BitVec 64, Placed img base r_tail.code (fun k => [c0].getD k 0) ∧
    r_leaf.Loaded img c0

lift_check r_tail r_leaf

theorem r_tail.correct (img : Mem) (base : BitVec 64) (hl : r_tail.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (w0 : BitVec 32) (w1 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = w0) (h1 : (gpr s 1).setWidth 32 = w1) :
    ∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = r_tail w0 w1 ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] s t := by
  kernel_exact (correct_of (r_tail.meets hl) [.w w0, .w w1] hp rfl ⟨h0, h1, trivial⟩).1 _ rfl

def r_cap.code : List Slot :=
  [.word 0xd36cfc21#32, .word 0x8a402420#32, .word 0x8a010000#32, .word 0xd65f03c0#32]

def r_cap.unit : Fn where
  code := r_cap.code
  sig := ⟨[.w, .x], .x, 0, [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.w, .x], ⟨2, [(0, .low (.var .w 0)), (1, .full (.var .x 1))], .junk, 0, []⟩⟩]
  callees := []

def r_cap (w0 : BitVec 32) (x1 : BitVec 64) : BitVec 64 :=
  let v2 : BitVec 64 := x1 >>> 44
  (v2 &&& (w0.setWidth 64 >>> 9)) &&& v2

def r_cap.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base r_cap.code fun _ => 0

lift_check r_cap

theorem r_cap.correct (img : Mem) (base : BitVec 64) (hl : r_cap.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (w0 : BitVec 32) (x1 : BitVec 64) (h0 : (gpr s 0).setWidth 32 = w0) (h1 : gpr s 1 = x1) :
    ∃ k t, runN k s = some t ∧ gpr t 0 = r_cap w0 x1 ∧ Post 0 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] s t := by
  kernel_exact (correct_of (r_cap.meets hl) [.w w0, .x x1] hp rfl ⟨h0, h1, trivial⟩).1 _ rfl

def r_low.code : List Slot :=
  [.word 0x2a0103e1#32, .word 0x8a010000#32, .word 0xd65f03c0#32]

def r_low.unit : Fn where
  code := r_low.code
  sig := ⟨[.w, .w], .x, 0, [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.w, .w], ⟨2, [(0, .low (.var .w 0)), (1, .low (.var .w 1))], .junk, 0, []⟩⟩]
  callees := []

def r_low (w0 : BitVec 32) (w1 : BitVec 32) : BitVec 64 :=
  w0.setWidth 64 &&& w1.setWidth 64

def r_low.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base r_low.code fun _ => 0

lift_check r_low

theorem r_low.correct (img : Mem) (base : BitVec 64) (hl : r_low.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (w0 : BitVec 32) (w1 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = w0) (h1 : (gpr s 1).setWidth 32 = w1) :
    ∃ k t, runN k s = some t ∧ gpr t 0 = r_low w0 w1 ∧ Post 0 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] s t := by
  kernel_exact (correct_of (r_low.meets hl) [.w w0, .w w1] hp rfl ⟨h0, h1, trivial⟩).1 _ rfl

def r_fix.code : List Slot :=
  [.word 0x1e43f800#32, .word 0xd65f03c0#32]

def r_fix.unit : Fn where
  code := r_fix.code
  sig := ⟨[.w], .x, 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95], true, [], true⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.w], ⟨1, [(0, .low (.var .w 0)), (128, .init 0)], .junk, 0, []⟩⟩]
  callees := []

def r_fix (w0 : BitVec 32) : BitVec 64 :=
  let v1 : BitVec 64 := f64_of_u32 w0
  let v2 : BitVec 64 := fmul64 v1 (0x3fd0000000000000#64)
  v2

def r_fix.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base r_fix.code fun _ => 0

lift_check r_fix

theorem r_fix.correct (img : Mem) (base : BitVec 64) (hl : r_fix.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (w0 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = w0) :
    ∃ k t, runN k s = some t ∧ low64 t 0 = r_fix w0 ∧ Post 0 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] s t := by
  kernel_exact (correct_of (r_fix.meets hl) [.w w0] hp rfl ⟨h0, trivial⟩).1 _ rfl

def r_lanes.code : List Slot :=
  [.page 1 0, .word 0x4e040c1f#32, .loadQ 30 1 0, .word 0x6ebe8fff#32, .word 0x6e205bff#32,
    .word 0x6ebfa7ff#32, .word 0x9e6603e1#32, .word 0xb5000061#32, .word 0x528000e0#32, .word 0xd65f03c0#32,
    .word 0x52800120#32, .word 0xd65f03c0#32]

def r_lanes.data : List (BitVec 64) :=
  [0x0000000000000001#64, 0x0000000400000001#64]

def r_lanes.unit : Fn where
  code := r_lanes.code
  sig := ⟨[.w], .w, 0, [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.w], ⟨1, [(0, .low (.var .w 0))], .junk, 0, []⟩⟩]
  callees := []
  data := r_lanes.data

def r_lanes (w0 : BitVec 32) : BitVec 32 :=
  if 0xffffffffffffffff#64 != 0#64 then
    9#32
  else
    7#32

def r_lanes.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  ∃ d0 d1 : BitVec 64,
    Placed img base r_lanes.code (fun _ => 0) (fun k => [d0, d1].getD k 0) ∧
    Holds img r_lanes.data (fun k => [d0, d1].getD k 0)

lift_check r_lanes

theorem r_lanes.correct (img : Mem) (base : BitVec 64) (hl : r_lanes.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (w0 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = w0) :
    ∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = r_lanes w0 ∧ Post 0 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] s t := by
  kernel_exact (correct_of (r_lanes.meets hl) [.w w0] hp rfl ⟨h0, trivial⟩).1 _ rfl


def r_mask.code : List Slot :=
  [.word 0x7e61e400#32, .word 0x9e660000#32, .word 0xd65f03c0#32]

def r_mask.unit : Fn where
  code := r_mask.code
  sig := ⟨[.x, .x], .x, 0, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95], true, [64, 65], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x, .x], ⟨2, [(64, .low (.var .x 0)), (65, .low (.var .x 1)), (193, .init 65)], .junk, 0, []⟩⟩]
  callees := []

def r_mask (d0 : BitVec 64) (d1 : BitVec 64) : BitVec 64 :=
  let v2 : BitVec 32 := fcmp64 d0 d1
  let v3 : BitVec 64 := if (v2 != 0#32) && ((v2 == 1#32) || (v2 == 2#32)) then 0xffffffffffffffff#64 else 0#64
  v3

def r_mask.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base r_mask.code fun _ => 0

lift_check r_mask

theorem r_mask.correct (img : Mem) (base : BitVec 64) (hl : r_mask.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (d0 : BitVec 64) (d1 : BitVec 64) (h0 : low64 s 0 = d0) (h1 : low64 s 1 = d1) :
    ∃ k t, runN k s = some t ∧ gpr t 0 = r_mask d0 d1 ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] s t := by
  kernel_exact (correct_of (r_mask.meets hl) [.x d0, .x d1] hp rfl ⟨h0, h1, trivial⟩).1 _ rfl

