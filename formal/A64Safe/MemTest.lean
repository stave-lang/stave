import A64Safe.OutRow

set_option autoImplicit false
set_option maxRecDepth 100000

namespace A64Safe.MemTest

open A64 A64Run

def unit (args : List Width) (ret : Width) (js : List Nat) (keep depth size : Nat) (code : List (BitVec 32)) (more : List Head := []) : OFn where
  js := js
  room := depth
  u :=
    let regs := args.zipIdx.map fun (w, i) => (i, match w with | .x => RV.full (.var .x i) | .w => RV.low (.var .w i))
    { code := code.map .word
      sig := ⟨args, ret, depth, (List.range (31 - keep)).map (keep + ·) ++ (List.range 8).map (72 + ·), false, [], false⟩
      lo := 0
      size := size
      heads := ⟨0, args, ⟨args.length, regs, .junk, depth, []⟩⟩ :: more
      callees := []
      data := [] }

def one (ms : List Move) (p : Prog) : List Blk := [⟨ms, p⟩]

def wide_then_byte : OFn := unit [.x, .w] .x [0] 2 16 16 [0xd10043ff, 0xf90007e0, 0x39002be1, 0xf94007e0, 0x910043ff, 0xd65f03c0]

theorem wide_then_byte.right : wide_then_byte.check (one [] (.store .x 16 (.lit 8) (.var .x 0) <| .storeN false 16 (.lit 10) (.var .w 1) <|
    .load .x (.lit 8) <| .ret (.var .x 2))) = true := by kernel_rfl

theorem wide_then_byte.old_value : wide_then_byte.check (one [] (.store .x 16 (.lit 8) (.var .x 0) <| .storeN false 16 (.lit 10) (.var .w 1) <|
    .load .x (.lit 8) <| .ret (.var .x 0))) = false := by kernel_rfl

theorem wide_then_byte.no_store : wide_then_byte.check (one [] (.store .x 16 (.lit 8) (.var .x 0) <|
    .load .x (.lit 8) <| .ret (.var .x 2))) = false := by kernel_rfl

theorem wide_then_byte.half : wide_then_byte.check (one [] (.store .x 16 (.lit 8) (.var .x 0) <| .storeN true 16 (.lit 10) (.var .w 1) <|
    .load .x (.lit 8) <| .ret (.var .x 2))) = false := by kernel_rfl

theorem wide_then_byte.beside : wide_then_byte.check (one [] (.store .x 16 (.lit 8) (.var .x 0) <| .storeN false 16 (.lit 11) (.var .w 1) <|
    .load .x (.lit 8) <| .ret (.var .x 2))) = false := by kernel_rfl

def byte_of_wide : OFn := unit [.w] .w [0] 1 16 0 [0xd10043ff, 0xb9000be0, 0x39c027e0, 0x910043ff, 0xd65f03c0]

theorem byte_of_wide.right : byte_of_wide.check (one [] (.bind .w (.val (.bin .and (.shi .lsr (.var .w 0) 8) (.lit 0xff))) <|
    .bind .w (.val (.shi .asr (.shi .lsl (.var .w 1) 24) 24)) <| .ret (.var .w 2))) = true := by kernel_rfl

theorem byte_of_wide.no_sign : byte_of_wide.check (one [] (.bind .w (.val (.bin .and (.shi .lsr (.var .w 0) 8) (.lit 0xff))) <|
    .ret (.var .w 1))) = false := by kernel_rfl

theorem byte_of_wide.other_byte : byte_of_wide.check (one [] (.bind .w (.val (.bin .and (.shi .lsr (.var .w 0) 16) (.lit 0xff))) <|
    .bind .w (.val (.shi .asr (.shi .lsl (.var .w 1) 24) 24)) <| .ret (.var .w 2))) = false := by kernel_rfl

def zone_byte : OFn := unit [.w, .x] .w [0] 2 16 16 [0xd10043ff, 0xa9007fff, 0x92400c21, 0x38216be0, 0x38e16be0, 0x910043ff, 0xd65f03c0]

def zeroed (p : Prog) : Prog := .store .x 16 (.lit 0) (.lit 0) <| .store .x 16 (.lit 8) (.lit 0) p

theorem zone_byte.right : zone_byte.check (one [] (zeroed <| .bind .x (.val (.bin .and (.var .x 1) (.lit 0xf))) <|
    .storeN false 16 (.var .x 2) (.var .w 0) <| .loadN false (.var .x 2) <| .bind .w (.val (.shi .asr (.shi .lsl (.var .w 3) 24) 24)) <|
    .ret (.var .w 4))) = true := by kernel_rfl

theorem zone_byte.no_sign : zone_byte.check (one [] (zeroed <| .bind .x (.val (.bin .and (.var .x 1) (.lit 0xf))) <|
    .storeN false 16 (.var .x 2) (.var .w 0) <| .loadN false (.var .x 2) <| .ret (.var .w 3))) = false := by kernel_rfl

theorem zone_byte.no_mask : zone_byte.check (one [] (zeroed <| .bind .x (.val (.bin .and (.var .x 1) (.lit 0xf))) <|
    .storeN false 16 (.var .x 1) (.var .w 0) <| .loadN false (.var .x 2) <| .bind .w (.val (.shi .asr (.shi .lsl (.var .w 3) 24) 24)) <|
    .ret (.var .w 4))) = false := by kernel_rfl

theorem zone_byte.never_written : zone_byte.check (one [] (.store .x 16 (.lit 0) (.lit 0) <| .bind .x (.val (.bin .and (.var .x 1) (.lit 0xf))) <|
    .storeN false 16 (.var .x 2) (.var .w 0) <| .loadN false (.var .x 2) <| .bind .w (.val (.shi .asr (.shi .lsl (.var .w 3) 24) 24)) <|
    .ret (.var .w 4))) = false := by kernel_rfl

def zone_half : OFn := unit [.w, .x] .w [0] 3 16 16 [0xd10043ff, 0xa9007fff, 0x92400821, 0x910003e2, 0x78217840, 0x78617840, 0x910043ff, 0xd65f03c0]

def zone_half.with (e : E) : List Blk := one [] (zeroed <| .bind .x (.val (.bin .and (.var .x 1) (.lit 7))) <|
  .storeN true 16 e (.var .w 0) <| .loadN true (.shi .lsl (.var .x 2) 1) <| .ret (.var .w 3))

theorem zone_half.right : zone_half.check (zone_half.with (.shi .lsl (.var .x 2) 1)) = true := by kernel_rfl

theorem zone_half.not_scaled : zone_half.check (zone_half.with (.var .x 2)) = false := by kernel_rfl

theorem zone_half.scaled_twice : zone_half.check (zone_half.with (.shi .lsl (.var .x 2) 2)) = false := by kernel_rfl

def swap_index : OFn := unit [.w, .x] .w [0] 3 16 16 [0xd10043ff, 0xa9007fff, 0x92400c21, 0x910003e2, 0x38226820, 0x38616840, 0x910043ff, 0xd65f03c0]

def swap_index.with (e : E) : List Blk := one [] (zeroed <| .bind .x (.val (.bin .and (.var .x 1) (.lit 0xf))) <|
  .storeN false 16 e (.var .w 0) <| .loadN false (.var .x 2) <| .ret (.var .w 3))

theorem swap_index.right : swap_index.check (swap_index.with (.var .x 2)) = true := by kernel_rfl

theorem swap_index.lost : swap_index.check (swap_index.with (.lit 0)) = false := by kernel_rfl

theorem swap_index.scaled : (unit [.w, .x] .w [0] 3 16 16 [0xd10043ff, 0xa9007fff, 0x92400821, 0x910003e2, 0x78227820, 0x78617840, 0x910043ff,
    0xd65f03c0]).check (zone_half.with (.shi .lsl (.var .x 2) 1)) = false := by kernel_rfl

def two_index : OFn := unit [.w, .x] .w [0] 3 16 16 [0xd10043ff, 0xa9007fff, 0x92400021, 0x8b216fe2, 0x8b010842, 0xb9000040, 0xb9400040, 0x910043ff, 0xd65f03c0]

def two_index.with (a b : Nat) : List Blk :=
  let e : E := .bin .add (.shi .lsl (.var .x 2) a) (.shi .lsl (.var .x 2) b)
  one [] (zeroed <| .bind .x (.val (.bin .and (.var .x 1) (.lit 1))) <| .store .w 16 e (.var .w 0) <| .load .w e <| .ret (.var .w 3))

theorem two_index.right : two_index.check (two_index.with 3 2) = true := by kernel_rfl

theorem two_index.one_shift : two_index.check (two_index.with 3 3) = false := by kernel_rfl

theorem two_index.crossed : two_index.check (two_index.with 2 3) = false := by kernel_rfl

def vec_frame : OFn := unit [.x, .x] .x [0] 2 16 0 [0xd10043ff, 0xa90007e0, 0x3dc003e0, 0x3d8003e0, 0xf94007e0, 0x910043ff, 0xd65f03c0]

theorem vec_frame.right : vec_frame.check (one [] (.ret (.var .x 1))) = true := by kernel_rfl

theorem vec_frame.low_half : vec_frame.check (one [] (.ret (.var .x 0))) = false := by kernel_rfl

def half_at : OFn := unit [.x, .x] .w [0] 2 0 0 [0xf100203f, 0x54000062, 0x78e17800, 0xd65f03c0, 0x52800000, 0xd65f03c0]

def half_at.with (no : Nat) (e : E) : List Blk :=
  one [] (.ite (.cmp .ule .x (.lit 8) (.var .x 1)) (.ret (.lit 0)) (.callP .w (outBase + no) [(.x, .bin .add (.var .x 0) e), (.x, .lit 2)] <| .ret (.var .w 2)))

theorem half_at.right : half_at.check (half_at.with 3 (.shi .lsl (.var .x 1) 1)) = true := by kernel_rfl

theorem half_at.not_scaled : half_at.check (half_at.with 3 (.var .x 1)) = false := by kernel_rfl

theorem half_at.other_loads : ((List.range 16).filter fun no => half_at.check (half_at.with no (.shi .lsl (.var .x 1) 1))) = [3] := by kernel_rfl

def vec_move : OFn := unit [.x, .x] .x [2] 2 0 0 [0x3dc00400, 0x3d800420, 0xd65f03c0]

def lowOf (r : Nat) : E := .bin .add (.var .x r) (.lit 0x10)

def highOf (r : Nat) (k : Nat := 8) : E := .bin .add (lowOf r) (.lit k)

def pulls (k : Nat := 8) : List Move := [.load 0 ⟨.x, false, .x⟩ (lowOf 0), .load 0 ⟨.x, false, .x⟩ (highOf 0 k)]

theorem vec_move.right : vec_move.check (one (pulls ++ [.store 1 .x (lowOf 1) .x (.var .x 2), .store 1 .x (highOf 1) .x (.var .x 3)])
    (.ret (.var .x 0))) = true := by kernel_rfl

theorem vec_move.crossed : vec_move.check (one (pulls ++ [.store 1 .x (lowOf 1) .x (.var .x 3), .store 1 .x (highOf 1) .x (.var .x 2)])
    (.ret (.var .x 0))) = false := by kernel_rfl

theorem vec_move.half_store : vec_move.check (one (pulls ++ [.store 1 .x (lowOf 1) .x (.var .x 2)]) (.ret (.var .x 0))) = false := by kernel_rfl

theorem vec_move.half_load : vec_move.check (one [.load 0 ⟨.x, false, .x⟩ (lowOf 0), .store 1 .x (lowOf 1) .x (.var .x 2)] (.ret (.var .x 0))) = false := by
  kernel_rfl

theorem vec_move.near : vec_move.check (one (pulls 4 ++ [.store 1 .x (lowOf 1) .x (.var .x 2), .store 1 .x (highOf 1) .x (.var .x 3)])
    (.ret (.var .x 0))) = false := by kernel_rfl

def swap_in : OFn := unit [.x, .w] .w [1] 2 0 0 [0xb8e18000, 0xd65f03c0]

def word : Pull := ⟨.w, false, .w⟩

theorem swap_in.right : swap_in.check (one [.load 0 word (.var .x 0), .store 0 .w (.var .x 0) .w (.var .w 1)] (.ret (.var .w 2))) = true := by kernel_rfl

theorem swap_in.kept : swap_in.check (one [.load 0 word (.var .x 0), .store 0 .w (.var .x 0) .w (.var .w 2)] (.ret (.var .w 2))) = false := by kernel_rfl

theorem swap_in.new_result : swap_in.check (one [.load 0 word (.var .x 0), .store 0 .w (.var .x 0) .w (.var .w 1)] (.ret (.var .w 1))) = false := by
  kernel_rfl

theorem swap_in.read_only : swap_in.check (one [.load 0 word (.var .x 0)] (.ret (.var .w 2))) = false := by kernel_rfl

def excl_add : OFn := unit [.x, .w] .w [3, 3] 4 0 0 [0x885ffc02, 0x0b010042, 0x8803fc02, 0x35ffffa3, 0x2a0203e0, 0xd65f03c0]
  [⟨0, [.x, .w], ⟨2, [(0, .full (.var .x 0)), (1, .low (.var .w 1)), (2, .junk), (3, .junk)], .junk, 0, []⟩⟩]

def chosen (old new : E) : E :=
  let m : E := .shi .asr (.bin .or (.var .x 5) (.bin .sub (.lit 0) (.var .x 5))) 31
  .bin .or (.bin .and old m) (.bin .and new (.not m))

def twice (b : Blk) : List Blk := [b, b]

def opened (v : E) : List Move :=
  [.load 0 word (.var .x 0), .bind .w (.val (.bin .add (.var .w 2) (.var .w 1))), .load 2 word (.var .x 0), .free (k := true), .store 2 .w (.var .x 0) .w v]

def closed : Prog := .ite (.cmp .ne .w (.var .x 5) (.lit 0)) (.jump 1 [(.x, .var .x 0), (.w, .var .w 1)]) (.ret (.var .w 3))

theorem excl_add.right : excl_add.check (twice ⟨opened (chosen (.var .w 4) (.var .w 3)), closed⟩) = true := by kernel_rfl

theorem excl_add.always_stored : excl_add.check (twice ⟨opened (.var .w 3), closed⟩) = false := by kernel_rfl

theorem excl_add.status_crossed : excl_add.check (twice ⟨opened (chosen (.var .w 3) (.var .w 4)), closed⟩) = false := by kernel_rfl

theorem excl_add.never_fails : excl_add.check (twice ⟨opened (chosen (.var .w 4) (.var .w 3)), .ret (.var .w 3)⟩) = false := by kernel_rfl

theorem excl_add.no_access : excl_add.check (twice ⟨(opened (chosen (.var .w 4) (.var .w 3))).take 4, closed⟩) = false := by kernel_rfl

def below : OFn :=
  let f := unit [.x, .x] .w [0] 2 32 12 [0xd10083ff, 0x92400821, 0x910033e0, 0x8b010000, 0xf9000fe0, 0xf9400fe0, 0xd1000400, 0xf9000fe0, 0xf9400fe0,
    0x528005a1, 0x39000001, 0x52800000, 0x910083ff, 0xd65f03c0]
  { f with u := { f.u with lo := 12 } }

def below.with (k : Nat) : List Blk :=
  one [] (.bind .x (.val (.bin .and (.var .x 1) (.lit 7))) <| .storeN false 12 (.bin .add (.lit k) (.var .x 2)) (.lit 0x2d) <| .ret (.lit 0))

theorem below.right : below.check (below.with 0xffffffffffffffff) = true := by kernel_rfl

theorem below.cut_to_zero : below.check (below.with 0) = false := by kernel_rfl

theorem below.above : below.check (below.with 1) = false := by kernel_rfl

def pairs : OFn := unit [.x, .x] .x [2] 2 0 0 [0x4c408800, 0x3d800020, 0xd65f03c0]

def eights : Nat → List Move
  | 0 => []
  | n + 1 =>
    let rec at_ : Nat → E
      | 0 => .var .x 0
      | k + 1 => .bin .add (at_ k) (.lit 8)
    eights n ++ [.load 0 ⟨.x, false, .x⟩ (at_ n)]

def pokes (a b : E) : List Move := [.store 1 .x (.var .x 1) .x a, .store 1 .x (.bin .add (.var .x 1) (.lit 8)) .x b]

theorem pairs.right : pairs.check (one (eights 4 ++ [.free (k := false), .free (k := false)] ++ pokes (.var .x 6) (.var .x 7)) (.ret (.var .x 0))) = true := by kernel_rfl

theorem pairs.not_apart : pairs.check (one (eights 4 ++ pokes (.var .x 2) (.var .x 3)) (.ret (.var .x 0))) = false := by kernel_rfl

theorem pairs.named_wrong : pairs.check (one (eights 4 ++ [.free (k := false), .free (k := false)] ++ pokes (.var .x 7) (.var .x 6)) (.ret (.var .x 0))) = false := by kernel_rfl

theorem pairs.half_read : pairs.check (one (eights 2 ++ [.free (k := false), .free (k := false)] ++ pokes (.var .x 4) (.var .x 5)) (.ret (.var .x 0))) = false := by kernel_rfl

def copies : OFn := unit [.x, .x] .x [2] 2 0 0 [0x4ddfc800, 0x3d800020, 0xd65f03c0]

def copies.with (mw : MemWidth) (step ret : Nat) : List Blk :=
  one ([.bind .x (.val (.bin .add (.var .x 0) (.lit step))), .load 0 ⟨mw, false, mw.toWidth⟩ (.var .x 0), .free (k := false), .free (k := false)] ++ pokes (.var .x 4) (.var .x 5))
    (.ret (.var .x ret))

theorem copies.right : copies.check (copies.with .w 4 2) = true := by kernel_rfl

theorem copies.wide : copies.check (copies.with .x 4 2) = false := by kernel_rfl

theorem copies.step : copies.check (copies.with .w 16 2) = false := by kernel_rfl

theorem copies.not_moved : copies.check (copies.with .w 4 0) = false := by kernel_rfl

def says (line text : String) : Bool := 2 ≤ ((OutRow.rowText line).splitOn text).length

#guard says "fn load_past x 1 p8*1 0 3dc00000 9e660000 d65f03c0" "load of 8 bytes at a0 + 8 with a0 -> 8 bytes"
#guard says "fn store_past w 1 p4*3 0 3d800000 d65f03c0" "store of 8 bytes at a0 + 8 with a0 -> 12 bytes"
#guard says "fn swap_past w 2 p4*1 w 0 91001000 b8e18000 d65f03c0" "load of 4 bytes at a0 + 4 with a0 -> 4 bytes"
#guard says "fn excl_past w 2 p4*1 w 0 91001000 885ffc02 8803fc01 35ffffc3 2a0203e0 d65f03c0" "load of 4 bytes at a0 + 4 with a0 -> 4 bytes"
#guard says "fn half_past w 1 p2*2 0 79400800 d65f03c0" "load of 2 bytes at a0 + 4 with a0 -> 4 bytes"
#guard says "fn swap_near w 2 p4*1 w 0 b8e18000 d65f03c0" "[assume one_thread] [assume aligned:atomic]"
#guard !says "fn swap_near w 2 p4*1 w 0 b8e18000 d65f03c0" "input"
#guard !says "fn half_near w 1 p2*3 0 79400800 d65f03c0" "input"

#guard says "fn pairs_past x 2 p4*7 p4*4 0 4c408800 3d800020 d65f03c0" "load of 8 bytes at a0 + 24 with a0 -> 28 bytes"
#guard !says "fn pairs_near x 2 p4*8 p4*4 0 4c408800 3d800020 d65f03c0" "input"
#guard !says "fn filled w 1 w 1 !memset a9be7bfd 910003fd 910043e0 52800001 d2800202 @0 394043e0 a8c27bfd d65f03c0" "input"
#guard says "fn beside w 1 x 0 d100c3ff 92401000 91001000 910023e1 39000020 38206820 f90017e1 f94017e2 39400040 9100c3ff d65f03c0"
  "the area was guessed and the frame goes on beside it, so it decides nothing"
#guard says "fn unwritten w 1 x 0 d100c3ff 92400c00 910023e1 390043e0 38206820 f90017e1 f94017e2 39400040 9100c3ff d65f03c0" "unwritten\tinput"

def twoAreas : List Slot := [0xd10103ff, 0xa90153f3, 0xa9007fff, 0xa9027fff, 0x92400000, 0x910003e1, 0x910083e2, 0xf8207820, 0xf8207840, 0xa94153f3, 0xf94017e0, 0x910103ff, 0xd65f03c0].map .word

#guard ((Plan.plan twoAreas [.x] .x []).toOption).isNone
#guard says "fn twoAreas x 1 x 0 d10103ff a90153f3 a9007fff a9027fff 92400000 910003e1 910083e2 f8207820 f8207840 a94153f3 f94017e0 910103ff d65f03c0" "it decides nothing"
#guard !says "fn twoAreas x 1 x 0 d10103ff a90153f3 a9007fff a9027fff 92400000 910003e1 910083e2 f8207820 f8207840 a94153f3 f94017e0 910103ff d65f03c0" "input"
#guard ((Plan.plan ([0xd10083ff, 0xa9007fff, 0xa9017fff, 0x92400000, 0x910003e1, 0x910043e2, 0xf8207820, 0xf8207840, 0xf94007e0, 0x910083ff, 0xd65f03c0].map .word)
  [.x] .x []).toOption.map fun l => (l.u.lo, l.u.size)) == some (0, 32)

end A64Safe.MemTest
