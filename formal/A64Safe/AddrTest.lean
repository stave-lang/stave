import A64Safe.TlsEnd
import A64Safe.MemTest
import A64Safe.SumText

set_option autoImplicit false

namespace A64Safe.AddrTest

open A64 A64Run

def leaf (js : Nat) (code : List Slot) (globs : List Nat) (gmap : List (Nat × Nat × Nat)) (data : List (BitVec 64) := []) : OFn where
  js := [js]
  room := 0
  globs := globs
  gmap := gmap
  u := {
    code := code
    sig := ⟨[], .w, 0, [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], false, [], false⟩
    lo := 0
    size := 0
    heads := [⟨0, [], ⟨0, [], .junk, 0, []⟩⟩]
    callees := []
    data := data }

def own (o : OFn) : List Blk := match o.block 0 with
  | .ok b => [b]
  | .error _ => []

def taken (o : OFn) : Bool := !(own o).isEmpty

def rest : List Slot := [.word 0xb9400401#32, .word 0x52800000#32, .word 0xd65f03c0#32]

def thread : OFn := leaf 4 ([.word 0xd53bd040#32, .tls true 0 0 0, .tls false 0 0 0] ++ rest) [8] [(0, 0, 0)]

theorem thread.checked : thread.checkT (own thread) = true := by kernel_rfl

theorem thread.not_plain : thread.checkG (own thread) = false := by kernel_rfl

theorem thread.two_names : taken (leaf 4 ([.word 0xd53bd040#32, .tls true 0 0 0, .tls false 0 0 1] ++ rest) [8] [(0, 0, 0), (1, 0, 4)]) = false := by kernel_rfl

theorem thread.no_high : taken (leaf 3 ([.word 0xd53bd040#32, .tls false 0 0 0] ++ rest) [8] [(0, 0, 0)]) = false := by kernel_rfl

theorem thread.no_pointer : taken (leaf 3 ([.tls true 0 0 0, .tls false 0 0 0] ++ rest) [8] [(0, 0, 0)]) = false := by kernel_rfl

theorem thread.moved : taken (leaf 5 ([.word 0xd53bd040#32, .tls true 0 0 0, .word 0x91001000#32, .tls false 0 0 0] ++ rest) [8] [(0, 0, 0)]) = false := by kernel_rfl

theorem thread.no_variable : taken (leaf 4 ([.word 0xd53bd040#32, .tls true 0 0 0, .tls false 0 0 0] ++ rest) [8] []) = false := by kernel_rfl

def bytes : List (BitVec 8) := [0x40, 0xd0, 0x3b, 0xd5, 0x00, 0x04, 0x40, 0x91, 0x00, 0x40, 0x00, 0x91]

def start (tp : BitVec 64) : State :=
  { State.empty with pc := 0x1000#64, mem := fun a => bytes[(a - 0x1000#64).toNat]?, sysregs := fun _ => tp }

theorem link_at {tp g : BitVec 64} (h : tpOf (start tp) + (lowAt (start tp) 1 <<< 12) + lowAt (start tp) 2 = g + 0#64) : TlsAt thread.u [g] thread.gmap (start tp) := by
  intro i j rd rn rd' rn' k m off h1 h2 h3
  obtain rfl : i = 1 := by
    rcases i with _ | _ | _ | _ | _ | _ | i <;> first | rfl | simp [thread, leaf, rest] at h1
  obtain rfl : j = 2 := by
    rcases j with _ | _ | _ | _ | _ | _ | j <;> first | rfl | simp [thread, leaf, rest] at h2
  cases h1
  cases List.mem_singleton.1 h3
  exact h

theorem thread.linked : TlsAt thread.u [0x9010#64] thread.gmap (start 0x8000#64) := link_at (by kernel_rfl)

theorem thread.other_thread : ¬ TlsAt thread.u [0x9010#64] thread.gmap (start 0x7000#64) := fun h =>
  absurd (h 1 2 0 0 0 0 0 0 0 rfl rfl List.mem_cons_self) (by decide)

def tail_ : List Slot := [.memLo (.ldr .w false .w) 2 1 2, .word 0x52800000#32, .word 0xd65f03c0#32]

theorem const.beside : taken (leaf 4 ([.page 0 0, .page 1 2, .loadD 0 0 0] ++ tail_) [8] [(2, 0, 0)] [5#64, 6#64]) = true := by kernel_rfl

theorem const.other_page : taken (leaf 4 ([.page 0 1, .page 1 2, .loadD 0 0 0] ++ tail_) [8] [(2, 0, 0)] [5#64, 6#64]) = false := by kernel_rfl

theorem const.global_page : taken (leaf 4 ([.page 0 0, .page 1 2, .loadD 0 1 0] ++ tail_) [8] [(2, 0, 0)] [5#64, 6#64]) = false := by kernel_rfl

def frameAt (k n : Nat) : St := ⟨1, [(9, .frame k), (8, .full (.bin .and (.var .x 0) (.lit n)))], .junk, 0, []⟩

theorem or_.in_line : (orI (frameAt 32 1) (.logicReg .orr .x 10 9 8 .lsl 3)).isSome = true := by kernel_rfl

theorem or_.too_far : orI (frameAt 32 3) (.logicReg .orr .x 10 9 8 .lsl 3) = none := by kernel_rfl

theorem or_.not_on_line : orI (frameAt 40 1) (.logicReg .orr .x 10 9 8 .lsl 3) = none := by kernel_rfl

theorem or_.const : (orI (frameAt 32 1) (.logicImm .orr .x 10 9 1#1 62#6 0#6)).isSome = true := by kernel_rfl

theorem or_.const_carries : orI (frameAt 40 1) (.logicImm .orr .x 10 9 1#1 61#6 0#6) = none := by kernel_rfl

def frameIn (k s n : Nat) : St := ⟨1, [(9, .ptr k s (.bin .and (.var .x 0) (.lit 1))), (8, .full (.bin .and (.var .x 0) (.lit n)))], .junk, 0, []⟩

theorem or_.below_index : (orI (frameIn 32 3 1) (.logicReg .orr .x 10 9 8 .lsl 2)).isSome = true := by kernel_rfl

theorem or_.on_index : orI (frameIn 32 2 1) (.logicReg .orr .x 10 9 8 .lsl 2) = none := by kernel_rfl

theorem or_.tested : (orT ⟨0, 16, 48⟩ ⟨1, [(9, .frame 32), (8, .full (.var .x 0))], .junk, 0, []⟩ (.logicReg .orr .x 10 9 8 .lsl 2)).map (·.1) =
    some (.cmp .ult .x (.var .x 0) (.lit 4)) := by kernel_rfl

theorem or_.no_room : orT ⟨0, 16, 48⟩ ⟨1, [(9, .frame 32), (8, .full (.var .x 0))], .junk, 0, []⟩ (.logicReg .orr .x 10 9 8 .lsl 4) = none := by kernel_rfl

theorem or_.no_bound : orI ⟨1, [(9, .frame 32), (8, .full (.var .x 0))], .junk, 0, []⟩ (.logicReg .orr .x 10 9 8 .lsl 0) = none := by kernel_rfl

def byteOr : String := "fn byteor w 2 p1*8 w 0 d10083ff 6f00e400 92400828 910003e9 38686808 aa080928 52801b29 ad0003e0 1b097c29 b9400108 11000508 4a090100 910083ff d65f03c0 &32:32"

#guard MemTest.says byteOr "outside" && !MemTest.says byteOr "input"

#guard ((OutRow.reqOf byteOr).map fun r => (((OutRow.sumRow r).1.splitOn "input").length, ((OutRow.sumRow r).1.splitOn "too large for it").length)) == some (1, 2)

end A64Safe.AddrTest
