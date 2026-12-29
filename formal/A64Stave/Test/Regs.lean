import A64Stave.Test.RegsCode

set_option autoImplicit false

namespace A64Run.TestRegs

open A64 A64Run

def refused (u : Fn) (ps : List Prog) : Bool := !u.check ps

def stop (u : Fn) : Option Stop :=
  match u.block 0 with
  | .error e => some e
  | .ok _ => none

def slot (u : Fn) (i : Nat) (s : Slot) : Fn := { u with code := u.code.set i s }
def keeps (u : Fn) (f : List Nat → List Nat) : Fn := { u with sig := { u.sig with keep := f u.sig.keep } }
def callee (u : Fn) (f : Sig → Sig) : Fn := { u with callees := u.callees.map fun c => { c with sig := f c.sig } }
def knows (u : Fn) (r : Nat × RV) : Fn := { u with heads := u.heads.map fun h => { h with st := { h.st with regs := h.st.regs ++ [r] } } }

theorem right : [refused r_leaf.unit r_leaf.progs, refused r_args.unit r_args.progs, refused r_half.unit r_half.progs,
    refused r_float.unit r_float.progs, refused r_sum16.unit r_sum16.progs, refused r_zero.unit r_zero.progs,
    refused r_tail.unit r_tail.progs, refused r_cap.unit r_cap.progs, refused r_low.unit r_low.progs,
    refused r_fix.unit r_fix.progs, refused r_lanes.unit r_lanes.progs,
    refused r_mask.unit r_mask.progs].contains true = false := by
  decide +kernel

theorem keep_of_a_written_register : stop (keeps r_leaf.unit (0 :: ·)) = some (.badReturn 1 0) := by decide +kernel
theorem keep_of_a_written_float : stop (keeps r_half.unit (65 :: ·)) = some (.badReturn 2 65) := by decide +kernel
theorem keep_of_a_written_argument : stop (slot r_args.unit 2 (.word 0x0b010001#32)) = some (.badReturn 4 1) := by decide +kernel
theorem keep_through_a_callee : stop (callee (slot r_args.unit 2 (.word 0xd503201f#32)) fun g => { g with keep := g.keep.erase 1 }) = some (.badReturn 4 1) := by
  decide +kernel
theorem argument_not_kept : refused (callee r_args.unit fun g => { g with keep := g.keep.erase 1 }) r_args.progs = true := by decide +kernel
theorem float_not_kept : refused (callee r_float.unit fun g => { g with keep := g.keep.erase 66 }) r_float.progs = true := by decide +kernel
theorem float_in_a_written_register :
    refused (slot (slot r_float.unit 1 (.word 0x1e604001#32)) 3 (.word 0x1e612800#32)) r_float.progs = true := by decide +kernel

theorem claim_of_a_result : refused (knows r_leaf.unit (128, .init 0)) r_leaf.progs = true := by decide +kernel
theorem claim_of_a_bound : refused (knows r_cap.unit (256, .low (.lit 9))) r_cap.progs = true := by decide +kernel
theorem claim_of_a_wide_register : refused (knows r_leaf.unit (1, .full (.lit 0))) r_leaf.progs = true := by decide +kernel

theorem other_low_half : refused { r_sum16.unit with data := [0x4#64, 0x100000004#64] } r_sum16.progs = true := by decide +kernel
theorem other_high_half : refused { r_sum16.unit with data := [0x3#64, 0x4#64] } r_sum16.progs = true := by decide +kernel
theorem half_a_value : stop { r_sum16.unit with data := [0x3#64] } = some (.badData 1) := by decide +kernel
theorem value_shifted_by_eight : stop (slot r_sum16.unit 1 (.loadQ 31 1 1)) = some (.badData 1) := by decide +kernel
theorem page_of_another : stop (slot r_sum16.unit 0 (.page 1 1)) = some (.badData 1) := by decide +kernel
theorem no_page : stop (slot r_sum16.unit 1 (.loadQ 31 2 0)) = some (.badData 1) := by decide +kernel
theorem page_in_sp : stop (slot r_sum16.unit 1 (.loadQ 31 31 0)) = some (.badData 1) := by decide +kernel
theorem eight_bytes_only : refused (slot r_sum16.unit 1 (.loadD 31 1 0)) r_sum16.progs = true := by decide +kernel
theorem sixteen_bytes_without_a_constant : stop (slot r_sum16.unit 1 (.word 0x3dc0003f#32)) = some (.vector 1 0x3dc0003f#32) := by decide +kernel
theorem sum_of_an_unknown : (stop (slot r_sum16.unit 2 (.word 0x5ef1b81f#32))).map Stop.pc = some 4 ∧ refused (slot r_sum16.unit 2 (.word 0x5ef1b81f#32)) r_sum16.progs = true := by
  decide +kernel
theorem sum_not_taken : refused (slot r_sum16.unit 2 (.word 0xd503201f#32)) r_sum16.progs = true := by decide +kernel
theorem negation_of_an_unknown : stop (slot r_zero.unit 1 (.word 0x6ee0f820#32)) = some (.badReturn 2 0) ∧ refused (slot r_zero.unit 1 (.word 0x6ee0f820#32)) r_zero.progs = true := by
  decide +kernel
theorem negation_not_taken : refused (slot r_zero.unit 1 (.word 0xd503201f#32)) r_zero.progs = true := by decide +kernel
theorem sum_for_a_negation : refused (slot r_zero.unit 1 (.word 0x5ef1b800#32)) r_zero.progs = true := by decide +kernel

theorem jump_with_an_open_frame : stop { (slot (slot r_tail.unit 0 (.word 0xd10043ff#32)) 1 (.word 0xd503201f#32)) with
    sig := { r_tail.unit.sig with depth := 16 }, heads := [⟨0, [.w, .w], { (r_tail.unit.heads[0]!).st with sp := 16 }⟩] } = some (.badCall 2) := by decide +kernel
theorem jump_to_a_deeper_frame : stop (callee r_tail.unit fun g => { g with depth := 16 }) = some (.badCall 2) := by decide +kernel
theorem jump_with_another_way_back : stop (slot r_tail.unit 1 (.word 0xaa0103fe#32)) = some (.badCall 2) := by decide +kernel
theorem jump_to_a_callee_that_keeps_less : stop (callee r_tail.unit fun g => { g with keep := g.keep.erase 19 }) = some (.badCall 2) := by decide +kernel
theorem jump_after_a_change : stop (slot r_tail.unit 1 (.word 0xd2800013#32)) = some (.badCall 2) := by decide +kernel
theorem jump_to_another_width : stop (callee r_tail.unit fun g => { g with ret := .x }) = some (.badCall 2) := by decide +kernel
theorem jump_to_a_float_result : stop (callee r_tail.unit fun g => { g with fret := true }) = some (.badCall 2) := by decide +kernel
theorem jump_to_an_inexact_callee : stop (callee r_tail.unit fun g => { g with exact := false }) = some (.badCall 2) := by decide +kernel
theorem jump_to_nothing : stop (slot r_tail.unit 2 (.tail 1)) = some (.badCall 2) := by decide +kernel
theorem call_for_a_jump : refused (slot r_tail.unit 2 (.call 0)) r_tail.progs = true := by decide +kernel

theorem bound_too_large : stop (slot r_cap.unit 0 (.word 0xd364fc21#32)) = some (.unsupported 1 (.logicReg .and_ .x 0#5 1#5 0#5 .lsr 9#6)) := by decide +kernel
theorem bound_lost : stop (slot r_cap.unit 0 (.word 0xd503201f#32)) = some (.unsupported 1 (.logicReg .and_ .x 0#5 1#5 0#5 .lsr 9#6)) := by decide +kernel
theorem shift_of_another_size : refused (slot r_cap.unit 1 (.word 0x8a402820#32)) r_cap.progs = true := by decide +kernel
theorem high_half_unknown : stop (slot r_low.unit 0 (.word 0xd503201f#32)) = some (.unsupported 1 (.logicReg .and_ .x 0#5 0#5 1#5 .lsl 0#6)) := by decide +kernel
theorem or_for_an_and : stop (slot r_low.unit 1 (.word 0xaa010000#32)) = some (.unsupported 1 (.logicReg .orr .x 0#5 0#5 1#5 .lsl 0#6)) := by decide +kernel

theorem another_scale : refused (slot r_fix.unit 0 (.word 0x1e43f400#32)) r_fix.progs = true := by decide +kernel
theorem no_scale : refused (slot r_fix.unit 0 (.word 0x1e630000#32)) r_fix.progs = true := by decide +kernel
theorem signed_scale : stop (slot r_fix.unit 0 (.word 0x1e42f800#32)) = some (.badReturn 1 0) ∧ refused (slot r_fix.unit 0 (.word 0x1e42f800#32)) r_fix.progs = true := by
  decide +kernel
theorem scale_of_an_unknown : stop (slot r_fix.unit 0 (.word 0x1e43f820#32)) = some (.badReturn 1 0) ∧ refused (slot r_fix.unit 0 (.word 0x1e43f820#32)) r_fix.progs = true := by
  decide +kernel

theorem equal_lanes : stop { r_lanes.unit with data := [0x100000001#64, 0x400000001#64] } = some (.unknownValue 7 (.cbnz .x 1#5 0x3#19)) ∧ refused { r_lanes.unit with data := [0x100000001#64, 0x400000001#64] } r_lanes.progs = true := by
  decide +kernel
theorem equal_upper_lanes : stop { r_lanes.unit with data := [0x1#64, 0x400000004#64] } = some (.unknownValue 7 (.cbnz .x 1#5 0x3#19)) ∧ refused { r_lanes.unit with data := [0x1#64, 0x400000004#64] } r_lanes.progs = true := by
  decide +kernel
theorem lanes_not_filled : stop (slot r_lanes.unit 1 (.word 0xd503201f#32)) = some (.unknownValue 7 (.cbnz .x 1#5 0x3#19)) ∧ refused (slot r_lanes.unit 1 (.word 0xd503201f#32)) r_lanes.progs = true := by
  decide +kernel
theorem lanes_not_turned : stop (slot r_lanes.unit 4 (.word 0xd503201f#32)) = some (.unknownValue 7 (.cbnz .x 1#5 0x3#19)) ∧ refused (slot r_lanes.unit 4 (.word 0xd503201f#32)) r_lanes.progs = true := by
  decide +kernel
theorem lanes_turned_twice : stop (slot r_lanes.unit 3 (.word 0x6e205bff#32)) = some (.unknownValue 7 (.cbnz .x 1#5 0x3#19)) ∧ refused (slot r_lanes.unit 3 (.word 0x6e205bff#32)) r_lanes.progs = true := by
  decide +kernel
theorem lanes_of_two_registers : stop (slot r_lanes.unit 5 (.word 0x6ebea7ff#32)) = some (.unknownValue 7 (.cbnz .x 1#5 0x3#19)) ∧ refused (slot r_lanes.unit 5 (.word 0x6ebea7ff#32)) r_lanes.progs = true := by
  decide +kernel
theorem lanes_written_after : stop (slot r_lanes.unit 4 (.word 0x1e6e101f#32)) = some (.unknownValue 7 (.cbnz .x 1#5 0x3#19)) ∧ refused (slot r_lanes.unit 4 (.word 0x1e6e101f#32)) r_lanes.progs = true := by
  decide +kernel
theorem claim_about_lanes : refused (knows r_lanes.unit (351, .low (.lit 2))) r_lanes.progs = true := by decide +kernel

theorem mask_above_for_at_least : refused (slot r_mask.unit 0 (.word 0x7ee1e400#32)) r_mask.progs = true := by decide +kernel
theorem mask_the_other_way_round : refused (slot r_mask.unit 0 (.word 0x7e60e420#32)) r_mask.progs = true := by decide +kernel
theorem mask_not_taken : refused (slot r_mask.unit 0 (.word 0xd503201f#32)) r_mask.progs = true := by decide +kernel
theorem mask_of_an_unknown : stop (slot r_mask.unit 0 (.word 0x7e7fe400#32)) = some (.badReturn 2 0) ∧ refused (slot r_mask.unit 0 (.word 0x7e7fe400#32)) r_mask.progs = true := by
  decide +kernel
theorem mask_of_singles : stop (slot r_mask.unit 0 (.word 0x7e21e400#32)) = some (.badReturn 2 0) ∧ refused (slot r_mask.unit 0 (.word 0x7e21e400#32)) r_mask.progs = true := by
  decide +kernel
theorem mask_is_all_ones : r_mask 0x3ff0000000000000#64 0x3ff0000000000000#64 = 0xffffffffffffffff#64 := by decide +kernel
theorem mask_of_a_nan : r_mask 0x7ff8000000000000#64 0x7ff8000000000000#64 = 0#64 := by decide +kernel

#print axioms r_args.correct
#print axioms r_float.correct
#print axioms r_sum16.correct
#print axioms r_zero.correct
#print axioms r_tail.correct
#print axioms r_cap.correct
#print axioms r_low.correct
#print axioms r_fix.correct
#print axioms r_lanes.correct
#print axioms r_mask.correct
#print axioms fix_ok
#print axioms fixI_ok
#print axioms maskI_ok
#print axioms right
#print axioms dataQ_ok
#print axioms tail_ok

end A64Run.TestRegs
