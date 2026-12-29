import Lean.Elab.Command
import IrAudit.Axioms
import StaveCore
import Checked
import Oracle
import Model
import Calls
import Linear
import Invariants
import Buffers
import Boundary
import Threads
import Joined
import Ir
import IrText
import IrRun
import IrRun.HelloInit
import IrKit
import IrWf
import IrElide
import IrCalls
import IrArms
import IrBase
import IrMem
import IrScalar
import IrLoops
import IrLate
import IrDrop
import IrCode
import IrGate
import SrcOps
import StaveOwn
import StaveExtracted
import StaveSpecs
import StaveProofs
import Core
import A64
import A64Leaf
import A64Leaf.Source
import Arm64
import Arm64Test
import X64
import X64Leaf
import X64Leaf.Source
import X64Leaf.Pick
import Leaf.AggLeaf
import Leaf.LowerLeaf
import Leaf.CallAggA64
import Leaf.CallCloseA64
import Leaf.CallOutA64
import Leaf.CloseDuoA64
import Leaf.ReserveA64
import Ptx
import PtxLeaf
import PtxThreads
import Leaf.CloseOutside
import Leaf.CloseDuoTotal
import Leaf.CallLeaf
import Leaf.Reserve
import Leaf.Heeds
import Leaf.CallA64
import Leaf.SlotStartA64
import A64Leaf.SlotSound
import X64Leaf.SlotSound
import A64Leaf.SlotLowSound
import X64Leaf.SlotLowSound
import Leaf.CallAbiX64
import Leaf.CallOutX64
import Leaf.CallSlotX64
import Leaf.CallDuoStart
import Leaf.HeedsA64
import Leaf.ProbedA64
import Leaf.CloseStart
import Leaf.CloseSetDuo
import Wasm
import WasmLeaf
import A64Run
import A64Stave
import A64Stave.Test.All
import A64Safe
import A64Safe.Test
import CveLogic

open Lean

namespace Axioms

open IrAudit.Axioms (allowed follow isTheorem isWritten)

def libraries : List Name :=
  [`StaveCore, `Checked, `Oracle, `Model, `Calls, `Linear, `Invariants, `Buffers, `Boundary, `Threads, `Joined,
   `Core, `A64, `A64Leaf, `Arm64, `Arm64Test, `A64Run, `A64Stave, `A64Safe, `X64, `X64Leaf, `Leaf, `Wasm, `WasmLeaf, `IrDrop, `Ptx, `PtxLeaf, `PtxThreads,
   `Ir, `IrText, `IrRun, `IrKit, `IrWf, `IrElide, `IrCalls, `IrArms, `IrBase, `IrMem, `IrScalar, `IrLoops, `IrLate, `IrCode, `IrGate, `SrcOps, `StaveOwn,
   `StaveExtracted, `StaveSpecs, `StaveProofs, `CveLogic]

def requiredTheorems : List Name :=
  [`Ir.eval_fin_sound, `Ir.eval_ask_sound, `Ir.eval_outOfFuel_sound, `Ir.eval_noChoice_sound,
   `Ir.eval_runs_complete, `Ir.eval_fin_complete, `Ir.eval_ask_complete, `Ir.eval_noChoice_complete,
   `Ir.eval_mono,
   `Ir.Code.Mem.Eqv.refl, `Ir.Code.Mem.Eqv.symm, `Ir.Code.Mem.Eqv.trans,
   `Ir.Code.Mem.close_open_eqv, `Ir.Code.Mem.close_write_inside_eqv,
   `Ir.Code.Mem.write_byte_outside, `Ir.Code.Mem.write_byte_at, `Ir.Code.Mem.write_holds,
   `Ir.Code.Step.silent_at, `Ir.Code.Step.silent_all,
   `Ir.Code.Step.br_ok, `Ir.Code.Step.cbr_ok, `Ir.Code.Step.slot_ok,
   `Ir.Code.Step.ret_top, `Ir.Code.Step.ret_pop,
   `Ir.Code.Step.load_ok, `Ir.Code.Step.load_holds_indep, `Ir.Code.Step.load_u8,
   `Ir.Code.Ends.load_wrong, `Ir.Code.Step.store_ok, `Ir.Code.Ends.store_wrong,
   `Ir.Code.Step.checkBounds_ok, `Ir.Code.Ends.checkBounds_trap,
   `Ir.Code.Ends.panic, `Ir.Code.Ends.arith_trap, `Ir.Code.Ends.unreachable_wrong,
   `Ir.Code.Runs.frame, `Ir.Code.Ends.with_dest,
   `Ir.Code.Runs.call_ret, `Ir.Code.Ends.call_trap, `Ir.Code.Ends.call_overflow,
   `Ir.Code.Step.call_extern, `Ir.Code.Must.call_spec, `Ir.Code.Must.back_ret,
   `Ir.Code.Runs.loop_nat, `Ir.Code.Runs.loop_trap_nat,
   `Ir.Code.Must.loop_wf, `Ir.Code.Must.loop_nat, `Ir.Code.Must.block_loop,
   `Ir.Code.Forever.loop, `Ir.Code.Must.no_trap,
   `Ir.Gives.eval_exists, `Ir.Code.Spec.of_must_slots,
   `Ir.Gate.irproof_sound, `Ir.Gate.irproof_whole, `Ir.Gate.irproof_loaded, `Ir.Gate.irproof_booted, `Ir.Gate.irproof_session,
   `Ir.Gate.loaded_goal, `Ir.Gate.told_whole, `Ir.Gate.told_plain, `Ir.Gate.told_loaded, `Ir.Gate.told_booted, `Ir.Gate.told_session,
   `Ir.Gate.told_roomed, `Ir.Gate.told_roomed_loaded, `Ir.Gate.steps_right,
   `Ir.Opt.Load.load_goal, `Ir.Opt.Slot.slot_goal, `Ir.Scalar.scalar_goal, `Ir.Loops.loops_goal, `Ir.Late.closed,
   `A64Leaf.checkLeaf_sound_frameless_entry,
   `A64Leaf.checkLeaf_sound_frameless_entry_any_hint,
   `A64Leaf.checkLeaf_sound,
   `A64Leaf.both_ok,
   `A64Leaf.close_goal,
   `A64Leaf.checkLeaf_sound_frameless,
   `A64Leaf.witness_compress_bound_u64_checks,
   `A64Leaf.witness_compress_bound_u64_bad_shift_refused,
   `A64Leaf.witness_compress_bound_u64_sound,
   `A64Leaf.witness_sum_to_u64_checks,
   `A64Leaf.witness_sum_to_u64_bad_loop_refused,
   `A64Leaf.witness_sum_to_u64_sound,
   `A64Leaf.checkMatchPair_ret_sound,
   `A64Leaf.checkMatchPair_trap_sound,
   `A64Leaf.checkLeaf_sound_ret_footprint,
   `A64Leaf.checkLeaf_sound_trap_footprint,
   `A64Leaf.checkLeaf_entry_exists,
   `A64Leaf.symFrameAddrCheck_not_below_sp,
   `A64Leaf.leaf_forever,
   `A64Leaf.leaf_machine_run,
   `A64Leaf.leaf_every_run,
   `A64Leaf.leaf_forever_iff,
   `A64Leaf.Spin.runs_forever,
   `A64Leaf.Spin.returning_code_refused,
   `A64Leaf.WitnessMem.returns,
   `A64Leaf.WitnessMem.traps_on_overflow,
   `A64Leaf.WitnessMem.returns_untouched,
   `A64Leaf.Source.source_sound,
   `A64Leaf.Source.source_sound_mixed,
   `A64Leaf.Source.source_promise,
   `A64Leaf.Source.Pick.returns,
   `A64Leaf.Source.Pick.spoilt,
   `A64Leaf.Agg.checkAgg_sound,
   `A64Leaf.Agg.checkAgg_forever,
   `A64Leaf.Agg.abiOf_leaf,
   `X64Leaf.Agg.checkAgg_sound,
   `X64Leaf.Agg.checkAgg_forever,
   `X64Leaf.Agg.abiOf_leaf,
   `A64Leaf.Agg.checkAgg_ret_footprint,
   `A64Leaf.Agg.checkAgg_trap_footprint,
   `A64Leaf.Agg.checkOut_sound,
   `A64Leaf.Agg.checkOut_forever,
   `A64Leaf.Agg.checkOut_ret_footprint,
   `A64Leaf.Agg.checkOut_trap_footprint,
   `X64Leaf.Agg.checkAgg_ret_footprint,
   `X64Leaf.Agg.checkAgg_trap_footprint,
   `X64Leaf.Agg.checkOut_sound,
   `X64Leaf.Agg.checkOut_forever,
   `X64Leaf.Agg.checkOut_ret_footprint,
   `X64Leaf.Agg.checkOut_trap_footprint,
   `A64Leaf.Agg.checkAgg_run,
   `A64Leaf.Agg.checkOut_run,
   `X64Leaf.Agg.checkAgg_run,
   `X64Leaf.Agg.checkOut_run,
   `A64Leaf.Low.lowWords_sound,
   `A64Leaf.Low.lowWords_forever,
   `A64Leaf.Low.lowOut_sound,
   `A64Leaf.Low.lowOut_forever,
   `A64Leaf.Low.refWords_sound,
   `A64Leaf.Low.refWords_forever,
   `A64Leaf.Low.refOut_sound,
   `A64Leaf.Low.refOut_forever,
   `A64Leaf.Low.lowWords_run,
   `A64Leaf.Low.lowOut_run,
   `A64Leaf.Low.refWords_run,
   `A64Leaf.Low.refOut_run,
   `A64Leaf.Low.checkEvery_ok,
   `X64Leaf.Low.lowWords_sound,
   `X64Leaf.Low.lowWords_forever,
   `X64Leaf.Low.lowOut_sound,
   `X64Leaf.Low.lowOut_forever,
   `X64Leaf.Low.lowWords_run,
   `X64Leaf.Low.lowOut_run,
   `X64Leaf.Low.checkMore_ok,
   `Leaf.Agg.loadBool,
   `Leaf.Agg.words_struct,
   `Leaf.Agg.words_enum,
   `X64Leaf.checkLeafX64_sound,
   `X64Leaf.leaf_forever,
   `X64Leaf.leaf_machine_run,
   `X64Leaf.leaf_every_run,
   `X64Leaf.leaf_forever_iff,
   `X64Leaf.checkLeafX64_ret_footprint,
   `X64Leaf.checkLeafX64_trap_footprint,
   `X64Leaf.checkLeafX64_entry_exists,
   `X64Leaf.accept_goal,
   `X64Leaf.leaf_statements,
   `X64Leaf.Sim.symLoad_not_below_red_zone,
   `X64Leaf.Sim.symStore_not_below_red_zone,
   `X64Leaf.Source.source_sound,
   `X64Leaf.Source.source_sound_mixed,
   `X64Leaf.Source.source_promise,
   `X64Leaf.Source.Pick.holds,
   `X64Leaf.Source.Pick.returns,
   `X64Leaf.Source.Pick.spoilt,
   `X64Leaf.SumBytes.accepted,
   `X64Leaf.SumBytes.signed_compare_refused,
   `X64Leaf.SumBytes.wrong_restore_refused,
   `X64Leaf.SumBytes.returns,
   `X64Leaf.Thread.returns,
   `X64Leaf.Thread.other_word_refused,
   `X64Leaf.Deep.checks,
   `X64Leaf.Deep.leap_refused,
   `X64Leaf.Ends.Spin.runs_forever,
   `X64Leaf.Ends.Spin.returning_code_refused,
   `X64Leaf.Ends.Overflow.traps,
   `X64Leaf.Ends.Overflow.other_kind_refused,
   `X64Leaf.both_ok,
   `X64Leaf.Range.clash_ok,
   `Leaf.close_heard,
   `Leaf.root,
   `Leaf.Duo.duo_total,
   `Leaf.Duo.duo_heard,
   `Leaf.fn_goal_way,
   `Leaf.A.leaf_meets,
   `Leaf.A.reserve_probed,
   `Leaf.A.agg_meets,
   `Leaf.A.out_meets,
   `Leaf.A.all_meets,
   `Leaf.A.turn_out,
   `Leaf.CallA.calls_goal,
   `Leaf.CallA.set_meets,
   `Leaf.DuoA.duo_meets,
   `Leaf.DuoA.duo_runs,
   `Leaf.X.leaf_meets,
   `Leaf.X.leaf_meets_any,
   `Leaf.X.leaf_meets_probed,
   `Leaf.X.accepted_probed,
   `Leaf.X.frame_probed,
   `Leaf.X.reserve_probed,
   `Leaf.X.Prologue.probing_frame,
   `Leaf.X.Prologue.probing_slide,
   `Leaf.X.Prologue.looping_frame,
   `Leaf.X.close_heeds,
   `Leaf.X.Heeds.sole,
   `Leaf.X.Heeds.trace,
   `Leaf.X.Heeds.halts,
   `Leaf.X.Pid.heeds,
   `Leaf.X.Bump.heeds,
   `Leaf.X.Pid.loud_refused,
   `Leaf.X.Bump.plain_refused,
   `Leaf.X.turn_call,
   `Leaf.A.turn_call,
   `Leaf.place_free,
   `Leaf.store_wrote,
   `Leaf.load_held,
   `Leaf.X.turn_slots,
   `Leaf.X.copy_leave,
   `Leaf.X.SlotFrame.finish,
   `Leaf.A.turn_slots,
   `Leaf.A.copy_leave,
   `Leaf.A.SlotFrame.leave,
   `Leaf.Once.suite_meets,
   `Leaf.Once.suite_runs,
   `Leaf.CallX.calls_goal,
   `Leaf.CallX.set_meets,
   `Leaf.CallX.abi_same,
   `Leaf.Whole.whole_ways,
   `Leaf.Whole.checked_ret,
   `Leaf.X.all_meets,
   `Leaf.X.turn_out,
   `Leaf.X.turn_kept,
   `Leaf.Duo2.pair_meets,
   `Leaf.Duo2.pair_runs,
   `Leaf.OnceA.suite_meets,
   `Leaf.OnceA.suite_runs,
   `A64Leaf.quadStep_sound,
   `A64Leaf.QuadRun.copy16_moves,
   `A64Leaf.QuadRun.copy32_moves,
   `A64Leaf.QuadRun.loop64_moves,
   `A64Leaf.QuadRun.loopFrame_moves,
   `Leaf.SlotFn.slot_goal,
   `A64Leaf.Slot.slots_sound,
   `A64Leaf.Slot.checkSlots_sound,
   `A64Leaf.Slot.checkFn_ok,
   `A64Leaf.Slot.checkSlotsLow_sound,
   `A64Leaf.Slot.checkLowFn_ok,
   `X64Leaf.Slot.slots_sound,
   `X64Leaf.Slot.checkSlots_sound,
   `X64Leaf.Slot.checkFn_ok,
   `X64Leaf.Slot.checkSlotsLow_sound,
   `X64Leaf.Slot.checkLowFn_ok,
   `Leaf.A.Leave.block,
   `Leaf.A.InFrame.block,
   `Leaf.A.Probed.tight,
   `Leaf.A.frame_probed,
   `Leaf.A.accepted_probed,
   `Leaf.A.Prologue.straight_frame,
   `Leaf.A.Prologue.untouched_refused,
   `Leaf.A.Prologue.looping_frame,
   `Leaf.A.close_heeds,
   `Leaf.A.Heeds.sole,
   `Leaf.A.Heeds.trace,
   `Leaf.A.Heeds.halts,
   `Leaf.A.Pid.heeds,
   `Leaf.A.Pid.loud_refused,
   `Leaf.A.Bump.heeds,
   `Leaf.CloseSet.close_closed,
   `Leaf.CloseSet.close_largest,
   `Leaf.CloseSet.start_ok,
   `Leaf.mute_start,
   `Leaf.loud_sim,
   `Leaf.close_steady,
   `Leaf.CloseX.set_sound,
   `Leaf.CloseX.set_alone,
   `Leaf.CloseX.start_enter,
   `Leaf.CloseX.start_runs,
   `Leaf.CloseA.set_sound,
   `Leaf.CloseA.set_alone,
   `Leaf.CloseA.start_enter,
   `Leaf.CloseA.start_runs,
   `Leaf.CloseA.Duo.duo_meets,
   `Leaf.CloseA.Duo.caller_open,
   `Ptx.read_print,
   `Ptx.read_again,
   `Ptx.ends_one,
   `Ptx.step_kept,
   `Ptx.run_settled,
   `Ptx.whole_call,
   `PtxLeaf.accept_sound,
   `PtxLeaf.check_sound,
   `PtxLeaf.acceptFunc_sound,
   `PtxLeaf.checkFunc_sound,
   `PtxLeaf.data_sound,
   `PtxLeaf.str_declared,
   `PtxThreads.Core.same_memory,
   `PtxThreads.Core.always_ends,
   `PtxThreads.race_any,
   `PtxThreads.Core.out_rule,
   `PtxThreads.Kernel.act_spec,
   `PtxThreads.Kernel.Layout.kernel_memory,
   `PtxThreads.Kernel.Layout.two_barriers,
   `PtxThreads.Kernel.Layout.launch_alone,
   `PtxThreads.Kernel.Layout.launch_total,
   `PtxThreads.Kernel.Layout.launch_ir,
   `PtxThreads.Kernel.Launch.go_same,
   `PtxThreads.Kernel.ById.by_id,
   `PtxThreads.Kernel.ById.by_id_ends,
   `PtxThreads.Reduce.Setup.block_reduce,
   `PtxThreads.Record.Setup.record_same,
   `A64Run.valX_sound,
   `A64Run.valI_bitOp,
   `A64Run.signI_ok,
   `A64Run.vecI_ok,
   `A64Run.ptrRes_ok,
   `A64Run.floatI_ok,
   `A64Run.dmI_ok,
   `A64Run.dataQ_ok,
   `A64Run.tail_ok,
   `A64Run.fixI_ok,
   `A64Run.maskI_ok,
   `A64Run.lift_ok,
   `A64Run.check_of,
   `A64Run.meets_ok,
   `A64Stave.ir_meets,
   `A64Stave.accepted_of,
   `A64Stave.checkF_of,
   `A64Stave.same_of,
   `A64Stave.joined_of,
   `A64Stave.bytes_ir_of,
   `A64Stave.meetsF_of,
   `A64Stave.sameF_of,
   `A64Stave.joined_F,
   `A64Stave.bytes_ir_F,
   `A64Stave.FloatWorld.floats_possible,
   `A64Stave.entry_of,
   `A64Stave.entry_F,
   `A64Stave.refined_joined,
   `A64Stave.refined_bytes,
   `A64Safe.iter_ok,
   `A64Safe.stops,
   `A64Safe.raised_iter,
   `A64Safe.certified_of,
   `A64Safe.quiet,
   `A64Safe.finishes,
   `A64Safe.strict_ok,
   `A64Safe.total_of,
   `A64Safe.strict_all,
   `A64Safe.ends_all,
   `A64Safe.guarded_all,
   `A64Safe.within_of,
   `A64Safe.ends_within_of,
   `A64Safe.shows_of,
   `A64Run.calls_out,
   `A64Run.calls_plain,
   `A64Run.calls_out_g,
   `A64Run.calls_plain_g,
   `A64Safe.clz_bound,
   `A64Safe.stays_in,
   `A64Safe.fine_plain,
   `A64Safe.fine_ask,
   `A64Safe.fine_plain_fields,
   `A64Safe.fine_plain_g,
   `A64Safe.fine_ask_g,
   `A64Safe.fine_plain_fields_g,
   `A64Safe.Fine.ends,
   `A64Safe.Fine.whole,
   `A64Safe.OutTest.hypotheses_can_be_met,
   `A64Safe.stops_run,
   `A64Safe.OutTest.sum.outside,
   `A64Safe.OutTest.callsum.outside,
   `A64Safe.OutTest.offbyone.leaves,
   `Ir.Code.run_gt_int,
   `Ir.Code.run_le_int,
   `Ir.Code.do_sub_u32,
   `Ir.Code.Embed.spec,
   `Ir.Code.Embed.callee,
   `StdNumProof.abs_diff_i32_spec,
   `StdNumProof.abs_diff_u64_gives,
   `StdCmpSpec.windowFitU64_iff,
   `StdCallProof.abs_diff_u64_callee,
   `StdCallProof.is_ascii_digit_callee,
   `IrFormProof.is_alpha_spec,
   `IrFormProof.is_word_byte_gives,
   `CveLogic.silent_implies_logical,
   `CveLogic.Lane1.cve_2022_0492_exhibits_logical_bug,
   `CveLogic.Lane2.cve_2021_3156_exhibits_logical_bug,
   `CveLogic.Lane3.cve_2026_137904_vuln_prog_safe,
   `CveLogic.Lane4.cve_2021_44228_exhibits_logical_bug,
   `CveLogic.Lane5.cve_2018_8611_exhibits_logical_bug,
   `CveLogic.Lane6.cve_2025_38352_exhibits_logical_bug,
   `CveLogic.IrProofs.cve_2022_0492_vuln_ir_violates_spec,
   `CveLogic.IrProofs.cve_2022_0492_fixed_ir_satisfies_spec,
   `CveLogic.IrProofs.cve_2021_3156_vuln_ir_violates_spec,
   `CveLogic.IrProofs.cve_2021_3156_fixed_ir_satisfies_spec,
   `CveLogic.IrProofs.cve_2026_53217_vuln_ir_violates_spec,
   `CveLogic.IrProofs.cve_2026_53217_fixed_ir_satisfies_spec,
   `CveLogic.IrProofs.cve_2021_44228_vuln_ir_violates_spec,
   `CveLogic.IrProofs.cve_2021_44228_fixed_ir_satisfies_spec,
   `CveLogic.IrProofs.cve_2018_8611_vuln_ir_violates_spec,
   `CveLogic.IrProofs.cve_2018_8611_fixed_ir_satisfies_spec,
   `CveLogic.IrProofs.cve_2025_38352_vuln_ir_violates_spec,
   `CveLogic.IrProofs.cve_2025_38352_fixed_ir_satisfies_spec]

run_cmd
  let env ← getEnv
  for nm in requiredTheorems do
    match env.find? nm with
    | none => throwError "missing required theorem: {nm}"
    | some info =>
      unless isTheorem info do throwError "not a theorem: {nm}"
  let mut all : List Name := []
  let mut count : NameMap Nat := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if m.getRoot ∈ libraries then
      for info in d.constants do
        if isTheorem info then
          all := info.name :: all
          if isWritten env info.name then count := count.insert m.getRoot ((count.find? m.getRoot).getD 0 + 1)
  let s := follow env libraries 10000000 all {}
  let bad := s.axioms.filter (· ∉ allowed)
  unless bad.isEmpty do throwError "axioms outside the allowed three: {bad}"
  unless s.hidden.isEmpty do throwError "theorems rest on opaque definitions: {s.hidden}"
  let total := libraries.foldl (fun n l => n + (count.find? l).getD 0) 0
  unless total ≥ 2000 do throwError "only {total} theorems were read"
  logInfo m!"{libraries.map (fun l => (l, (count.find? l).getD 0))}, {total} in all, axioms {s.axioms}, required {requiredTheorems.length} checked: {requiredTheorems}"

end Axioms
