import Lean.Elab.Command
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
import Ptx
import PtxLeaf
import PtxThreads
import Leaf.CloseOutside
import Leaf.CloseDuoTotal
import Leaf.CallLeaf
import Leaf.CallA64
import Wasm
import WasmLeaf
import A64Run
import A64Stave
import A64Stave.Test.All
import A64Safe
import A64Safe.Test

open Lean

namespace Axioms

def allowed : List Name := [``propext, ``Quot.sound, ``Classical.choice]

def libraries : List Name :=
  [`StaveCore, `Checked, `Oracle, `Model, `Calls, `Linear, `Invariants, `Buffers, `Boundary, `Threads, `Joined,
   `Core, `A64, `A64Leaf, `Arm64, `Arm64Test, `A64Run, `A64Stave, `A64Safe, `X64, `X64Leaf, `Leaf, `Wasm, `WasmLeaf, `IrDrop, `Ptx, `PtxLeaf, `PtxThreads,
   `Ir, `IrText, `IrRun, `IrKit, `IrWf, `IrElide, `IrCalls, `IrArms, `IrBase, `IrMem, `IrScalar, `IrLoops, `IrLate, `IrCode, `IrGate, `SrcOps, `StaveOwn,
   `StaveExtracted, `StaveSpecs, `StaveProofs]

structure Seen where
  names : NameSet := {}
  axioms : List Name := []
  hidden : List Name := []

def library (env : Environment) (c : Name) : Option Name := do
  let i ← env.getModuleIdxFor? c
  let m ← env.header.moduleNames[i.toNat]?
  let r := m.getRoot
  if r ∈ libraries then some r else none

def follow (env : Environment) : Nat → List Name → Seen → Seen
  | 0, _, s => { s with hidden := `fuel :: s.hidden }
  | _, [], s => s
  | n + 1, c :: cs, s =>
    if s.names.contains c then follow env n cs s
    else
      let s := { s with names := s.names.insert c }
      match env.find? c with
      | none => follow env n cs { s with hidden := c :: s.hidden }
      | some info =>
        let more := info.getUsedConstantsAsSet.toList
        let s := match info with
          | .axiomInfo _ => { s with axioms := c :: s.axioms }
          | .opaqueInfo _ => if (library env c).isSome then { s with hidden := c :: s.hidden } else s
          | _ => s
        follow env n (more ++ cs) s

def isTheorem : ConstantInfo → Bool
  | .thmInfo _ => true
  | _ => false

def isWritten (env : Environment) (c : Name) : Bool :=
  !c.isInternalDetail && !env.isProjectionFn c && (declRangeExt.find? (level := .server) env c).isSome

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
   `Leaf.X.leaf_meets,
   `Leaf.X.turn_call,
   `Leaf.A.turn_call,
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
   `A64Run.signI_ok,
   `A64Run.vecI_ok,
   `A64Run.ptrRes_ok,
   `A64Run.floatI_ok,
   `A64Run.dmI_ok,
   `A64Run.lift_ok,
   `A64Run.meets_ok,
   `A64Stave.ir_meets,
   `A64Stave.same_of,
   `A64Stave.joined_of,
   `A64Stave.bytes_ir_of,
   `A64Stave.meetsF_of,
   `A64Stave.sameF_of,
   `A64Stave.joined_F,
   `A64Stave.bytes_ir_F,
   `A64Stave.FloatWorld.floats_possible,
   `A64Stave.entry_of,
   `A64Stave.refined_joined,
   `A64Stave.refined_bytes,
   `A64Safe.iter_ok,
   `A64Safe.stops,
   `A64Safe.quiet,
   `A64Safe.finishes,
   `A64Safe.strict_ok,
   `A64Safe.total_of,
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
   `IrFormProof.is_word_byte_gives]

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
  let s := follow env 10000000 all {}
  let bad := s.axioms.filter (· ∉ allowed)
  unless bad.isEmpty do throwError "axioms outside the allowed three: {bad}"
  unless s.hidden.isEmpty do throwError "theorems rest on opaque definitions: {s.hidden}"
  let total := libraries.foldl (fun n l => n + (count.find? l).getD 0) 0
  unless total ≥ 2000 do throwError "only {total} theorems were read"
  logInfo m!"{libraries.map (fun l => (l, (count.find? l).getD 0))}, {total} in all, axioms {s.axioms}, required {requiredTheorems.length} checked: {requiredTheorems}"

end Axioms
