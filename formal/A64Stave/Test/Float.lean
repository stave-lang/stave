import A64Stave.Plant
import A64Stave.Test.FloatJoin
import A64Stave.Test.FloatLoop
import A64Stave.Test.FloatConst

set_option maxRecDepth 100000
set_option linter.constructorNameAsVariable false

open A64Stave A64Run
open Ir (Opnd)

refused_ir old_o_fsub_r order01 (Plant.args 2 List.reverse)
refused_model old_o_fsub_r order02 (Plant.head 0 (Plant.call fun w c as k => .callT w c as.reverse k))
refused_ir old_o_fmadd0 order03 (Plant.args 3 fun _ => [.val 0, .val 1, .val 2])
refused_ir old_o_fmadd0 order04 (Plant.args 3 fun _ => [.val 2, .val 1, .val 0])
refused_ir old_g_callee order05 (Plant.args 5 fun _ => [.val 0, .val 4, .val 2])

refused_ir old_o_scvtf_w round01 (Plant.op 2 (.cast .round))
refused_ir old_o_ucvtf_x round02 (Plant.op 1 (.cast .exact))
refused_ir old_o_ucvtf_x round03 (Plant.op 1 (.cast .sat))
refused_ir old_o_round_x round04 (Plant.op 3 (.cast .round))
refused_ir old_o_round_x round05 (Plant.op 3 (.cast .wrap))

refused_ir old_o_scvtf_w sign01 (Plant.inst 2 fun i => [{ i with args := [.val 0], tys := [some 1] }])
refused_ir old_o_round_x sign02 (Plant.inst 3 fun i => [{ i with ty := some 3 }])
refused_ir old_o_fnmul sign03 (Plant.term 0 (Plant.ret (.val 2)))
refused_ir old_o_fnmul sign04 (Plant.op 3 (.flt .abs))
refused_ir old_o_negsum sign05 (Plant.op 4 (.arith .neg))

refused_ir old_o_fmadd0 split01 (Plant.inst 3 fun i =>
  [{ i with res := some 4, op := .arith .mul, args := [.val 1, .val 2], tys := [some 0, some 0] },
   { i with op := .arith .add, args := [.val 4, .val 0], tys := [some 0, some 0] }])
refused_model old_o_fmadd0 split02 (Plant.head 0 (Plant.call fun w _ as _ =>
  .callT w (fbase + 2) (as.drop 1) (.callT w (fbase + 0) [(.x, .var .x 3), (.x, .var .x 0)] (.ret (.var .x 4)))) )

refused_ir old_c_set_vs nan01 (Plant.op 2 (.total .ge))
refused_ir old_c_set_vs nan02 (Plant.args 5 fun _ => [.val 4, .int 3 (some 1), .int 2 (some 1)])
refused_ir old_c_set_vs nan03 (Plant.args 13 fun _ => [.val 12, .int 1 (some 1), .int 0 (some 1)])
refused_ir old_c_sel_ls nan04 (Plant.args 5 List.reverse)
refused_ir old_c_sel_ls nan05 (Plant.args 13 fun _ => [.val 12, .val 3, .val 2])
refused_ir old_c_sel_ls nan06 (Plant.op 6 (.total .ne))

refused_ir old_k_inf const01 (Plant.arg 1 0 (.float .f64 0xbff0000000000000))
refused_ir old_k_inf const02 (Plant.arg 1 0 (.float .f64 0x4000000000000000))
refused_ir old_k_inf const03 (Plant.arg 1 1 (.float .f64 0x8000000000000000))
refused_ir old_k_inf const04 (Plant.arg 1 0 (.float .f32 0x3ff0000000000000))
refused_ir old_n_nan const05 (Plant.arg 0 0 (.int 0x7ff8000000000122 (some 1)))
refused_ir old_n_nan const06 (Plant.term 0 (Plant.ret (.float .f64 0x7ff8000000000000)))
refused_ir old_n_nan const07 (Plant.arg 2 0 (.val 0))
refused_ir old_n_zero const08 (Plant.term 0 (Plant.ret (.float .f64 0)))
refused_ir old_n_scale const09 (Plant.arg 1 1 (.float .f64 0x3fb999999999999b))

refused_ir old_l_sum loop01 (Plant.args 11 fun _ => [.val 9, .val 9])
refused_ir old_l_sum loop02 (Plant.term 6 (Plant.ret (.val 11)))
refused_ir old_l_sum loop03 (Plant.term 2 (Plant.edge fun as => as.set 1 (.float .f64 0x8000000000000000)))
refused_ir old_l_sum loop04 (Plant.op 10 (.arith .sub))

refused_ir old_g_call call01 (Plant.args 4 fun _ => [.val 1, .val 3, .val 0])
refused_ir old_g_call call02 (Plant.args 4 fun _ => [.val 0, .val 2, .val 1])
refused_ir old_g_ok call03 (Plant.args 3 List.reverse)

namespace Ir.Code

abbrev f32Types : Types :=
  { floats.types with keys := floats.types.keys.push (.float .f32), shapes := floats.types.shapes.push none, lays := floats.types.lays.push ⟨4, 4, []⟩ }

abbrev f32With (g : Fn → Fn) : Module := { Plant.fn floats floats.at.ops.o_fsub_r g with tab := { floats.tables with types := f32Types } }

noncomputable abbrev f32Ok (M : Module) : Bool := checkF M floats.at.ops.o_fsub_r old_o_fsub_r.unit old_o_fsub_r.progs old_o_fsub_r.cert old_o_fsub_r.marks

theorem f32_00 : f32Ok (f32With id) = true := by kernel_exact (Eq.refl true)
theorem f32_01 : f32Ok (f32With (Plant.inst 2 fun i => [{ i with ty := some 6 }])) = false := by kernel_exact (Eq.refl false)
theorem f32_02 : f32Ok (f32With (Plant.inst 2 fun i => [{ i with tys := [some 6, some 6] }])) = false := by kernel_exact (Eq.refl false)
theorem f32_03 : f32Ok (f32With fun x => { Plant.params 0 (fun _ => [(0, 6), (1, 6)]) x with head := { x.head with params := [6, 6] } }) = false := by
  kernel_exact (Eq.refl false)
theorem f32_04 : f32Ok (f32With fun x => { x with head := { x.head with ret := some 6 } }) = false := by kernel_exact (Eq.refl false)

end Ir.Code

abbrev marksOn (ps : List Prog) : Bool := markOk old_o_negsum.unit ps 0 [] [true, true] [3]

theorem marks_00 : marksOn old_o_negsum.progs = true := by kernel_rfl
theorem marks_01 : marksOn [.callT .x (fbase + 0) [(.x, .var .x 0), (.x, .var .x 1)] (.ret (.bin .add (.var .x 2) (.lit 1)))] = false := by kernel_rfl
theorem marks_02 : marksOn [.callT .x (fbase + 0) [(.x, .var .x 0), (.x, .var .x 1)] (.ite (.bit .x (.var .x 2) 63) (.ret (.lit 0)) (.ret (.lit 1)))] = false := by
  kernel_rfl
theorem marks_03 : marksOn [.callT .x (fbase + 9) [(.x, .var .x 0)] (.ret (.var .x 2))] = false := by kernel_rfl
theorem marks_04 : marksOn [.ret (.bin .xor (.var .x 0) (.lit 0x4000000000000000))] = false := by kernel_rfl
theorem marks_05 : markOk old_o_round_x.unit [.ret (.var .x 0)] 0 [] [true, true] [3] = false := by kernel_rfl
theorem marks_06 : markOk old_o_negsum.unit old_o_negsum.progs 0 [] [true, true] [1] = false := by kernel_rfl


noncomputable abbrev callOn (g : List (A64.Width × E) → List (A64.Width × E)) : Bool :=
  markOk old_g_ok.unit (Plant.head 0 (Plant.down 1 (Plant.call fun w c as k => .callT w c (g as) k)) old_g_ok.progs) 1 old_g_ok.marks.callees old_g_ok.marks.loose old_g_ok.marks.heads

theorem marks_07 : callOn id = true := by kernel_rfl
theorem marks_08 : callOn List.reverse = false := by kernel_rfl

#print axioms A64Stave.meetsF_of
#print axioms A64Stave.sameF_of
#print axioms A64Stave.joined_F
#print axioms A64Stave.bytes_ir_F
#print axioms old_o_fmadd0.split01
#print axioms marks_02
#print axioms Ir.Code.f32_01
