import A64Stave.Plant
import A64Stave.Test.SignJoin

set_option maxRecDepth 100000
set_option linter.constructorNameAsVariable false

open A64Stave A64Run
open Ir (Opnd)

refused_ir old_s_mul_add ir01 (Plant.arg 3 0 (.val 2))
refused_ir old_s_mul_add ir02 (Plant.op 9 (.total .addWrap))
refused_ir old_s_mul_add ir03 (Plant.op 10 (.total .subWrap))
refused_ir old_s_mul_add ir04 (Plant.inst 5 fun i => [{ i with args := [.val 1], tys := [some 1] }])
refused_ir old_s_mul_add ir05 (Plant.term 0 (Plant.ret (.val 9)))
refused_ir old_s_field ir01 (Plant.arg 2 1 (.int 41 (some 0)))
refused_ir old_s_field ir02 (Plant.arg 4 1 (.int 51 (some 3)))
refused_ir old_s_field ir03 (Plant.inst 4 fun i => [{ i with ty := some 0, args := [.val 2, .int 52 (some 0)], tys := [some 0, some 0] }])
refused_ir old_s_insert ir01 (Plant.arg 2 1 (.int 4294902016 (some 1)))
refused_ir old_s_insert ir02 (Plant.arg 4 1 (.int 9 (some 1)))
refused_ir old_s_pack ir01 (Plant.arg 4 1 (.int 31 (some 0)))
refused_ir old_s_five ir01 (Plant.arg 5 1 (.val 4))
refused_ir old_s_ret8 ir01 (Plant.arg 3 1 (.int 127 (some 0)))
refused_model old_s_mul_add model01 (Plant.head 0 (Plant.bin fun o c x => match x with
  | .bin .mul (.sx a) b => .bin o c (.bin .mul (.low a) b)
  | x => .bin o c x))
refused_model old_s_mul_add model02 (Plant.head 0 (Plant.bin fun _ a b => .bin .sub a b))
refused_model old_s_field model01 (Plant.head 0 (Plant.rhs fun r => match r with
  | .val (.shi .asr a k) => .val (.shi .lsr a k)
  | r => r))
refused_model old_s_pack model01 (Plant.head 0 (Plant.bin fun o a b => match b with
  | .shi s x _ => .bin o a (.shi s x 33)
  | b => .bin o a b))

namespace Ir.Code

abbrev q15With (g : Ir.Fn → Ir.Fn) : Module := Plant.fn signs signs.at.ops.s_q15_typed g

abbrev q15Ok (M : Module) (ts : List Sty) (t : Sty) : Bool := wrapOk M signs.at.ops.s_q15_typed signs.at.ops.s_q15 ts t

theorem typed00 : q15Ok (q15With id) [.i16, .i16] .i16 = true := by kernel_exact (Eq.refl true)
theorem typed01 : q15Ok (q15With (Plant.args 4 List.reverse)) [.i16, .i16] .i16 = false := by kernel_exact (Eq.refl false)
theorem typed02 : q15Ok (q15With (Plant.arg 2 0 (.val 1))) [.i16, .i16] .i16 = false := by kernel_exact (Eq.refl false)
theorem typed03 : q15Ok (q15With (Plant.op 2 (.cast .sat))) [.i16, .i16] .i16 = false := by kernel_exact (Eq.refl false)
theorem typed04 : q15Ok (q15With (Plant.op 4 (.call signs.at.ops.s_insert))) [.i16, .i16] .i16 = false := by kernel_exact (Eq.refl false)
theorem typed05 : q15Ok (q15With (Plant.term 0 (Plant.ret (.val 4)))) [.i16, .i16] .i16 = false := by kernel_exact (Eq.refl false)
theorem typed06 : q15Ok (q15With (Plant.op 5 (.cast .sat))) [.i16, .i16] .i16 = false := by kernel_exact (Eq.refl false)
theorem typed07 : q15Ok (q15With (Plant.args 4 fun _ => [.val 0, .val 3])) [.i16, .i16] .i16 = false := by kernel_exact (Eq.refl false)
theorem typed08 : q15Ok (q15With (Plant.inst 4 fun i => [i, i])) [.i16, .i16] .i16 = false := by kernel_exact (Eq.refl false)
theorem typed09 : q15Ok signs [.u16, .i16] .i16 = false := by kernel_exact (Eq.refl false)
theorem typed10 : q15Ok signs [.i16, .i16] .i8 = false := by kernel_exact (Eq.refl false)
theorem typed11 : q15Ok signs [.i16] .i16 = false := by kernel_exact (Eq.refl false)

end Ir.Code

#print axioms Ir.Code.typed00
#print axioms A64Run.signI_ok
#print axioms A64Run.valX_sound
#print axioms A64Stave.hasSig_of
#print axioms A64Stave.entry_of
#print axioms old_s_q15.joined
#print axioms old_s_q15.bytes_ir
#print axioms old_s_q15.typed
