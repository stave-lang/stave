import A64Stave.Plant
import A64Stave.Test.StraightCode
import A64Stave.Test.StraightIr

set_option maxRecDepth 100000
set_option linter.constructorNameAsVariable false

open A64Stave A64Run
stave_check f_6_14 Ir.Code.straight.at.ops.f_6_14
stave_check f_58_27 Ir.Code.straight.at.ops.f_58_27
stave_check f_45_14 Ir.Code.straight.at.ops.f_45_14
#print axioms A64Stave.ir_meets
#print axioms A64Stave.same_of
#print axioms f_6_14.same
#print axioms f_58_27.same
#print axioms f_45_14.same
open Ir (Opnd)
refused_ir f_6_14 ir01 (Plant.op 10 (.total .addWrap))
refused_ir f_6_14 ir02 (Plant.arg 2 1 (.int 16143 (some 0)))
refused_ir f_6_14 ir03 (Plant.args 10 List.reverse)
refused_ir f_6_14 ir04 (Plant.term 0 (Plant.ret (.val 13)))
refused_ir f_6_14 ir05 (Plant.arg 3 0 (.val 1))
refused_ir f_6_14 ir06 (Plant.arg 7 1 (.val 3))
refused_ir f_6_14 ir07 (Plant.args 6 fun as => match as with | [c, a, b] => [c, b, a] | as => as)
refused_ir f_6_14 ir08 (fun x => { Plant.params 0 (fun _ => [(0, 1)]) x with head := { x.head with params := [1] } })
refused_ir f_6_14 ir09 (Plant.op 9 (.arith .mul))
refused_ir f_6_14 ir10 (Plant.term 0 fun _ => .unreachable)
refused_ir f_6_14 ir11 (Plant.inst 11 fun _ => [])
refused_ir f_6_14 ir12 (Plant.arg 7 1 (.int 0 (some 0)))
refused_model f_6_14 model01 (Plant.head 0 (Plant.bin fun _ a b => .bin .sub a b))
refused_model f_6_14 model02 (Plant.head 0 (Plant.down 1 (Plant.bin fun o a _ => .bin o a (.lit 16143))))
refused_model f_6_14 model03 (Plant.head 0 (Plant.down 2 (Plant.bin fun o _ b => .bin o (.var .x 1) b)))
refused_model f_6_14 model04 (Plant.head 0 (Plant.down 3 (Plant.bin fun _ a b => .bin .sdiv a b)))
refused_model f_6_14 model05 (Plant.head 0 (Plant.down 5 Plant.drop))
refused_model f_6_14 model06 (Plant.head 0 (Plant.down 6 fun p => match p with | .bind _ r k => .bind .x r k | p => p))
refused_model f_6_14 model07 (Plant.head 0 (Plant.down 8 fun _ => .ret (.var .w 7)))
refused_model f_6_14 model08 (Plant.head 0 (Plant.down 5 (Plant.bin fun o a b => .bin o (.low a) b)))
#print axioms f_6_14.ir01
