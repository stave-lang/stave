import A64Stave.Plant
import A64Stave.Test.CallCode
import A64Stave.Test.CallIr

set_option maxRecDepth 100000
set_option linter.constructorNameAsVariable false

open A64Stave A64Run
stave_check f_1_3 Ir.Code.call.at.ops.f_1_3
stave_check f_4_19 Ir.Code.call.at.ops.f_4_19 (f_1_3 Ir.Code.call.at.ops.f_1_3)
stave_check f_13_20 Ir.Code.call.at.ops.f_13_20
stave_check f_13_54 Ir.Code.call.at.ops.f_13_54
stave_check f_13_6 Ir.Code.call.at.ops.f_13_6
stave_check f_30_46 Ir.Code.call.at.ops.f_30_46 (f_13_20 Ir.Code.call.at.ops.f_13_20) (f_13_54 Ir.Code.call.at.ops.f_13_54) (f_13_6 Ir.Code.call.at.ops.f_13_6)
#check @f_30_46.ir
#check @f_4_19.quick_ok
#check f_4_19.live
#check f_30_46.live
#print axioms f_4_19.same
#print axioms f_4_19.live
#print axioms f_30_46.same
#print axioms f_30_46.live
open Ir (Opnd)
refused_ir f_30_46 ir01 (Plant.op 4 (.call 4))
refused_ir f_30_46 ir02 (Plant.arg 4 1 (.int 6 (some 0)))
refused_ir f_30_46 ir03 (Plant.arg 4 0 (.val 1))
refused_ir f_30_46 ir04 (Plant.arg 8 0 (.val 0))
refused_ir f_30_46 ir05 (Plant.inst 11 fun _ => [])
refused_ir f_30_46 ir06 (Plant.inst 4 fun i => [i, { i with res := some 40 }])
refused_ir f_30_46 ir07 (Plant.op 4 (.call 5))
refused_ir f_4_19 ir01 (Plant.args 21 fun as => (as.set 0 (.val 7)))
refused_ir f_4_19 ir02 (Plant.arg 24 1 (.val 18))
refused_ir f_4_19 ir03 (Plant.op 21 (.call 1))
refused_ir f_4_19 ir04 (Plant.term 1 (Plant.edge fun as => as.set 5 (.val 3)))
refused_ir f_4_19 ir05 (Plant.inst 21 fun i => [{ i with args := [] }])
refused_model f_30_46 model01 (Plant.head 0 (Plant.down 1 (Plant.call fun w _ as k => .callP w 1 as k)))
refused_model f_30_46 model02 (Plant.head 0 (Plant.down 1 (Plant.call fun w c as k => .callP w c (as.set 1 (.w, .lit 6)) k)))
refused_model f_30_46 model03 (Plant.head 0 (Plant.down 1 (Plant.call fun w c as k => .callT w c as k)))
refused_model f_30_46 model04 (Plant.head 0 (Plant.down 1 (Plant.call fun w c as k => .callP w c (as.drop 1) k)))
refused_model f_30_46 model05 (Plant.head 0 (Plant.down 1 (Plant.call fun w c as k => .callP w c as (.callP w c as k))))
refused_model f_4_19 model01 (Plant.head 1 (Plant.down 6 (Plant.call fun w c as k => .callP w c (as.set 0 (.w, .var .w 2)) k)))
refused_model f_4_19 model02 (Plant.head 1 (Plant.down 6 (Plant.call fun _ c as k => .callP .w c as k)))
refused_model f_4_19 model03 (Plant.head 1 (Plant.down 6 (Plant.call fun w c as k => .callP w (c + 1) as k)))
refused_cert f_30_46 cert01 (fun c => { c with gs := c.gs.reverse })
refused_cert f_30_46 cert02 (fun c => { c with gs := c.gs.take 1 })
