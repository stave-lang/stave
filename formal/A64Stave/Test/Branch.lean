import A64Stave.Plant
import A64Stave.Test.BranchCode
import A64Stave.Test.BranchIr

set_option maxRecDepth 100000
set_option linter.constructorNameAsVariable false

open A64Stave A64Run
stave_check f_17_18 Ir.Code.branch.at.ops.f_17_18
stave_check f_4_44 Ir.Code.branch.at.ops.f_4_44
stave_check f_13_4 Ir.Code.branch.at.ops.f_13_4
stave_check f_0_40 Ir.Code.branch.at.ops.f_0_40
#print axioms f_17_18.same
#print axioms f_4_44.same
#print axioms f_13_4.same
#print axioms f_0_40.same
open Ir (Opnd)
refused_ir f_4_44 ir01 (Plant.term 0 Plant.turn)
refused_ir f_4_44 ir02 (Plant.op 10 (.total .le))
refused_ir f_4_44 ir03 (Plant.arg 14 0 (.val 13))
refused_ir f_4_44 ir04 (Plant.term 1 (Plant.edge fun as => as.set 1 (.val 7)))
refused_ir f_4_44 ir05 (Plant.term 1 (Plant.edge fun as => as.set 0 (.int 0 (some 1))))
refused_ir f_4_44 ir06 (Plant.op 42 (.total .lt))
refused_ir f_4_44 ir07 (Plant.term 2 Plant.turn)
refused_ir f_4_44 ir08 (Plant.term 1 (Plant.goto 2))
refused_ir f_4_44 ir09 (Plant.term 5 (Plant.edge fun as => as.set 1 (.val 2)))
refused_ir f_4_44 ir10 (Plant.term 1 fun _ => .ret (some (.val 8)))
refused_ir f_4_44 ir11 (Plant.params 3 List.reverse)
refused_ir f_4_44 ir12 (Plant.term 0 (Plant.cond (.val 10)))
refused_model f_4_44 model01 (Plant.head 0 (Plant.down 5 Plant.swap))
refused_model f_4_44 model02 (Plant.head 0 (Plant.down 5 (Plant.cnd fun c => match c with | .or a b => .and a b | c => c)))
refused_model f_4_44 model03 (Plant.head 0 (Plant.down 5 (Plant.yes (Plant.jump fun _ as => .jump 0 as))))
refused_model f_4_44 model04 (Plant.head 0 (Plant.down 5 (Plant.yes (Plant.jump fun h as => .jump h (as.set 1 (.x, .var .x 6))))))
refused_model f_4_44 model05 (Plant.head 1 (Plant.bin fun o a _ => .bin o a (.lit 8)))
refused_model f_4_44 model06 (Plant.head 0 (Plant.down 5 (Plant.yes fun _ => .ret (.var .x 7))))
refused_model f_4_44 model07 (Plant.head 0 (Plant.down 5 (Plant.cnd fun c => match c with | .or (.not a) b => .or a b | c => c)))
refused_model f_4_44 model08 (Plant.head 0 (Plant.down 5 (Plant.yes (Plant.jump fun _ as => .jump 2 as))))
refused_model f_4_44 model09 List.reverse
refused_model f_4_44 model10 (Plant.head 1 (Plant.down 2 (Plant.bin fun o a _ => .bin o a (.var .x 0))))
refused_cert f_4_44 cert01 (fun c => { c with sites := c.sites.map fun s => { s with blk := s.blk + 1 } })
refused_cert f_4_44 cert02 (fun c => { c with sites := [] })
