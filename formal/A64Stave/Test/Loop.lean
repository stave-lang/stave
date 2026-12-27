import A64Stave.Plant
import A64Stave.Test.LoopCode
import A64Stave.Test.LoopIr

set_option maxRecDepth 100000
set_option linter.constructorNameAsVariable false

open A64Stave A64Run
stave_check f_10_28 Ir.Code.loop.at.ops.f_10_28
stave_check f_14_16 Ir.Code.loop.at.ops.f_14_16 (f_10_28 Ir.Code.loop.at.ops.f_10_28)
stave_check f_23_0 Ir.Code.loop.at.ops.f_23_0
stave_check f_5_31 Ir.Code.loop.at.ops.f_5_31
#print f_23_0.cert
#check @f_23_0.ir
#print axioms f_14_16.same
#print axioms f_23_0.same
#print axioms f_5_31.same
open Ir (Opnd)
refused_ir f_23_0 ir01 (Plant.term 7 (Plant.edge fun as => as.set 4 (.val 30)))
refused_ir f_23_0 ir02 (Plant.term 7 (Plant.edge fun as => as.set 12 (.int 2 (some 0))))
refused_ir f_23_0 ir03 (Plant.op 52 (.total .eq))
refused_ir f_23_0 ir04 (Plant.term 2 (Plant.edge fun as => as.set 4 (.int 1 (some 0))))
refused_ir f_23_0 ir05 (Plant.term 1 (Plant.edge fun as => as.set 12 (.int 1 (some 0))))
refused_ir f_23_0 ir06 (Plant.arg 41 1 (.int 2 (some 0)))
refused_ir f_23_0 ir07 (Plant.term 8 (Plant.edge fun as => as.set 10 (.val 29)))
refused_ir f_23_0 ir08 (Plant.arg 45 1 (.val 40))
refused_ir f_23_0 ir09 (Plant.term 5 Plant.turn)
refused_ir f_23_0 ir10 (Plant.term 3 (Plant.edge fun as => (as.set 1 (.val 15)).set 2 (.val 14)))
refused_ir f_23_0 ir11 (Plant.term 9 (Plant.ret (.val 61)))
refused_ir f_23_0 ir12 (Plant.arg 39 1 (.int 2 (some 0)))
refused_ir f_23_0 ir13 (Plant.term 7 (Plant.goto 4) ∘ Plant.term 7 fun _ => .br ⟨7, []⟩)
refused_model f_23_0 model01 (Plant.head 1 (Plant.down 1 (Plant.bin fun o a _ => .bin o a (.lit 2))))
refused_model f_23_0 model02 (Plant.head 1 (Plant.down 6 (Plant.yes (Plant.jump fun _ as => .jump 2 as))))
refused_model f_23_0 model03 (Plant.head 1 (Plant.down 6 (Plant.cnd fun c => match c with | .cmp _ w a b => .cmp .eq w a b | c => c)))
refused_model f_23_0 model04 (Plant.head 1 (Plant.down 6 (Plant.yes (Plant.jump fun h as => .jump h ((as.set 1 (.x, .var .x 2)).set 2 (.x, .var .x 1))))))
refused_model f_23_0 model05 (Plant.head 0 (Plant.down 8 (Plant.jump fun h as => .jump h (as.set 4 (.w, .lit 1)))))
refused_model f_23_0 model06 (Plant.head 2 Plant.drop)
refused_model f_23_0 model07 (fun ps => match ps with | [a, b, c] => [a, c, b] | ps => ps)
refused_model f_23_0 model08 (Plant.head 1 (Plant.down 6 (Plant.yes (Plant.jump fun _ as => .jump 3 as))))
refused_model f_23_0 model09 (Plant.head 1 (Plant.down 6 (Plant.yes (Plant.jump fun h as => .jump h (as.set 4 (.w, .var .w 4))))))
refused_model f_23_0 model10 (Plant.head 1 (Plant.down 2 (Plant.bin fun _ a b => .bin .sdiv a b)))
refused_cert f_23_0 cert01 (fun c => { c with sites := c.sites.reverse })
refused_cert f_23_0 cert02 (fun c => { c with sites := c.sites.map fun s => { s with blk := 3 } })
refused_cert f_23_0 cert03 (fun c => { c with sites := c.sites.map fun s => { s with locs := s.locs.map fun (v, l) => (v, match l with | .par 1 => .par 2 | l => l) } })
refused_cert f_23_0 cert04 (fun c => { c with sites := c.sites.map fun s => { s with locs := [] } })
refused_cert f_23_0 cert05 (fun c => { c with fuel := 10 })
#check f_23_0.live
#print axioms f_23_0.live

theorem f_23_0.example (W : Ir.World) (m : Ir.Mem) :
    Ir.Code.Spec W Ir.Code.loop Ir.Code.loop.at.ops.f_23_0 [.int 1, .int 1, .int 1] m fun v n => v = some (.int 5557458395043596416) ∧ n = m :=
  (f_23_0.ir W _ m rfl).1 _ f_23_0.live
