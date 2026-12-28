import A64Stave.Plant
import A64Stave.Test.HeadsEmptyJoin

set_option maxRecDepth 100000
set_option linter.constructorNameAsVariable false

open A64Stave A64Run
open Ir (Opnd)

refused_ir old_f_8_28 ir01 (Plant.term 5 Plant.turn)
refused_ir old_f_8_28 ir02 (Plant.arg 25 0 (.val 13))
refused_model old_f_8_28 model01 (Plant.head 2 fun _ => .ret (.lit 1))
refused_model old_f_8_28 model02 (Plant.head 1 (Plant.down 3 Plant.swap))
refused_cert old_f_8_28 cert01 (fun c => { c with sites := c.sites.take 1 })

theorem old_f_8_28.words : old_f_8_28.unit.check (Plant.head 2 (fun _ => .ret (.lit 1)) old_f_8_28.progs) = false := by kernel_exact (Eq.refl false)

#print axioms old_f_8_28.model01
