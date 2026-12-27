import A64Stave.Plant
import A64Stave.Test.FrameCode
import A64Stave.Test.FrameIr

set_option maxRecDepth 100000
set_option linter.constructorNameAsVariable false

open A64Stave A64Run
stave_check f_36_12 Ir.Code.frame.at.ops.f_36_12
stave_check f_63_40 Ir.Code.frame.at.ops.f_63_40
stave_check f_2_19 Ir.Code.frame.at.ops.f_2_19
stave_check f_20_9 Ir.Code.frame.at.ops.f_20_9 (f_2_19 Ir.Code.frame.at.ops.f_2_19)
stave_check f_11_12 Ir.Code.frame.at.ops.f_11_12
stave_check f_32_24 Ir.Code.frame.at.ops.f_32_24 (f_11_12 Ir.Code.frame.at.ops.f_11_12)
#check @f_36_12.ir
#check f_36_12.live
#check f_63_40.live
#check f_20_9.live
#print axioms f_36_12.same
#print axioms f_63_40.same
#print axioms f_20_9.same
#print axioms f_20_9.live
#print axioms f_32_24.same
open Ir (Opnd)
refused_ir f_36_12 ir01 (Plant.arg 14 1 (.int 3685 (some 0)))
refused_ir f_36_12 ir02 (Plant.arg 13 1 (.int 1 (some 1)))
refused_ir f_36_12 ir03 (Plant.arg 14 2 (.int 1 (some 0)))
refused_ir f_36_12 ir04 (Plant.arg 30 0 (.val 16))
refused_ir f_36_12 ir05 (Plant.arg 12 1 (.int 1 (some 1)))
refused_ir f_36_12 ir06 (Plant.arg 30 0 (.val 5))
refused_ir f_36_12 ir07 (Plant.op 13 (.total .ne))
refused_ir f_63_40 ir01 (Plant.arg 37 1 (.val 7))
refused_ir f_63_40 ir02 (Plant.arg 24 1 (.int 7 (some 1)))
refused_ir f_63_40 ir03 (Plant.term 2 (Plant.edge fun as => as.set 5 (.val 36)))
refused_ir f_63_40 ir04 (Plant.arg 21 1 (.int 15 (some 1)))
refused_ir f_20_9 ir01 (Plant.arg 85 1 (.val 81))
refused_ir f_20_9 ir02 (Plant.arg 72 1 (.int 14 (some 1)))
refused_model f_36_12 model01 (Plant.head 0 (Plant.down 6 (Plant.load fun w _ k => .load w (.lit 4) k)))
refused_model f_36_12 model02 (Plant.head 0 (Plant.down 5 (Plant.store fun w s o _ k => .store w s o (.lit 3685) k)))
refused_model f_36_12 model03 (Plant.head 0 (Plant.down 5 Plant.drop))
refused_model f_36_12 model04 (Plant.head 0 (Plant.down 2 Plant.drop))
refused_model f_36_12 model05 (Plant.head 0 (Plant.down 5 (Plant.store fun w s o v k => .store w s (.bin .add o (.lit 4)) v k)))
refused_model f_36_12 model06 (Plant.head 0 (Plant.down 5 (Plant.store fun w s o v k => .store w s (.bin .add o (.lit 32)) v k)))
refused_model f_36_12 model07 (Plant.head 0 (Plant.down 5 (Plant.store fun _ s o v k => .store .x s o v k)))
refused_model f_36_12 model08 (Plant.head 0 (Plant.down 6 (Plant.load fun _ o k => .load .x o k)))
refused_model f_36_12 model09 (Plant.head 0 (Plant.down 5 (Plant.store fun w s o v => Plant.load fun w' o' k => .load w' o' (.store w s o v k))))
refused_model f_36_12 model10 (Plant.head 0 (Plant.down 6 (Plant.load fun w _ k => .load w (.lit 1) k)))
refused_model f_36_12 model11 (Plant.head 0 (Plant.down 5 (Plant.store fun w s _ v k => .store w s (.var .w 0) v k)))
refused_model f_63_40 model01 (Plant.head 0 (Plant.down 3 (Plant.store fun w s _ v k => .store w s (.lit 4) v k)))
refused_model f_63_40 model02 (Plant.head 0 (Plant.down 11 (Plant.load fun w o k => .load w (.bin .add o (.lit 4)) k)))
refused_model f_20_9 model01 (Plant.head 2 (Plant.down 10 Plant.drop))
refused_model f_20_9 model02 (Plant.head 2 (Plant.down 14 (Plant.load fun w _ k => .load w (.lit 16) k)))
refused_cert f_20_9 cert01 (fun c => { c with sites := c.sites.map fun s => { s with cells := s.cells.drop 1 } })
refused_cert f_20_9 cert02 (fun c => { c with sites := c.sites.map fun s => { s with cells := s.cells.map fun x => match x with | .at v => .at (v + 1) | x => x } })
refused_cert f_20_9 cert03 (fun c => { c with sites := c.sites.map fun s => { s with cells := s.cells.map fun _ => .lit 1 } })
refused_cert f_20_9 cert04 (fun c => { c with sites := c.sites.map fun s => { s with cells := s.cells.map fun x => match x with | .off => .at 48 | x => x } })

theorem f_36_12.example (W : Ir.World) (m : Ir.Mem) :
    ∃ r : Nat, Ir.Code.Spec W Ir.Code.frame Ir.Code.frame.at.ops.f_36_12 [.int 0] m fun v n => v = some (.int r) ∧ n = m :=
  ⟨_, (f_36_12.ir W _ m rfl).1 _ f_36_12.live⟩
