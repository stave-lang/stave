import Ptx.ReadModule

namespace Ptx

instance (i : Imm) : Decidable i.good := by unfold Imm.good; split <;> infer_instance
instance (o : Opnd) : Decidable o.good := by unfold Opnd.good; split <;> infer_instance
instance (b : Base) : Decidable b.good := by unfold Base.good; split <;> infer_instance
instance (a : Arg) : Decidable a.good := by unfold Arg.good; split <;> infer_instance
instance (n : Nat) : Decidable (vecOk' n) := by unfold vecOk'; infer_instance
instance (c : Code) : Decidable c.good := by unfold Code.good; split <;> infer_instance
instance (i : Instr) : Decidable i.good := by unfold Instr.good; infer_instance
instance (d : ParamDecl) : Decidable d.good := by unfold ParamDecl.good; infer_instance
instance (i : Init) : Decidable i.good := by unfold Init.good; split <;> infer_instance
instance (s : Stmt) : Decidable s.good := by unfold Stmt.good; split <;> infer_instance
instance (l : Ln) : Decidable l.good := by unfold Ln.good; split <;> infer_instance
instance (h : Head) : Decidable h.good := by unfold Head.good; infer_instance
instance (f : Func) : Decidable f.good := by unfold Func.good; infer_instance
instance (i : Item) : Decidable i.good := by unfold Item.good; split <;> infer_instance
instance (m : Module) : Decidable m.good := by unfold Module.good; infer_instance

end Ptx
