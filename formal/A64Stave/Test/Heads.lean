import A64Stave.Plant
import A64Stave.Test.HeadsTyped
import A64Stave.Test.HeadsJoin

set_option maxRecDepth 100000
set_option linter.constructorNameAsVariable false

open A64Stave A64Run
open Ir (Opnd)

refused_ir old_f_44_27 ir01 (Plant.arg 20 1 (.int 1 (some 0)))
refused_ir old_f_44_27 ir02 (Plant.arg 15 1 (.int 2 (some 0)))
refused_ir old_f_44_27 ir03 (Plant.arg 19 1 (.int 2 (some 0)))
refused_ir old_f_44_27 ir04 (Plant.args 21 fun
  | [c, a, b] => [c, b, a]
  | as => as)
refused_ir old_f_44_27 ir05 (Plant.arg 14 1 (.int 7 (some 0)))
refused_ir old_f_44_27 ir06 (Plant.arg 21 2 (.float .f64 1))
refused_cert old_f_44_27 cert01 (fun c => { c with wide := false })
refused_marks old_f_44_27 marks01 (fun k => { k with wide := ⟨false, []⟩ })

refused_ir old_f_70_28 ir01 (Plant.term 3 (Plant.edge fun as => as.set 1 (.val 23)))
refused_ir old_f_70_28 ir02 (Plant.term 3 (Plant.edge fun as => as.set 7 (.float .f64 0)))
refused_ir old_f_70_28 ir03 (Plant.term 2 (Plant.edge fun as => as.set 0 (.float .f64 1)))
refused_ir old_f_70_28 ir04 (Plant.term 12 (Plant.edge fun as => as.set 3 (.val 103)))
refused_ir old_f_70_28 ir05 (Plant.arg 155 2 (.val 138))
refused_cert old_f_70_28 cert01 (Plant.cell 1 0 (.hi 137))
refused_cert old_f_70_28 cert02 (Plant.cell 1 1 (.lo 137))
refused_cert old_f_70_28 cert03 (Plant.cell 1 0 (.lo 138))
refused_cert old_f_70_28 cert04 (Plant.cell 1 0 (.at 137))
refused_cert old_f_70_28 cert05 (Plant.cell 1 0 (.lit 0))
refused_cert old_f_70_28 cert06 (fun c => { c with wide := false })
refused_marks old_f_70_28 marks01 (fun k => { k with wide := ⟨false, []⟩ })

refused_ir old_f_50_1 ir01 (Plant.arg 39 0 (.int 1 (some 0)))
refused_ir old_f_50_1 ir02 (Plant.term 2 (Plant.edge fun as => as.set 0 (.int 1 (some 2))))
refused_ir old_f_50_1 ir03 (Plant.term 4 (Plant.edge fun as => as.set 0 (.int 4294967294 (some 2))))
refused_cert old_f_50_1 cert01 (Plant.cell 1 3 (.lit 1))
refused_cert old_f_50_1 cert02 (Plant.loc 1 0 fun l => (l.1, .lit K.u32 0))
refused_cert old_f_50_1 cert03 (Plant.loc 1 0 fun l => (l.1 + 1, l.2))

refused_cert old_f_55_28 cert01 (Plant.zeros 2 [0, 0, 0, 1])
refused_cert old_f_55_28 cert02 (Plant.zeros 2 [0, 0, 4, 0])
refused_cert old_f_55_28 cert03 (Plant.zeros 2 [3, 0, 3, 0])
refused_cert old_f_55_28 cert04 (Plant.loc 1 4 fun l => (l.1, .lit K.u32 2))
refused_cert old_f_55_28 cert05 (Plant.loc 2 0 fun l => (l.1, .same 75))
refused_cert old_f_55_28 cert06 (Plant.cell 1 1 (.lit 1))
refused_cert old_f_55_28 cert07 (Plant.cell 2 0 (.lit 0))

refused_cert old_f_12_57 cert01 (Plant.zeros 2 [])
refused_cert old_f_12_57 cert02 (Plant.zeros 2 [0, 0, 0, 0, 3])
refused_cert old_f_12_57 cert03 (Plant.zeros 2 [0, 0, 0, 1, 2])
refused_cert old_f_12_57 cert04 (Plant.cell 2 0 (.at 117))

refused_ir old_f_13_43 ir01 (Plant.term 1 (Plant.edge List.reverse))
refused_cert old_f_13_43 cert01 (Plant.cell 1 0 (.lit 1))
refused_cert old_f_13_43 cert02 (Plant.loc 1 7 fun l => (l.1, .lit K.u64 1))
refused_cert old_f_13_43 cert03 (Plant.loc 1 0 fun l => (l.1, .same 33))
refused_cert old_f_13_43 cert04 (Plant.loc 1 0 fun l => (l.1, .lit K.u64 0))

refused_cert old_f_45_26 cert01 (Plant.site 3 fun s => { s with locs := s.locs.drop 1 })
refused_cert old_f_45_26 cert02 (Plant.loc 4 0 fun l => (l.1, .same 51))
refused_cert old_f_45_26 cert03 (Plant.loc 2 8 fun l => (l.1, .par 8))
refused_cert old_f_45_26 cert04 (Plant.loc 3 4 fun l => (l.1, .lit K.u32 4))
refused_cert old_f_45_26 cert05 (fun c => { c with gs := [] })

refused_cert old_f_44_53 cert01 (fun c => { c with sites := [] })
refused_cert old_f_44_53 cert02 (Plant.site 1 fun s => { s with blk := s.blk + 1 })

namespace Ir.Code

abbrev fullOk (g : Ir.Fn → Ir.Fn) (ts : List Sty) (t : Sty) : Bool :=
  wrapK (Plant.fn heads1 heads1.at.ops.f_55_28_typed g) heads1.at.ops.f_55_28_typed heads1.at.ops.f_55_28 ts t

abbrev byteOk (g : Ir.Fn → Ir.Fn) (ts : List Sty) (t : Sty) : Bool :=
  wrapK (Plant.fn heads1 heads1.at.ops.f_50_1_typed g) heads1.at.ops.f_50_1_typed heads1.at.ops.f_50_1 ts t

abbrev dblOk (g : Ir.Fn → Ir.Fn) (ts : List Sty) (t : Sty) : Bool :=
  wrapK (Plant.fn heads1 heads1.at.ops.f_12_57_typed g) heads1.at.ops.f_12_57_typed heads1.at.ops.f_12_57 ts t

theorem float00 : fullOk id [.i64, .u64, .f64, .u64] .i64 = true := by kernel_exact (Eq.refl true)
theorem float01 : fullOk id [.i64, .u64, .u64, .u64] .i64 = false := by kernel_exact (Eq.refl false)
theorem float02 : fullOk id [.i64, .u64, .f64, .f64] .i64 = false := by kernel_exact (Eq.refl false)
theorem float03 : fullOk id [.i64, .u64, .f64, .u64] .f64 = false := by kernel_exact (Eq.refl false)
theorem float04 : fullOk (Plant.arg 5 1 (.val 3)) [.i64, .u64, .f64, .u64] .i64 = false := by kernel_exact (Eq.refl false)
theorem float05 : fullOk (Plant.arg 5 2 (.val 1)) [.i64, .u64, .f64, .u64] .i64 = false := by kernel_exact (Eq.refl false)
theorem float06 : fullOk (Plant.arg 5 2 (.float .f64 0)) [.i64, .u64, .f64, .u64] .i64 = false := by kernel_exact (Eq.refl false)
theorem float07 : fullOk (Plant.op 4 (.cast .sat)) [.i64, .u64, .f64, .u64] .i64 = false := by kernel_exact (Eq.refl false)
theorem float08 : byteOk id [.f64] .i8 = true := by kernel_exact (Eq.refl true)
theorem float09 : byteOk id [.u64] .i8 = false := by kernel_exact (Eq.refl false)
theorem float10 : byteOk id [.f64] .u8 = false := by kernel_exact (Eq.refl false)
theorem float11 : byteOk (Plant.term 0 (Plant.ret (.val 1))) [.f64] .i8 = false := by kernel_exact (Eq.refl false)
theorem float12 : dblOk id [.i64] .f64 = true := by kernel_exact (Eq.refl true)
theorem float13 : dblOk id [.i64] .u64 = false := by kernel_exact (Eq.refl false)
theorem float14 : dblOk id [.f64] .f64 = false := by kernel_exact (Eq.refl false)
theorem float15 : wrapOk heads1 heads1.at.ops.f_12_57_typed heads1.at.ops.f_12_57 [.i64] .f64 = false := by kernel_exact (Eq.refl false)

end Ir.Code

#print axioms old_f_44_27.ir01
#print axioms old_f_70_28.marks01
#print axioms Ir.Code.float00
#print axioms A64Stave.entry_F
