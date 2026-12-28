import A64Stave.Plant
import A64Stave.Test.FormsJoin

set_option maxRecDepth 100000
set_option linter.constructorNameAsVariable false

open A64 A64Stave A64Run
open Ir (Opnd)

abbrev withWord (u : A64Run.Fn) (i : Nat) (w : BitVec 32) : A64Run.Fn := { u with code := u.code.set i (.word w) }

abbrev withReg (u : A64Run.Fn) (h r : Nat) (v : RV) : A64Run.Fn :=
  { u with heads := u.heads.zipIdx.map fun (t, i) => if i == h then { t with st := { t.st with regs := putR t.st.regs r v } } else t }

theorem old_walk.word00 : (withWord old_walk.unit 6 0xf8008420#32).check old_walk.progs = true := by kernel_exact (Eq.refl true)
theorem old_walk.word01 : (withWord old_walk.unit 6 0xf8010420#32).check old_walk.progs = false := by kernel_exact (Eq.refl false)
theorem old_walk.word02 : (withWord old_walk.unit 6 0xf8008c20#32).check old_walk.progs = false := by kernel_exact (Eq.refl false)
theorem old_walk.word03 : (withWord old_walk.unit 6 0xf8000420#32).check old_walk.progs = false := by kernel_exact (Eq.refl false)
theorem old_walk.word04 : (withWord old_walk.unit 9 0xeb01001f#32).check old_walk.progs = false := by kernel_exact (Eq.refl false)
theorem old_walk.word05 : (withWord old_walk.unit 10 0x54ffff82#32).check old_walk.progs = false := by kernel_exact (Eq.refl false)
theorem old_walk.word06 : (withWord old_walk.unit 2 0x8b2367e2#32).check old_walk.progs = false := by kernel_exact (Eq.refl false)
theorem old_walk.word07 : (withWord old_walk.unit 5 0x910023e1#32).check old_walk.progs = false := by kernel_exact (Eq.refl false)
theorem old_walk.head00 : (withReg old_walk.unit 1 1 (.ptr 0 3 (.var .x 1))).check old_walk.progs = true := by kernel_exact (Eq.refl true)
theorem old_walk.head01 : (withReg old_walk.unit 1 1 (.ptr 0 2 (.var .x 1))).check old_walk.progs = false := by kernel_exact (Eq.refl false)
theorem old_walk.head02 : (withReg old_walk.unit 1 1 (.ptr 8 3 (.var .x 1))).check old_walk.progs = false := by kernel_exact (Eq.refl false)
theorem old_walk.head03 : (withReg old_walk.unit 1 1 (.ptr 0 3 (.var .x 2))).check old_walk.progs = false := by kernel_exact (Eq.refl false)
theorem old_walk.head04 : (withReg old_walk.unit 1 1 (.frame 0)).check old_walk.progs = false := by kernel_exact (Eq.refl false)
theorem old_walk.head05 : (withReg old_walk.unit 1 (vkey 31#5) (.full (.lit 0))).check old_walk.progs = false := by kernel_exact (Eq.refl false)

theorem old_fives.word00 : (withWord old_fives.unit 0 0x4f0004bf#32).check old_fives.progs = true := by kernel_exact (Eq.refl true)
theorem old_fives.word01 : (withWord old_fives.unit 0 0x4f0004df#32).check old_fives.progs = false := by kernel_exact (Eq.refl false)
theorem old_fives.word02 : (withWord old_fives.unit 0 0x4f0024bf#32).check old_fives.progs = false := by kernel_exact (Eq.refl false)
theorem old_fives.word03 : (withWord old_fives.unit 0 0x0f0004bf#32).check old_fives.progs = false := by kernel_exact (Eq.refl false)
theorem old_fives.word04 : (withWord old_fives.unit 0 0xd503201f#32).check old_fives.progs = false := by kernel_exact (Eq.refl false)
theorem old_fives.word05 : (withWord old_fives.unit 4 0x3d8003fe#32).check old_fives.progs = false := by kernel_exact (Eq.refl false)
theorem old_fives.word06 : (withWord old_fives.unit 4 0x3d8007ff#32).check old_fives.progs = false := by kernel_exact (Eq.refl false)
theorem old_fives.word07 : (withWord old_fives.unit 4 0xfd0003ff#32).check old_fives.progs = false := by kernel_exact (Eq.refl false)

theorem old_narrow.word00 : (withWord old_narrow.unit 1 0x4b20a042#32).check old_narrow.progs = true := by kernel_exact (Eq.refl true)
theorem old_narrow.word01 : (withWord old_narrow.unit 1 0x4b202042#32).check old_narrow.progs = false := by kernel_exact (Eq.refl false)
theorem old_narrow.word02 : (withWord old_narrow.unit 1 0x4b208042#32).check old_narrow.progs = false := by kernel_exact (Eq.refl false)
theorem old_narrow.word03 : (withWord old_narrow.unit 1 0x4b20a442#32).check old_narrow.progs = false := by kernel_exact (Eq.refl false)

theorem old_wide.word00 : (withWord old_wide.unit 0 0x8b210003#32).check old_wide.progs = true := by kernel_exact (Eq.refl true)
theorem old_wide.word01 : (withWord old_wide.unit 0 0x8b212003#32).check old_wide.progs = false := by kernel_exact (Eq.refl false)
theorem old_wide.word02 : (withWord old_wide.unit 0 0x8b218003#32).check old_wide.progs = false := by kernel_exact (Eq.refl false)

refused_ir old_walk ir01 (Plant.arg 32 1 (.int 2 (some 0)))
refused_ir old_walk ir02 (Plant.arg 33 1 (.int 1 (some 0)))
refused_ir old_walk ir03 (Plant.term 3 (Plant.edge fun as => as.set 4 (.int 1 (some 1))))
refused_ir old_walk ir04 (Plant.term 3 (Plant.edge fun as => as.set 17 (.int 1 (some 0))))
refused_ir old_fives ir01 (Plant.arg 2 1 (.int 3 (some 0)))
refused_model old_walk model01 (Plant.head 0 (Plant.down 1 (Plant.store fun w s o _ k => .store w s o (.lit 1) k)))
theorem old_walk.unwritten00 : old_walk.unit.check (Plant.head 0 (Plant.down 1 Plant.drop) old_walk.progs) = false := by kernel_exact (Eq.refl false)
theorem old_walk.unwritten01 : check Ir.Code.forms Ir.Code.forms.at.ops.walk old_walk.unit (Plant.head 0 (Plant.down 1 Plant.drop) old_walk.progs) old_walk.cert = true := by kernel_exact (Eq.refl true)
refused_model old_walk model02 (Plant.head 1 (Plant.store fun w s _ v k => .store w s (.shi .lsl (.var .x 1) 2) v k))
refused_model old_walk model03 (Plant.head 1 (Plant.store fun w s _ v k => .store w s (.shi .lsl (.var .x 2) 3) v k))
refused_model old_walk model04 (Plant.head 1 (Plant.down 3 (Plant.cnd fun c => .not c)))
refused_model old_fives model01 (Plant.head 0 (Plant.down 2 (Plant.store fun w s o _ k => .store w s o (.lit 5) k)))
refused_model old_fives model02 (Plant.head 0 (Plant.down 2 Plant.drop))

def writes (r : BitVec 32) : Except A64Run.Stop A64Run.Plan.Lifted :=
  A64Run.Plan.plan [.word (0x6f00e400#32 ||| r), .word 0x52800020#32, .word 0xd65f03c0#32] [] .w []

#guard (List.range 32).all fun r => match writes (BitVec.ofNat 32 r) with
  | .ok l => (r < 8 || 16 ≤ r) && l.u.check l.bodies
  | .error (.badReturn 2 k) => 8 ≤ r && r < 16 && k == 64 + r
  | .error _ => false

#print axioms A64Run.valF_sound
#print axioms A64Run.vecI_ok
#print axioms A64Run.ptrRes_ok
#print axioms A64Run.lift_ok
#print axioms old_walk.word01
