import Ir.Step
set_option autoImplicit false

namespace Ir

def ArgsOk (M : Module) (f : FnId) (as : List Val) : Prop :=
  ∃ h, M.head? f = some h ∧ h.params.length = as.length ∧
    ∀ (i t : Nat) (v : Val), h.params[i]? = some t → as[i]? = some v → M.tab.types.ok t v

def Block.defs (b : Block) : List (Vid × Ty) :=
  b.params ++ b.insts.toList.filterMap fun i => match i.res, i.ty with | some r, some t => some (r, t) | _, _ => none

def Module.tyOf (M : Module) (f : FnId) (v : Vid) : Option Ty :=
  (M.body? f).bind fun bs => (bs.toList.flatMap Block.defs).lookup v

def Opnd.uses : Opnd → List Vid | .val v => [v] | _ => []
def Target.uses (t : Target) : List Vid := t.args.flatMap Opnd.uses
def Term.uses : Term → List Vid
  | .br t => t.uses
  | .cbr c t f => c.uses ++ t.uses ++ f.uses
  | .switch c cs d => c.uses ++ cs.flatMap (·.2.uses) ++ d.uses
  | .ret o => (o.map Opnd.uses).getD []
  | .unreachable => []

def Block.usesAt (b : Block) (p : Nat) : List Vid :=
  match b.insts[p]? with
  | some i => i.args.flatMap Opnd.uses
  | none => b.term.uses

structure Frame.Fine (M : Module) (fr : Frame) : Prop where
  typed : ∀ v x t, fr.env[v]? = some x → M.tyOf fr.fn v = some t → M.tab.types.ok t x
  bound : ∀ b v, M.block? fr.fn fr.blk = some b → v ∈ b.usesAt fr.pos → (fr.env[v]?).isSome

theorem act_axis {F : Fixed} {T : Tables} {m : Mem} {fill : Raw} {t : Ty} {tys : List (Option Ty)} {as : List Val} {a : Axis}
    (h : T.types.key t = .int false .w32) : act F T m fill (.axis a) (some t) tys as = .val (some (.int (F.axis a).toNat)) m := by
  show Act.val (some ((T.types.key t).val (F.axis a).toNat)) m = _
  rw [h]
  rfl

end Ir
