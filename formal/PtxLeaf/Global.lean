import PtxLeaf.Split
set_option autoImplicit false

namespace PtxLeaf

open Ptx (keep Reg SReg Instr Opnd Func Stmt)

def Statics (F : Ir.Fixed) (e : Ptx.Env) (fn : Func) (s : Ptx.State) : Prop :=
  ∀ (k pc : Nat) (d : Reg), fn.body[pc]? = some (Stmt.instr none (.cvta .glob d (.sym (Cx.staticName k)))) →
    ∃ a, s.symbol e (Cx.staticName k) = some a ∧ e.gen .glob a = some (F.staticAddr k)

variable {F : Ir.Fixed} {B : Ir.Tables} {ρ : Rho} {c : Cx} {s0 s : Ptx.State} {m : Ir.Mem} {y : Sy} {e : Ptx.Env}

theorem Statics.same {fn : Func} {t : Ptx.State} (h : Statics F e fn s) (k : t.locals = s.locals) : Statics F e fn t := by
  intro i pc d hb
  obtain ⟨a, a1, a2⟩ := h i pc d hb
  exact ⟨a, by unfold Ptx.State.symbol at a1 ⊢; rw [k]; exact a1, a2⟩

theorem global_ok {i : Ir.Inst} {fill : Ir.Raw} {z : Sy} (N : Statics F e c.fn s0) (h : Rel c s0 ρ m s y) (k : c.global y i = some z) (as : List Ir.Val) :
    ∃ x w u, i.res = some x ∧ Ir.act F B m fill i.op i.ty i.tys as = .val (some w) m ∧ Solo e s u ∧ Rel c s0 (ρ.put x w) m u z := by
  unfold Cx.global at k
  split at k
  · rename_i g x ho hx
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k
    obtain ⟨v, hv, k⟩ := k
    obtain ⟨u, u1, u2⟩ := h.go (e := e) hv
    split at k
    · rename_i d n hb
      split at k
      · rename_i hd
        obtain ⟨rfl, h1, h2⟩ := hd
        cases k
        obtain ⟨a, a1, a2⟩ := (N.same u2.kept.locals) g _ _ hb
        have st : Ptx.run e u (.cvta .glob d (.sym (Cx.staticName g))) = .next (u.setReg d (F.staticAddr g)).advance := by
          simp only [Ptx.run]
          rw [withOpnd_ok (show u.opnd e .u64 (.sym (Cx.staticName g)) = some a from a1), a2]; rfl
        refine ⟨x, .addr (F.staticAddr g), _, hx, by rw [ho]; rfl, u1.trans (.one ((step_at u2.code u2.holds.pc hb h2).trans st)), ?_⟩
        exact (u2.same (same_set _ _ _) (Holds.set u2.holds (x := .k (keep d.cls.bits (F.staticAddr g))) rfl)).put (give_ok u2.holds (by rw [h1]; rfl))
      · cases k
    · cases k
  · cases k

end PtxLeaf
