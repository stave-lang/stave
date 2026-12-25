import IrElide.Near
import IrKit.Sound
set_option autoImplicit false

namespace Ir.Elide

section
variable {Z : Starts} {W : World} {A B : Module}

def Meets (Z : Starts) (W : World) (A : Module) (u : FnId) (R : List Checked.SumRow) : Prop :=
  ∀ s, From Z W A s → ∀ f, s.frames.head? = some f → ∀ a, A.code f = some (.inl a) → a.op = .call u →
    Met R (a.args.map (opnd W.toFixed A.tab f.env))

theorem names_of {u : FnId} {x : Array Block} {b p : Nat} {k : Block} {i : Inst} (hb : x[b]? = some k) (hi : k.insts[p]? = some i)
    (ho : i.op = .call u) : names u x = true := by
  unfold names
  rw [Array.any_eq_true']
  refine ⟨k, Array.mem_of_getElem? hb, ?_⟩
  rw [Array.any_eq_true']
  exact ⟨i, Array.mem_of_getElem? hi, by rw [ho]; exact beq_self_eq_true _⟩

theorem tight_ok (hA : Fine W A) (held : Steady Z W A) {u : FnId} {gs : List Guard} (h : tight A B u gs = true) :
    shut A u = true ∧ Meets Z W A u (rowsOf B u) := by
  simp only [tight, Bool.and_eq_true] at h
  refine ⟨h.1, fun s from_ f hf a code ho => ?_⟩
  obtain ⟨fine, tracks⟩ := good_from hA from_ f hf
  simp only [Module.code, Module.block?, Option.map_eq_some_iff, Option.bind_eq_some_iff] at code
  obtain ⟨p, ⟨x, hx, hp⟩, hc⟩ := code
  have hi : p.insts[f.pos]? = some a := by
    split at hc
    · rename_i e; cases hc; exact e
    · cases hc
  have small : f.fn < A.fns.size := by
    obtain ⟨z, hz, _⟩ := Option.bind_eq_some_iff.mp hx
    exact fn_small hz
  have := List.all_eq_true.mp h.2 f.fn (List.mem_range.mpr small)
  rw [hx] at this
  simp only [names_of hp hi ho, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at this
  obtain ⟨g, _, hg, k⟩ := this
  unfold guards at k
  split at k
  · cases k
  · rename_i cy hcy
    rw [hg] at hcy
    obtain ⟨bs, V, O⟩ := ready_ok hx hcy
    simp only [Bool.and_eq_true] at k
    have closed : Closed Z W A g.oaths := fun o ho => ⟨List.all_eq_true.mp k.1 o ho, .inr held⟩
    obtain ⟨val, args, σ0, σ, t1, t2, t3⟩ := tracks _ _ _ _ closed V (.inr held)
    have k2 := List.all_eq_true.mp k.2 f.blk (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hp).1)
    rw [hp] at k2
    have k3 := List.all_eq_true.mp k2 f.pos (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hi).1)
    rw [hi] at k3
    simp only [ho, bne_self_eq_false, Bool.false_or, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at k3
    obtain ⟨s', _, ⟨e1, e2⟩, k4⟩ := k3
    refine judged_rows (g := val) O V.model t1 (fun r hr => by cases hr) (s := s') (p := p) (i := a) (by rw [e1]; exact hp) (by rw [e2]; exact hi) k4
      (by rw [e1, e2]; exact t2) t3 fun o ho v hv => ?_
    refine fine.bound p v (by simp only [Module.block?, hx, Option.bind_some]; exact hp) ?_
    simp only [Block.usesAt, hi]
    exact List.mem_flatMap.mpr ⟨o, ho, hv⟩

end

end Ir.Elide
