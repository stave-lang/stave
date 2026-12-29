import IrGate.Rooms
import IrGate.SoleRun
set_option autoImplicit false

namespace Ir.Gate.Sole

def blend (G : FnId → Bool) (A B : Module) : Module :=
  { B with fns := (Array.range B.fns.size).map fun f => if G f then B.fn? f else A.fn? f }

theorem blend_fn (G : FnId → Bool) (A B : Module) (f : FnId) :
    (blend G A B).fn? f = if f < B.fns.size then (if G f then B.fn? f else A.fn? f) else none := by
  unfold blend Module.fn?
  by_cases h : f < B.fns.size
  · simp only [h, ite_true]
    split <;> simp_all
  · simp [h]

theorem blend_size (G : FnId → Bool) (A B : Module) : (blend G A B).fns.size = B.fns.size := by simp [blend]

theorem fn_past {M : Module} {f : FnId} (h : ¬ f < M.fns.size) : M.fn? f = none := by
  unfold Module.fn?; rw [Array.getElem?_eq_none (Nat.le_of_not_lt h)]; rfl

theorem blend_in {G : FnId → Bool} {A B : Module} {f : FnId} (h : G f = true) : (blend G A B).fn? f = B.fn? f := by
  rw [blend_fn, h]
  by_cases l : f < B.fns.size
  · rw [ite_eq_left l]; rfl
  · rw [ite_eq_right l, fn_past l]

theorem blend_out {G : FnId → Bool} {A B : Module} {f : FnId} (s : A.fns.size = B.fns.size) (h : G f = false) : (blend G A B).fn? f = A.fn? f := by
  rw [blend_fn, h]
  by_cases l : f < B.fns.size
  · rw [ite_eq_left l]; rfl
  · rw [ite_eq_right l, fn_past (s ▸ l)]

structure Part (G : FnId → Bool) (A B C : Module) : Prop where
  tab : B.tab = C.tab
  size : B.fns.size = C.fns.size
  kept : ∀ g, G g = true → B.fn? g = C.fn? g
  back : ∀ g, G g = false → A.fn? g = C.fn? g

theorem blend_part {A B : Module} (G : FnId → Bool) (s : A.fns.size = B.fns.size) : Part G A B (blend G A B) :=
  ⟨rfl, (blend_size G A B).symm, fun _ h => (blend_in h).symm, fun _ h => (blend_out s h).symm⟩

theorem Part.alike {G : FnId → Bool} {A B C : Module} (h : Part G A B C) : Alike G B C :=
  ⟨h.tab, h.size, fun g k => (mix_body (h.kept g k)).1, fun g k => (mix_body (h.kept g k)).2⟩

def Lone (s : Stage) : Prop := ∀ {G : FnId → Bool} {W : World} {A B C : Module}, Fine W A → Fine W C → A.tab = B.tab → A.fns.size = B.fns.size →
  Part G A B C → Closed G B → (∀ g, G g = true → Pair.Agree s.check A B g) → Refines W A C

def Thin (s r : Stage) : Prop := ∀ A B f, Pair.Agree r.check A B f → r.given A B f = [] → Pair.Agree s.check A B f

theorem lone_near {s : Stage} (p : s.Plain) (near : Near s.check) : Lone s := by
  intro G W A B C hA hC tab size part _ ok
  refine p.sound hA hC ⟨tab.trans part.tab, size.trans part.size, fun f => ?_⟩
  cases h : G f with
  | true => exact agree_near near part.tab (part.kept f h) (ok f h)
  | false => exact .inl (mix_body (part.back f h))

theorem part_refines {s : Stage} (l : Lone s) {G : FnId → Bool} {W : World} {A B C : Module} (hA : Fine W A) (hC : Fine W C) (tab : A.tab = B.tab)
    (size : A.fns.size = B.fns.size) (part : Part G A B C) (cl : Closed G B) (ok : ∀ g, G g = true → Pair.Agree s.check A B g) :
    RefinesOn (fun g => G g = true) W A B :=
  (RefinesOn.mono (l hA hC tab size part cl ok) fun _ _ => trivial).trans (alike_refines part.alike cl W)

theorem thin_same {s : Stage} : Thin s s := fun _ _ _ h _ => h

theorem thin_unfit {chk wide : Check} {A B : Module} {f : FnId} (h : Pair.Agree wide A B f) (k : unfit chk A B f = false) : Pair.Agree chk A B f := by
  simp only [unfit, Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at k
  refine k.imp id fun e => ⟨h.elim (fun e => .inr e.1) (·.1), ?_⟩
  cases hc : chk A B f with
  | ok => rfl
  | error => rw [hc] at e; cases e

theorem thin_arms : Thin Arms.spare Arms.spareWide := fun A B f h k => by
  refine thin_unfit h ?_
  have k : (if unfit Arms.spareCheck A B f then [Arms.exact] else []) = [] := k
  cases e : unfit Arms.spareCheck A B f with
  | false => exact e
  | true => rw [e] at k; cases k

theorem thin_scalar : Thin Scalar.firm Scalar.stage := fun A B f h k => by
  refine thin_unfit h ?_
  have k : (if unfit Scalar.plain A B f then [Arms.exact] else []) = [] := k
  cases e : unfit Scalar.plain A B f with
  | false => exact e
  | true => rw [e] at k; cases k

theorem thin_load : Thin (Opt.Stage.strict Opt.Load.stage Opt.Load.sober) Opt.Load.stage := fun A B f h k => h.imp_right fun ⟨a, b⟩ => ⟨a, by
  show Opt.Stage.bare Opt.Load.stage A B f = .ok ()
  unfold Opt.Stage.bare
  rw [k]
  exact b⟩

theorem thin_late : Thin Late.sureStage Late.stage := fun A B f h k => by
  have k : Late.given A B f = [] := k
  unfold Late.given at k
  split at k
  · rename_i e; exact .inl e
  · split at k
    · cases k
    · split at k
      · rename_i e
        refine .inr ⟨h.elim (fun e => .inr e.1) (·.1), ?_⟩
        show Late.judged A B f false = .ok ()
        cases hj : Late.judged A B f false with
        | ok => rfl
        | error => rw [hj] at e; cases e
      · cases k

theorem thin_elide : Thin Elide.stage Elide.wide := fun A B f h k => by
  have k : Elide.given A B f = [] := k
  unfold Elide.given at k
  split at k
  · cases k
  · split at k
    · cases k
    · rename_i e
      exact thin_unfit h (Bool.eq_false_iff.mpr e)

end Ir.Gate.Sole
