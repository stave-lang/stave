import IrElide.Edges
set_option autoImplicit false

namespace Ir.Elide

open Checked Calls

def goalsOf (cx : Cx) (cond : Checked.Opnd) : E Goals :=
  match cx.boolConst cond with
  | some b => let g : Goal := ⟨NZERO, NZERO, if b then W128.zero else W128.neg1⟩; .ok ⟨1, g, g⟩
  | none =>
    match cx.compare cond true with
    | .error e => .error e
    | .ok (rel, ox, oy) =>
      match cx.pair ox oy with
      | .error e => .error e
      | .ok (x, y, _) =>
        if rel = 4 then match leGoal x y W128.zero, leGoal y x W128.zero with
          | .ok g0, .ok g1 => .ok ⟨2, g0, g1⟩
          | _, _ => .error RJ_GOAL
        else if rel = 5 then match decide (ox = oy), leGoal x y W128.one with
          | true, .ok g => .ok ⟨1, g, g⟩
          | _, _ => .error RJ_GOAL
        else match leGoal (if rel % 2 == 0 then x else y) (if rel % 2 == 0 then y else x) (if rel == 0 || rel == 3 then W128.one else W128.zero) with
          | .ok g => .ok ⟨1, g, g⟩
          | .error e => .error e

theorem goalsOf_spec {cx : Cx} {cond : Checked.Opnd} {gs : Goals} (h : goalsOf cx cond = .ok gs) : CondGoals cx cond gs := by
  unfold goalsOf at h
  split at h
  · rename_i b hb; cases h; exact .inl ⟨b, hb, rfl⟩
  · split at h
    · cases h
    · rename_i rel ox oy hc
      split at h
      · cases h
      · rename_i x y ut hp
        refine .inr ⟨rel, ox, oy, x, y, ut, hc, hp, ?_⟩
        split at h
        · rename_i h4
          split at h
          · rename_i g0 g1 e0 e1; cases h; exact .inl ⟨h4, g0, g1, e0, e1, rfl⟩
          · cases h
        · rename_i h4
          split at h
          · rename_i h5
            split at h
            · rename_i g e0 e1; cases h; exact .inr (.inl ⟨h5, of_decide_eq_true e0, g, e1, rfl⟩)
            · cases h
          · rename_i h5
            split at h
            · rename_i g e1; cases h; exact .inr (.inr ⟨h4, h5, g, e1, rfl⟩)
            · cases h

def fine (r : E Unit) : Bool := match r with | .ok _ => true | .error _ => false

theorem fine_ok {r : E Unit} (h : fine r = true) : r = .ok () := by
  cases r with
  | ok u => rfl
  | error e => cases h

def always (cx : Cx) (pf : Prover) (p n0 n1 : Nat) : Bool :=
  match (blockAt cx.bs p).term with
  | .cbr c _ _ _ _ => match goalsOf cx c with
    | .ok gs => fine (pf gs.g0 0 n0 p END) && (gs.n != 2 || fine (pf gs.g1 n0 n1 p END))
    | .error _ => false
  | _ => false

def Always (P : Prog) (C : CallRel) (σ₀ : Checked.Env) (p : Nat) : Prop :=
  ∃ c t ta f fa, (blockAt P.bs p).term = .cbr c t ta f fa ∧
    ∀ σ, Reach P C σ₀ (.run p (blockAt P.bs p).insts.length σ) → condVal P.fn σ c ≠ some false

theorem always_sound {M : Checked.Module} {w : FnWitness} {cx : Cx} {σ₀ : Checked.Env} {C : CallRel} {args : List Checked.Val} (hok : CxOk M w cx)
    (hwf : WF cx.bs) (hpre : cx.assume = true → PreHolds cx w σ₀) (h₀ : Init cx.prog args σ₀) {pf : Prover} (hpf : Right cx C σ₀ pf)
    {p n0 n1 : Nat} (h : always cx pf p n0 n1 = true) : Always cx.prog C σ₀ p := by
  unfold always at h
  split at h
  · rename_i c t ta f fa ht
    refine ⟨c, t, ta, f, fa, ht, fun σ hr hc => ?_⟩
    split at h
    · rename_i gs hg
      simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at h
      have H := here_of hok hwf hpre h₀ hr (pt_end hok (p := p))
      have G : GoalsHold σ gs := ⟨hpf _ _ _ _ hr (pt_end hok) _ _ _ (fine_ok h.1),
        fun e => hpf _ _ _ _ hr (pt_end hok) _ _ _ (fine_ok (h.2.resolve_left fun k => k e))⟩
      cases (condGoals_iff H (goalsOf_spec hg) (cond_avail hok hwf h₀ hr ht) hc).mp G
    · cases h
  · cases h

end Ir.Elide
