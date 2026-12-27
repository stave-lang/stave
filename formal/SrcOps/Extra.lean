import SrcOps.Sound
set_option autoImplicit false

namespace Ir.Src

variable {M : Module} {f : FnId} {rs : List Row}

def checkedKind : TrapKind → Bool | .overflow | .divByZero | .bounds => true | _ => false

def lanes : Op → Bool
  | .lane .vecDivLanes | .lane .vecDivConst | .lane .vecShl | .lane .vecShr | .vecMem _ => true
  | _ => false

theorem trap_ops {F : Fixed} {B : Tables} {m : Mem} {fill : Raw} {op : Op} {ty : Option Ty} {tys : List (Option Ty)}
    {as : List Val} {k : TrapKind} (h : act F B m fill op ty tys as = .trap k) :
    (∃ o, op = .arith o ∧ (B.types.key (ty.getD 0)).opaque = false) ∨ op = .get ∨ op = .set ∨ op = .checkBounds ∨
      op = .panic k ∨ lanes op = true := by
  unfold act at h
  simp only at h
  split at h
  · rename_i hp
    unfold Fixed.lanes at h
    simp only at h
    split at h
    · rename_i e
      split at e
      · rename_i hm
        refine .inr (.inr (.inr (.inr (.inr ?_))))
        unfold Op.mayTrap at hm
        split at hm <;> first | rfl | cases hm
      · cases e
    · cases h
  · rename_i hp
    split at h
    all_goals first
      | (cases h; done)
      | exact .inr (.inl rfl)
      | exact .inr (.inr (.inl rfl))
      | exact .inr (.inr (.inr (.inl rfl)))
      | (cases h; exact .inr (.inr (.inr (.inr (.inl rfl)))))
      | exact .inr (.inr (.inr (.inr (.inr rfl))))
      | (rename_i o; refine .inl ⟨o, rfl, ?_⟩
         cases hq : (B.types.key (ty.getD 0)).opaque
         · rfl
         · exact absurd (by simp [Types.param, Op.lanewise, Op.scalar, hq]) hp)
      | (exfalso; repeat' split at h
         all_goals first | cases h | (unfold loadAt at h; split at h <;> cases h) | (unfold storeAt at h; split at h <;> cases h))

theorem stands_fin {F : Fixed} {c : Choice} {s : State} {k : TrapKind} {n : Option Nat} {m : Mem}
    (h : step F M c s = .fin (.trap k n m)) (hk : checkedKind k = true) :
    ∃ fr rest i, Stands M s fr rest i ∧ n = i.site ∧ m = s.mem ∧
      act F M.tab s.mem c.fill i.op i.ty i.tys (i.args.map (opnd F M.tab fr.env)) = .trap k := by
  unfold step at h
  split at h
  · cases h
  · rename_i fr rest hf
    split at h
    · cases h
    · rename_i b hb
      split at h
      · rename_i i hi
        refine ⟨fr, rest, i, ⟨hf, b, hb, hi⟩, ?_⟩
        unfold stepInst at h
        split at h
        · split at h <;> cases h
        · unfold stepAct at h
          split at h
          · cases h
          · rename_i e; cases h; exact ⟨rfl, rfl, e⟩
          · cases h
          · cases h
          · split at h
            · cases h; cases hk
            · split at h
              · cases h
              · split at h
                · cases h
                · split at h
                  · split at h <;> cases h
                  · cases h
      · unfold stepTerm at h
        have hj : ∀ t, jump F M fr rest s.mem t ≠ .fin (.trap k n m) := by
          intro t; unfold jump; split <;> simp
        split at h
        · exact absurd h (hj _)
        · exact absurd h (hj _)
        · exact absurd h (hj _)
        · simp only at h; split at h <;> cases h
        · cases h

theorem none_extra (h : accepts M f rs = true) {W : World} {s : State} {tr : List Event} {k : TrapKind} {n : Option Nat}
    {m : Mem} (he : Ends W M s tr (.trap k n m)) (hk : checkedKind k = true) :
    ∃ t fr rest i, Runs W M s tr t ∧ Stands M t fr rest i ∧ n = i.site ∧
      (fr.fn = f → (∃ r ∈ rs, place? M.tab i = some r.place ∧ meets M.tab.types i r.want = true) ∨
        lanes i.op = true ∨ (picks i = true ∧ fixed i = true)) := by
  obtain ⟨t, c, hs, hf⟩ := he
  obtain ⟨fr, rest, i, h1, h2, _, h4⟩ := stands_fin hf hk
  refine ⟨t, fr, rest, i, hs, h1, h2, fun e => ?_⟩
  obtain ⟨bs, hb, _, h3⟩ := faults_nil h
  have hi := h1.mem (bs := bs) (by rw [e]; exact hb)
  have hfa := h3 i hi
  have row : ∀ w, told M.tab.types i = some w → ∃ r ∈ rs, place? M.tab i = some r.place ∧ meets M.tab.types i r.want = true := by
    intro w hw
    obtain ⟨_, p, hp, hr⟩ := told_row h hb hi hw
    exact ⟨_, hr, hp, by unfold meets; simp [hw]⟩
  have pick : (i.op = .get ∨ i.op = .set) → (∃ r ∈ rs, place? M.tab i = some r.place ∧ meets M.tab.types i r.want = true) ∨
      (picks i = true ∧ fixed i = true) := by
    intro ho
    have hp : picks i = true := by unfold picks; rcases ho with ho | ho <;> rw [ho] <;> decide
    cases hx : fixed i with
    | true => exact .inr ⟨hp, rfl⟩
    | false =>
      have hn : told M.tab.types i = none := by unfold told; rcases ho with ho | ho <;> rw [ho]
      unfold faultAt at hfa
      simp only [hn, hx] at hfa
      rcases ho with ho | ho <;> simp only [ho, Bool.false_eq_true, ite_false] at hfa
      all_goals
        split at hfa
        · cases hfa
        · rename_i q hq
          split at hfa
          · rename_i hc
            exact .inl ⟨⟨.index, q⟩, by simpa using hc, hq, by unfold meets; rw [hp]; simp⟩
          · cases hfa
  rcases trap_ops h4 with ⟨o, ho, hq⟩ | ho | ho | ho | ho | ho
  · cases hw : told M.tab.types i with
    | some w => exact .inl (row w hw)
    | none =>
      unfold faultAt at hfa
      simp only [hw, ho, hq, Bool.false_eq_true, ite_false] at hfa
      cases hfa
  · exact (pick (.inl ho)).imp_right .inr
  · exact (pick (.inr ho)).imp_right .inr
  · exact .inl (row .index (by unfold told; rw [ho]))
  · cases k <;> first | cases hk | skip
    · unfold faultAt told at hfa; simp only [ho] at hfa; cases hfa
    · exact .inl (row .range (by unfold told; rw [ho]))
    · unfold faultAt told at hfa; simp only [ho] at hfa; cases hfa
  · exact .inr (.inl ho)

end Ir.Src
