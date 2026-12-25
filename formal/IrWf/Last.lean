import IrWf.Sound
set_option autoImplicit false

namespace Ir.Wf

theorem closed_get {k : Block} (h : closed k = true) {p : Nat} {i : Inst} (hi : k.insts[p]? = some i)
    (ho : i.op = .sys .wasmUnreachable) : k.insts[p + 1]? = none ∧ k.term = .unreachable := by
  have hm : (i, p) ∈ k.insts.toList.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr (by simpa using hi)
  have := List.all_eq_true.mp h _ hm
  simp only [ho, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at this
  exact ⟨Array.getElem?_eq_none (by omega), this.2⟩

theorem act_asks {F : Fixed} {T : Tables} {m : Mem} {fill : Raw} {op : Op} {ty : Option Ty} {tys : List (Option Ty)}
    {as xs : List Val} {o : Ask} (h : act F T m fill op ty tys as = .ask o xs) : ∃ s, op = .sys s ∧ o = .sys s := by
  cases op with
  | sys s => cases h; exact ⟨s, rfl, rfl⟩
  | _ =>
    exfalso
    simp only [act, Fixed.lanes, loadAt, storeAt, vecMem, runLoad, runStore] at h
    repeat' (first | (cases h; done) | split at h)

theorem step_asks {F : Fixed} {M : Module} {c : Choice} {fr : Frame} {tl : List Frame} {m : Mem} {i : Inst} {s : Sys}
    {xs : List Val} {k : List UInt8 → Mem → State} (h : stepInst F M c fr tl m i = .ask (.sys s) xs k) :
    i.op = .sys s ∧ k = fun r m' => ⟨fr.after i.res (answer M.tab.types i.ty r) :: tl, m'⟩ := by
  unfold stepInst at h
  split at h
  · split at h <;> cases h
  · unfold stepAct at h
    split at h
    · cases h
    · cases h
    · cases h
    · rename_i o as ha
      obtain ⟨s', h1, h2⟩ := act_asks ha
      cases h
      cases h2
      exact ⟨h1, rfl⟩
    · repeat' (first | (cases h; done) | split at h)

theorem no_return {M : Module} (h : check M = .ok ()) {W : World} {c d : Choice} {s : State} (hr : Reached W M s)
    {xs : List Val} {k : List UInt8 → Mem → State} (he : step W.toFixed M c s = .ask (.sys .wasmUnreachable) xs k)
    (b : List UInt8) (n : Mem) : step W.toFixed M d (k b n) = .fin (.wrong .unreachable) := by
  obtain ⟨r, C⟩ := checked_of h
  obtain ⟨f, as, m, c, t, tr, ha, hm, hs, hr⟩ := hr
  obtain ⟨_, fr, tl, h2, ⟨I⟩, _⟩ := runs_inv C (start_inv C ha hm hs) hr
  unfold step at he
  rw [h2] at he
  dsimp only at he
  rw [I.H.block, I.hk] at he
  dsimp only at he
  split at he
  · rename_i i hi
    obtain ⟨h3, h4⟩ := step_asks he
    obtain ⟨h5, h6⟩ := closed_get I.closed hi h3
    subst h4
    unfold step
    dsimp only [Frame.after]
    rw [I.H.block, I.hk]
    dsimp only
    rw [h5, h6]
    rfl
  · unfold stepTerm at he
    repeat' (first | (cases he; done) | split at he | unfold jump at he)

end Ir.Wf
