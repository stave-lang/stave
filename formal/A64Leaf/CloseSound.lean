import A64Leaf.Leaf

set_option autoImplicit false

namespace A64Leaf

theorem close_live {M M' : Ir.Module} {f : Ir.FnId} (h : closeFn M f = .ok M') : Leaf.Live.closeFn M f = .ok M' := by
  unfold closeFn at h
  split at h <;> first | cases h; assumption | cases h

def CloseGoal : Prop :=
  ∀ (W : Ir.World) (M M' : Ir.Module) (f : Ir.FnId), closeFn M f = .ok M' → Leaf.Live.Closed W M M' f

theorem close_goal : CloseGoal := fun W M M' f h => Leaf.Live.close_goal W M M' f (close_live h)

structure CloseSame (M M' : Ir.Module) (f : Ir.FnId) : Prop where
  tab : M'.tab = M.tab
  head : M'.head? f = M.head? f
  insts : ∀ i b, M.block? f i = some b → ∃ b', M'.block? f i = some b' ∧ b'.insts = b.insts
  first : ∀ b', M'.block? f 0 = some b' → ∃ b, M.block? f 0 = some b ∧ b'.params = b.params ∧ b'.insts = b.insts

theorem close_same {M M' : Ir.Module} {f : Ir.FnId} (h : closeFn M f = .ok M') : CloseSame M M' f := by
  obtain ⟨xs, bs, g, H⟩ := Leaf.Live.mapped_of_close (close_live h)
  refine ⟨H.tab, ?_, fun i b hb => ?_, fun b' hb' => ?_⟩
  · unfold Ir.Module.head?
    rw [H.old, H.new]; rfl
  · have hi := H.insts f i
    rw [hb] at hi
    cases h' : M'.block? f i with
    | none => rw [h'] at hi; cases hi
    | some b' => rw [h'] at hi; exact ⟨b', rfl, Option.some.inj hi⟩
  · rcases H.entry f with ⟨_, h2⟩ | ⟨b, b1, h1, h2, hp, hi⟩
    · rw [h2] at hb'; cases hb'
    · rw [h2] at hb'; cases hb'
      exact ⟨b, h1, hp, hi⟩

theorem accepted_closed {cfg : CheckConfig} {M : Ir.Module} {c : Code} {hint : FnHint} {tenv : TrapEnv} {f : Ir.FnId}
    (h : checkLeaf cfg M c hint tenv f = .ok ()) :
    ∃ M', closeFn M f = .ok M' ∧ checkClosed cfg M' c hint tenv f = .ok () := by
  unfold checkLeaf at h
  split at h
  · cases h
  split at h
  · cases h
  · rename_i M' hM
    split at h
    · rename_i hk; exact ⟨M', hM, hk⟩
    · rw [Lane.any_off] at h; cases h

theorem accepted_clean {cfg : CheckConfig} {M : Ir.Module} {c : Code} {hint : FnHint} {tenv : TrapEnv} {f : Ir.FnId}
    (h : checkLeaf cfg M c hint tenv f = .ok ()) : hint.frame.holes = [] := by
  unfold checkLeaf at h
  split at h
  · cases h
  · rename_i hk
    exact List.isEmpty_iff.mp (by simpa using hk)

theorem closed_entry {M M' : Ir.Module} {f : Ir.FnId} (C : CloseSame M M' f) {L : Layout}
    {c : Code} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : A64.State} (hE : EntryRel M f L c args m0 a0) :
    EntryRel M' f L c args m0 a0 := by
  obtain ⟨h, b, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hE
  obtain ⟨b', hb', hi⟩ := C.insts 0 b h2
  obtain ⟨b1, hb1, hp, _⟩ := C.first b' hb'
  cases h2.symm.trans hb1
  refine ⟨h, b', C.head.trans h1, hb', h3, h4, h5, by rw [hp]; exact h6, ?_, h8, h9, by rw [C.tab]; exact ⟨h10, h11, h12⟩⟩
  rw [C.tab]
  unfold Ir.slotLays at h7 ⊢
  rw [hi]
  exact h7

theorem open_entry {M M' : Ir.Module} {f : Ir.FnId} (C : CloseSame M M' f) {L : Layout} {c : Code} {args : List Ir.Val}
    {m0 : Ir.Mem} {a0 : A64.State} (hE : EntryRel M' f L c args m0 a0) : EntryRel M f L c args m0 a0 := by
  obtain ⟨h, b', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hE
  obtain ⟨b, hb, hp, hi⟩ := C.first b' h2
  rw [C.tab] at h7 h10 h11 h12
  refine ⟨h, b, C.head.symm.trans h1, hb, h3, h4, h5, by rw [← hp]; exact h6, ?_, h8, h9, h10, h11, h12⟩
  unfold Ir.slotLays at h7 ⊢
  rw [← hi]
  exact h7

theorem closed_exit {M M' : Ir.Module} {f : Ir.FnId} (C : CloseSame M M' f) {L : Layout}
    {c : Code} {a0 a : A64.State} {v : Option Ir.Val} {m : Ir.Mem} (h : ExitRel M' f L c a0 v m a) :
    ExitRel M f L c a0 v m a := by
  obtain ⟨hd, h1, h2⟩ := h
  refine ⟨hd, C.head.symm.trans h1, ?_⟩
  rw [← C.tab]
  exact h2

end A64Leaf
