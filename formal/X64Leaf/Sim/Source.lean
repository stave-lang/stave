import X64Leaf.Sim.Top

set_option autoImplicit false

namespace X64Leaf.Sim

open A64Leaf (Code TrapEnv CheckConfig IrRunsInit IrEndsInit initLeafIrState)

theorem entry_start {M : Ir.Module} {f : Ir.FnId} {L : Layout} {c : Code} {args : List Ir.Val} {m0 : Ir.Mem}
    {a0 : X64.State} (hE : EntryRelX64 M f L c args m0 a0) (ch : Ir.Choice) (hs : ch.slots = []) :
    Ir.start M ch f args m0 = some (initLeafIrState M f args m0) := by
  obtain ⟨h, b0, H⟩ := hE.head
  have hp : b0.params.length = h.params.length := by
    have := congrArg List.length H.params
    simpa using this
  have hge : ¬ args.length < b0.params.length := by have := H.count; omega
  unfold Ir.start Ir.enter initLeafIrState
  rw [H.block]
  dsimp only
  rw [H.slots, hs]
  simp [hge, Ir.place, Ir.Mem.open]

theorem runs_of_init {W : Ir.World} {M : Ir.Module} {s s' : Ir.State} (h : IrRunsInit W M s s') :
    Ir.Runs W M s [] s' := by
  induction h with
  | here => exact .here _
  | more hs _ ih => obtain ⟨_, _, hs⟩ := hs; exact .more (.silent hs) ih

theorem ends_of_init {W : Ir.World} {M : Ir.Module} {s : Ir.State} {e : Ir.End} (h : IrEndsInit W M s e) :
    Ir.Ends W M s [] e := by
  obtain ⟨s', c, hr, _, hf⟩ := h
  exact ⟨s', c, runs_of_init hr, hf⟩

theorem forever_of_init {W : Ir.World} {M : Ir.Module} {s : Ir.State} (h : IrForeverInit W M s) :
    Ir.Forever W M s := by
  obtain ⟨g, h0, hg⟩ := h
  exact ⟨g, h0, fun i => by obtain ⟨_, _, hs⟩ := hg i; exact .silent hs⟩

theorem forever_back {W : Ir.World} {M : Ir.Module} {s s' : Ir.State} {tr : List Ir.Event}
    (h : Ir.Runs W M s tr s') (ht : tr = []) (k : Ir.Forever W M s') : Ir.Forever W M s := by
  induction h with
  | here => exact k
  | @more a t1 b t2 c hab _ ih =>
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp ht
    obtain ⟨g, h0, hg⟩ := ih rfl k
    refine ⟨fun i => match i with | 0 => a | i + 1 => g i, rfl, fun i => ?_⟩
    cases i with
    | zero => show Ir.Step W M a [] (g 0); rw [h0]; exact hab
    | succ i => exact hg i

theorem wrong_nil {W : Ir.World} {I : Ir.Module} {s : Ir.State} (h : Ir.WrongBy W I s []) : GoesWrong W I s := by
  obtain ⟨tr, w, hp, he⟩ := h
  cases List.prefix_nil.mp hp
  exact ⟨w, he⟩

theorem source_of (h : LeafSoundX64) (hf : LeafForeverX64) : LeafSoundSourceX64 := by
  intro cfg W I M f c hint tenv L args m0 a0 href hck hL hargs hE
  have ht := entry_start hE ⟨false, [], fun _ => 0⟩ rfl
  obtain ⟨ch', s0, hs, F⟩ := href.run f args m0 _ _ trivial hargs hE.mem.ok ht
  refine ⟨ch', s0, hs, fun e he => ?_, fun hrun => ?_⟩
  · rcases F.ends _ _ (ends_of_init he) with ⟨e', he', hl⟩ | hw
    · exact .inr ⟨e', he', hl, h cfg W M f c hint tenv L args m0 a0 e hck hL hE he⟩
    · exact .inl (wrong_nil hw)
  · rcases F.loops _ _ (.here _) (forever_of_init hrun) with ⟨s', hs', hfr⟩ | hw
    · exact .inr ⟨forever_back hs' rfl hfr, hf cfg W M f c hint tenv L args m0 a0 hck hL hE hrun⟩
    · exact .inl (wrong_nil hw)

theorem source_ends_of (h : LeafSoundX64) : LeafEndsSourceX64 := by
  intro cfg W I M f c hint tenv L args m0 a0 href hck hL hargs hE
  have ht := entry_start hE ⟨false, [], fun _ => 0⟩ rfl
  obtain ⟨ch', s0, hs, F⟩ := href.run f args m0 _ _ trivial hargs hE.mem.ok ht
  refine ⟨ch', s0, hs, fun e he => ?_⟩
  rcases F.ends _ _ (ends_of_init he) with ⟨e', he', hl⟩ | hw
  · exact .inr ⟨e', he', hl, h cfg W M f c hint tenv L args m0 a0 e hck hL hE he⟩
  · exact .inl (wrong_nil hw)

theorem leaf_ends_of (G : Goals) : LeafSoundX64 ∧ LeafEndsSourceX64 :=
  ⟨leaf_sound_of G, source_ends_of (leaf_sound_of G)⟩

theorem leaf_all_of (G : Goals) : LeafSoundX64 ∧ LeafForeverX64 ∧ LeafSoundSourceX64 :=
  ⟨leaf_sound_of G, leaf_forever_of G, source_of (leaf_sound_of G) (leaf_forever_of G)⟩

end X64Leaf.Sim
