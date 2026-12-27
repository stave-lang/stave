import X64Leaf.Footprint
import A64Leaf.Forever

set_option autoImplicit false

namespace X64Leaf

open A64Leaf (Code TrapEnv CheckConfig initLeafIrState IrEndsInit IrStepInit IrRunsInit AllLoadedBytesInit ReadsInit)
open Sim (Reaches GoesWrong)

theorem Mapped.runsInit {xs : Extra} {bs : Array Ir.Block} {M M' : Ir.Module} {f : Ir.FnId} {g : Ir.Fn}
    (H : Mapped xs bs M M' f g) {W : Ir.World} {s t s' : Ir.State} (hs : StEq s s') (h : IrRunsInit W M s t) :
    ∃ t', IrRunsInit W M' s' t' ∧ StEq t t' := by
  induction h generalizing s' with
  | here _ => exact ⟨s', .here _, hs⟩
  | more h1 _ ih =>
    obtain ⟨u, hu, he⟩ := H.next hs h1
    obtain ⟨t', ht, he'⟩ := ih he
    exact ⟨t', .more hu ht, he'⟩

theorem forever_not_stop {Stop : X64.State → Prop} {k : Nat} {a b : X64.State}
    (h : StepsUntil Stop k a b) (hb : Stop b) (hf : ForeverStop Stop a) : False := by
  induction h with
  | zero => obtain ⟨g, h0, hg⟩ := hf; exact (hg 0).1 (h0 ▸ hb)
  | succ _ hst _ ih =>
    obtain ⟨g, h0, hg⟩ := hf
    have h1 := (hg 0).2
    rw [h0, hst] at h1
    cases h1
    exact ih hb ⟨fun i => g (i + 1), rfl, fun i => hg (i + 1)⟩

theorem reaches_not_forever {M : Ir.Module} {f : Ir.FnId} {L : Layout} {c : Code} {tenv : TrapEnv}
    {a0 : X64.State} {e : Ir.End} (h : Reaches M f L c tenv a0 a0 e) (hw : ∀ w, e ≠ .wrong w)
    (hf : ForeverStop (leafStop c tenv (retAddr L a0)) a0) : False := by
  cases e with
  | ret v m => obtain ⟨_, ⟨_, hs⟩, hx⟩ := h; exact forever_not_stop hs (.inl hx.pc) hf
  | trap k site m => obtain ⟨_, _, ⟨_, hs⟩, ht, _⟩ := h; exact forever_not_stop hs (.inr (stub_stop ht)) hf
  | wrong w => exact hw w rfl

section Leaf

variable {cfg : CheckConfig} {W : Ir.World} {M : Ir.Module} {f : Ir.FnId} {c : Code} {hint : A64Leaf.FnHint}
  {tenv : TrapEnv} {L : Layout} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : X64.State}

theorem leaf_no_ask (hck : checkLeafX64 cfg M c hint tenv f = .ok ()) (hL : L.frame = frameOfHint hint)
    (hE : EntryRelX64 M f L c args m0 a0) {s : Ir.State} (hr : IrRunsInit W M (initLeafIrState M f args m0) s)
    (hi : AllLoadedBytesInit M s) {ch : Ir.Choice} {o : Ir.Ask} {as : List Ir.Val}
    {k : List UInt8 → Ir.Mem → Ir.State} (hst : Ir.step W.toFixed M ch s = .ask o as k) : False := by
  obtain ⟨_, M', hM, hck'⟩ := accepted_parts hck
  obtain ⟨xs, bs, g, H⟩ := mapped_of_close hM
  have hE' := (close_goal W M M' f hM).entry hE
  obtain ⟨cuts, blocks, hX⟩ := Sim.leaf_opens (W := W) goals.cut.frame hck' hL hE'
  obtain ⟨cs, hcs, hcut⟩ := goals.cut.entry _ args m0 hX hE'
  obtain ⟨s', hr', hs⟩ := H.runsInit (s' := initLeafIrState M' f args m0) (by rw [H.init]; exact .refl _) hr
  have ho := H.step W.toFixed ch hs
  rw [hst] at ho
  obtain ⟨n, hn⟩ := A64Leaf.irRunsInit_to_N hr'
  have hno : A64Leaf.IrNotOneStep W M' s' := by
    refine .inr ⟨ch, ?_, ?_⟩
    · intro t ht; rw [ht] at ho; exact ho
    · intro t ht; rw [ht] at ho; exact ho
  obtain ⟨_, he, _⟩ := Sim.run_ends goals hX (E := fun _ => False) (fun _ h => h) n cs hcs _ _ hcut
    ⟨s', hn, H.loaded hs hi, .inr hno⟩
  exact he

theorem leaf_runs_init (hck : checkLeafX64 cfg M c hint tenv f = .ok ()) (hL : L.frame = frameOfHint hint)
    (hE : EntryRelX64 M f L c args m0 a0) (hinit : ReadsInit W M (initLeafIrState M f args m0)) {s s' : Ir.State}
    {tr : List Ir.Event} (h : Ir.Runs W M s tr s') (hr : IrRunsInit W M (initLeafIrState M f args m0) s) :
    tr = [] ∧ IrRunsInit W M (initLeafIrState M f args m0) s' := by
  induction h with
  | here _ => exact ⟨rfl, hr⟩
  | more hs _ ih =>
    cases hs with
    | silent hst => exact ih (hr.snoc ⟨hinit _ hr, _, hst⟩)
    | outside hst _ => exact (leaf_no_ask hck hL hE hr (hinit _ hr) hst).elim

theorem leaf_every_run (hck : checkLeafX64 cfg M c hint tenv f = .ok ()) (hL : L.frame = frameOfHint hint)
    (hE : EntryRelX64 M f L c args m0 a0) (hinit : ReadsInit W M (initLeafIrState M f args m0)) :
    (∀ tr e, Ir.Ends W M (initLeafIrState M f args m0) tr e → tr = [] ∧ Reaches M f L c tenv a0 a0 e) ∧
    (∀ tr o as m, ¬ Ir.Asks W M (initLeafIrState M f args m0) tr o as m) ∧
    (Ir.Forever W M (initLeafIrState M f args m0) → ForeverStop (leafStop c tenv (retAddr L a0)) a0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro tr e ⟨s, ch, hr, hs⟩
    obtain ⟨h1, h2⟩ := leaf_runs_init hck hL hE hinit hr (.here _)
    exact ⟨h1, checkLeafX64_sound hck hL hE ⟨s, ch, h2, hinit _ h2, hs⟩⟩
  · intro tr o as m ⟨s, ch, k, hr, hs, _⟩
    obtain ⟨_, h2⟩ := leaf_runs_init hck hL hE hinit hr (.here _)
    exact leaf_no_ask hck hL hE h2 (hinit _ h2) hs
  · intro ⟨g, h0, hg⟩
    have hstep : ∀ i, IrRunsInit W M (initLeafIrState M f args m0) (g i) → IrStepInit W M (g i) (g (i + 1)) := by
      intro i hr
      have hi := hg i
      generalize g (i + 1) = s1 at hi ⊢
      generalize ht : ([] : List Ir.Event) = tr at hi
      cases hi with
      | silent hst => exact ⟨hinit _ hr, _, hst⟩
      | outside _ _ => cases ht
    have hall : ∀ i, IrRunsInit W M (initLeafIrState M f args m0) (g i) := by
      intro i
      induction i with
      | zero => rw [h0]; exact .here _
      | succ i ih => exact ih.snoc (hstep i ih)
    exact leaf_forever hck hL hE ⟨g, h0, fun i => hstep i (hall i)⟩

theorem leaf_forever_iff (hck : checkLeafX64 cfg M c hint tenv f = .ok ()) (hL : L.frame = frameOfHint hint)
    (hE : EntryRelX64 M f L c args m0 a0) (hinit : ReadsInit W M (initLeafIrState M f args m0))
    (hright : ¬ GoesWrong W M (initLeafIrState M f args m0)) :
    Ir.Forever W M (initLeafIrState M f args m0) ↔ ForeverStop (leafStop c tenv (retAddr L a0)) a0 := by
  refine ⟨(leaf_every_run hck hL hE hinit).2.2, fun hf => ?_⟩
  cases leaf_machine_run (W := W) hck hL hE with
  | wrong h => exact (hright h).elim
  | ends e _ hw hr => exact (reaches_not_forever hr hw hf).elim
  | forever h _ => exact h

end Leaf

end X64Leaf
