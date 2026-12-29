import A64Leaf.WholeSound

set_option autoImplicit false

namespace A64Leaf

def RunsForever (c : Code) (tenv : TrapEnv) (a0 a : A64.State) : Prop :=
  A64ForeverStop (leafStop c tenv (readReg a0 A64.Reg.lr)) a

def ReadsInit (W : Ir.World) (M : Ir.Module) (s : Ir.State) : Prop :=
  ∀ s', IrRunsInit W M s s' → AllLoadedBytesInit M s'

def EndReached (M : Ir.Module) (f : Ir.FnId) (L : Layout) (c : Code) (tenv : TrapEnv)
    (a0 a : A64.State) : Ir.End → Prop
  | .ret v m => ∃ (k : Nat) (a' : A64.State),
      A64StepsToTerm c tenv (readReg a0 A64.Reg.lr) k a (.ret a') ∧ ExitRel M f L c a0 v m a'
  | .trap kind site m => ∃ (k : Nat) (aTerm : A64Term),
      A64StepsToTerm c tenv (readReg a0 A64.Reg.lr) k a aTerm ∧ TrapRel tenv L c a0 kind site m aTerm
  | .wrong _ => False

def EndReachedAt (rr : A64.Reg) (M : Ir.Module) (f : Ir.FnId) (L : Layout) (c : Code) (tenv : TrapEnv)
    (a0 a : A64.State) : Ir.End → Prop
  | .ret v m => ∃ (k : Nat) (a' : A64.State),
      A64StepsToTerm c tenv (readReg a0 A64.Reg.lr) k a (.ret a') ∧ ExitAt rr M f L c a0 v m a'
  | .trap kind site m => ∃ (k : Nat) (aTerm : A64Term),
      A64StepsToTerm c tenv (readReg a0 A64.Reg.lr) k a aTerm ∧ TrapRel tenv L c a0 kind site m aTerm
  | .wrong _ => False

def GoesWrong (W : Ir.World) (M : Ir.Module) (s : Ir.State) : Prop :=
  ∃ w, Ir.Ends W M s [] (.wrong w)

def EndsReached (W : Ir.World) (M : Ir.Module) (f : Ir.FnId) (L : Layout) (c : Code) (tenv : TrapEnv)
    (a0 : A64.State) (s : Ir.State) (a : A64.State) : Prop :=
  ∃ e, Ir.Ends W M s [] e ∧ EndReached M f L c tenv a0 a e

theorem EndReached.pre {M : Ir.Module} {f : Ir.FnId} {L : Layout} {c : Code} {tenv : TrapEnv}
    {a0 a a1 : A64.State} {k : Nat} {e : Ir.End}
    (h : A64StepsUntil (leafStop c tenv (readReg a0 A64.Reg.lr)) k a a1)
    (r : EndReached M f L c tenv a0 a1 e) : EndReached M f L c tenv a0 a e := by
  cases e with
  | ret v m => obtain ⟨j, a', hs, hr⟩ := r; exact ⟨k + j, a', hs.prepend h, hr⟩
  | trap kind site m => obtain ⟨j, t, hs, hr⟩ := r; exact ⟨k + j, t, hs.prepend h, hr⟩
  | wrong w => exact r

theorem EndReached.not_forever {M : Ir.Module} {f : Ir.FnId} {L : Layout} {c : Code} {tenv : TrapEnv}
    {a0 : A64.State} {e : Ir.End} (r : EndReached M f L c tenv a0 a0 e)
    (h : ∀ {k t}, ¬ A64StepsToTerm c tenv (readReg a0 A64.Reg.lr) k a0 t) : False := by
  cases e with
  | ret v m => obtain ⟨_, _, hs, _⟩ := r; exact h hs
  | trap kind site m => obtain ⟨_, _, hs, _⟩ := r; exact h hs
  | wrong w => exact r

theorem forever_of_blocks {Stop : A64.State → Prop} {P : A64.State → Prop}
    (h : ∀ a, P a → ∃ k b, 0 < k ∧ A64StepsUntil Stop k a b ∧ P b) {a : A64.State} (ha : P a) :
    A64ForeverStop Stop a := by
  let Q : A64.State → Prop := fun a => ∃ k b, A64StepsUntil Stop k a b ∧ P b
  have start : ∀ a, P a → Q a := fun a hp => ⟨0, a, .zero, hp⟩
  have next : ∀ a, Q a → ∃ b, (¬ Stop a ∧ A64.step a = .next b) ∧ Q b := by
    intro a hq
    have : ∃ k b, 0 < k ∧ A64StepsUntil Stop k a b ∧ P b := by
      obtain ⟨k, b, hs, hp⟩ := hq
      cases hs with
      | zero => exact h a hp
      | succ hns hst hr => exact ⟨_, b, Nat.succ_pos _, .succ hns hst hr, hp⟩
    obtain ⟨k, b, hk, hs, hp⟩ := this
    cases hs with
    | zero => omega
    | succ hns hst hr => exact ⟨_, ⟨hns, hst⟩, _, b, hr, hp⟩
  let step : {a // Q a} → {a // Q a} := fun x =>
    ⟨Classical.choose (next x.1 x.2), (Classical.choose_spec (next x.1 x.2)).2⟩
  let g : Nat → {a // Q a} := fun n => Nat.rec ⟨a, start a ha⟩ (fun _ x => step x) n
  exact ⟨fun n => (g n).1, rfl, fun i => (Classical.choose_spec (next (g i).1 (g i).2)).1⟩

theorem forever_not_stop {Stop : A64.State → Prop} {k : Nat} {a b : A64.State}
    (h : A64StepsUntil Stop k a b) (hb : Stop b) (hf : A64ForeverStop Stop a) : False := by
  induction h with
  | zero => obtain ⟨g, h0, hg⟩ := hf; exact (hg 0).1 (h0 ▸ hb)
  | succ _ hst _ ih =>
    obtain ⟨g, h0, hg⟩ := hf
    have h1 := (hg 0).2
    rw [h0, hst] at h1
    cases h1
    exact ih hb ⟨fun i => g (i + 1), rfl, fun i => hg (i + 1)⟩

theorem forever_not_term {c : Code} {tenv : TrapEnv} {a0 : A64.State} {k : Nat} {t : A64Term}
    (ho : c.inBounds (readReg a0 A64.Reg.lr) 1 = false)
    (h : A64StepsToTerm c tenv (readReg a0 A64.Reg.lr) k a0 t) (hf : RunsForever c tenv a0 a0) :
    False := by
  cases t with
  | ret a' => exact forever_not_stop h.1 (.inl ⟨h.2, ho⟩) hf
  | brk imm a' => obtain ⟨_, _, _, hs, hd, _⟩ := h; exact forever_not_stop hs (.inr hd) hf
  | udf imm a' => obtain ⟨_, _, _, hs, hd, _⟩ := h; exact forever_not_stop hs (.inr hd) hf
  | callTrap hpc k s a' =>
    obtain ⟨_, _, _, _, _, hs, hd, _⟩ := h; exact forever_not_stop hs (.inr hd) hf

private theorem jump_of {W : Ir.World} {M : Ir.Module} {f : Ir.FnId} {L : Layout} {c : Code}
    {tenv : TrapEnv} {cuts : List CutSpec} {setup : Bool} {known : Known} {a0 a : A64.State}
    {n : RunLen} {k : Nat} (h : BlockStepRes W M f L c tenv cuts setup known a0 n (fun _ => False) k a) :
    ∃ cs env m a' n', cs ∈ cuts ∧ (cs.blk = 0 → setup = false) ∧ n' < n ∧
      A64StepsUntil (leafStop c tenv (readReg a0 A64.Reg.lr)) k a a' ∧
      CutRel M.tab.types L c f cs a0 ⟨[⟨f, cs.blk, 0, env, [], .none⟩], m⟩ a' ∧
      IrEndsInitN W M n' ⟨[⟨f, cs.blk, 0, env, [], .none⟩], m⟩ (fun _ => False) ∧ known.Holds cs.blk env a' := by
  cases h with
  | jump cs' env m' a' n' h1 h2 h3 h4 h5 h6 h7 => exact ⟨cs', env, m', a', n', h1, h2, h3, h4, h5, h6, h7⟩
  | ret _ _ _ hend => exact hend.elim
  | trap _ _ _ _ hend => exact hend.elim

theorem IrAfter.plus {W : Ir.World} {M : Ir.Module} {s s' : Ir.State} {k : Nat}
    (h : IrAfter W M s k s') (hk : 0 < k) : Ir.Plus W M s s' := by
  induction h with
  | here => omega
  | @next j s1 s2 c h1 hs ih =>
    cases j with
    | zero => cases h1; exact ⟨_, .silent hs, .here _⟩
    | succ j =>
      obtain ⟨x, hx, hr⟩ := ih (Nat.succ_pos j)
      exact ⟨x, hx, hr.silent (.one (.silent hs))⟩

section Leaf

variable {cfg : CheckConfig} {M : Ir.Module} {c : Code} {hint : FnHint} {tenv : TrapEnv}
  {f : Ir.FnId} {L : Layout} {W : Ir.World} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : A64.State}

theorem closedAt_forever {rr : A64.Reg} (hCheck : checkClosedAt rr cfg M c hint tenv f = .ok ())
    (hfm : L.frameMode = hint.frameMode) (hEntry : EntryRel M f L c args m0 a0)
    (h : IrForeverInit W M (initLeafIrState M f args m0)) : RunsForever c tenv a0 a0 := by
  obtain ⟨cuts, setup, known, _, hstart, hblock⟩ := checkClosedAt_blocks (W := W) hCheck hfm hEntry
  let P : A64.State → Prop := fun a => ∃ k, 0 < k ∧
    BlockStepRes W M f L c tenv cuts setup known a0 .inf (fun _ => False) k a
  refine forever_of_blocks (P := P) ?_ (hstart (fun _ => False) .inf (fun _ h => h) h)
  intro a ⟨k, hk, hres⟩
  obtain ⟨cs, env, m, a', n', hmem, hno, hlt, hst, hcut, hruns, hknown⟩ := jump_of hres
  cases RunLen.lt_inf hlt
  exact ⟨k, a', hk, hst, hblock _ (fun _ h => h) .inf cs env m a' hmem hno hcut hruns hknown⟩

theorem closed_forever (hCheck : checkClosed cfg M c hint tenv f = .ok ())
    (hfm : L.frameMode = hint.frameMode) (hEntry : EntryRel M f L c args m0 a0)
    (h : IrForeverInit W M (initLeafIrState M f args m0)) : RunsForever c tenv a0 a0 :=
  closedAt_forever hCheck hfm hEntry h

theorem closed_one_step (hCheck : checkClosed cfg M c hint tenv f = .ok ())
    (hfm : L.frameMode = hint.frameMode) (hEntry : EntryRel M f L c args m0 a0)
    {s : Ir.State} (hr : IrRunsInit W M (initLeafIrState M f args m0) s)
    (hi : AllLoadedBytesInit M s) : ¬ IrNotOneStep W M s := by
  intro hno
  obtain ⟨cuts, setup, known, hrr, hstart, hblock⟩ := checkClosedAt_blocks (W := W) hCheck hfm hEntry
  have hall : ∀ (j k : Nat) (a : A64.State),
      ¬ BlockStepRes W M f L c tenv cuts setup known a0 (.fin j) (fun _ => False) k a := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro k a hres
      obtain ⟨cs, env, m, a', n', hmem, hno, hlt, _, hcut, hruns, hknown⟩ := jump_of hres
      obtain ⟨j', rfl, hj⟩ := RunLen.lt_fin hlt
      obtain ⟨k', _, hnext⟩ := hblock _ (fun _ h => h) _ cs env m a' hmem hno hcut hruns hknown
      exact ih j' hj k' a' hnext
  obtain ⟨n, hn⟩ := irRunsInit_to_N hr
  obtain ⟨k, _, hres⟩ := hstart (fun _ => False) (.fin n) (fun _ h => h) ⟨s, hn, hi, .inr hno⟩
  exact hall n k a0 hres

theorem leaf_forever (hCheck : checkLeaf cfg M c hint tenv f = .ok ())
    (hfm : L.frameMode = hint.frameMode) (hEntry : EntryRel M f L c args m0 a0)
    (h : IrForeverInit W M (initLeafIrState M f args m0)) : RunsForever c tenv a0 a0 := by
  obtain ⟨M', hM, hck⟩ := accepted_closed hCheck
  exact closed_forever hck hfm (closed_entry (close_same hM) hEntry) ((close_goal W M M' f hM).forever args m0 h)

theorem leaf_no_ask (hCheck : checkLeaf cfg M c hint tenv f = .ok ())
    (hfm : L.frameMode = hint.frameMode) (hEntry : EntryRel M f L c args m0 a0)
    {s : Ir.State} (hr : IrRunsInit W M (initLeafIrState M f args m0) s) (hi : AllLoadedBytesInit M s)
    {ch : Ir.Choice} {o : Ir.Ask} {as : List Ir.Val} {k : List UInt8 → Ir.Mem → Ir.State}
    (hst : Ir.step W.toFixed M ch s = .ask o as k) : False := by
  obtain ⟨M', hM, hck⟩ := accepted_closed hCheck
  obtain ⟨xs, bs, g, H⟩ := Leaf.Live.mapped_of_close (close_live hM)
  obtain ⟨s', hr', hs⟩ := H.runsInit (s' := initLeafIrState M' f args m0) (by rw [H.init]; exact .refl _) hr
  have ho := H.step W.toFixed ch hs
  rw [hst] at ho
  refine closed_one_step (W := W) hck hfm (closed_entry (close_same hM) hEntry) hr' (H.loaded hs hi)
    (.inr ⟨ch, ?_, ?_⟩)
  · intro t ht; rw [ht] at ho; exact ho
  · intro t ht; rw [ht] at ho; exact ho

theorem leaf_ends (hCheck : checkLeaf cfg M c hint tenv f = .ok ())
    (hfm : L.frameMode = hint.frameMode) (hEntry : EntryRel M f L c args m0 a0) {e : Ir.End}
    (h : IrEndsInit W M (initLeafIrState M f args m0) e) :
    (∃ w, e = .wrong w) ∨ EndReached M f L c tenv a0 a0 e := by
  have := checkLeaf_sound hCheck hfm hEntry h
  cases e with
  | ret v m => exact .inr this
  | trap kind site m => exact .inr this
  | wrong w => exact .inl ⟨w, rfl⟩

theorem start_is_init (hEntry : EntryRel M f L c args m0 a0) {ch : Ir.Choice} {s0 : Ir.State}
    (h : Ir.start M ch f args m0 = some s0) : s0 = initLeafIrState M f args m0 := by
  cases hs : ch.slots with
  | nil =>
    rw [initLeafIrState_eq_start hEntry ch hs] at h
    exact (Option.some.inj h).symm
  | cons x xs =>
    obtain ⟨_, _, _, hb, _, _, _, _, hsl, _⟩ := hEntry
    simp only [Ir.start, Ir.enter, hb, hsl, hs, Ir.place] at h
    split at h
    · rename_i he
      split at he <;> cases he
    · cases h

theorem IrRunsInit.snoc {a b s : Ir.State} (h : IrRunsInit W M a b) (k : IrStepInit W M b s) :
    IrRunsInit W M a s := by
  induction h with
  | here _ => exact .more k (.here _)
  | more hs _ ih => exact .more hs (ih k)

theorem closed_machine_run (hCheck : checkClosed cfg M c hint tenv f = .ok ())
    (hfm : L.frameMode = hint.frameMode) (hEntry : EntryRel M f L c args m0 a0) :
    GoesWrong W M (initLeafIrState M f args m0) ∨
    EndsReached W M f L c tenv a0 (initLeafIrState M f args m0) a0 ∨
    (Ir.Forever W M (initLeafIrState M f args m0) ∧ RunsForever c tenv a0 a0) := by
  obtain ⟨cuts, setup, known, hrr, hstart, hblock⟩ := checkClosedAt_blocks (W := W) hCheck hfm hEntry
  let D : Ir.State → A64.State → Prop := fun s a => GoesWrong W M s ∨ EndsReached W M f L c tenv a0 s a
  have back : ∀ {s s' : Ir.State} {a a' : A64.State} {k : Nat}, Ir.Plus W M s s' →
      A64StepsUntil (leafStop c tenv (readReg a0 A64.Reg.lr)) k a a' → D s' a' → D s a := by
    intro s s' a a' k hs ha hd
    rcases hd with ⟨w, hw⟩ | ⟨e, he, hr⟩
    · exact .inl ⟨w, hw.pre hs.runs⟩
    · exact .inr ⟨e, he.pre hs.runs, hr.pre ha⟩
  let Q : Ir.State → A64.State → Prop := fun s a => ¬ D s a ∧ ∃ k, 0 < k ∧
    BlockStepRes W M f L c tenv cuts setup known a0 (.after s 0) (fun e => Ir.Ends W M s [] e) k a
  have next : ∀ s a, Q s a → ∃ s' a' k, Ir.Plus W M s s' ∧ 0 < k ∧
      A64StepsUntil (leafStop c tenv (readReg a0 A64.Reg.lr)) k a a' ∧ Q s' a' := by
    intro s a ⟨hn, k, hk, hres⟩
    cases hres with
    | ret v m a' he hst hexit => exact (hn (.inr ⟨_, he, k, a', hst, exitAt_zero.mp (hrr ▸ hexit)⟩)).elim
    | trap kind site m t he hst htrap => exact (hn (.inr ⟨_, he, k, t, hst, htrap⟩)).elim
    | jump cs env m a' n' hmem hno hlt hst hcut hruns hknown =>
      obtain ⟨j, rfl, hj⟩ := RunLen.lt_after hlt
      have hp := hruns.1.plus hj
      have hn' : ¬ D _ a' := fun h => hn (back hp hst h)
      obtain ⟨k', hk', hnext⟩ := hblock (fun e => Ir.Ends W M _ [] e) (fun w h => hn' (.inl ⟨w, h⟩))
        (.after _ 0) cs env m a' hmem hno hcut ⟨.here, fun _ h => h⟩ hknown
      exact ⟨_, a', k, hp, hk, hst, hn', k', hk', hnext⟩
  by_cases hd : D (initLeafIrState M f args m0) a0
  · rcases hd with h | h
    · exact .inl h
    · exact .inr (.inl h)
  have hq : Q (initLeafIrState M f args m0) a0 :=
    ⟨hd, hstart (fun e => Ir.Ends W M _ [] e) (.after _ 0) (fun w h => hd (.inl ⟨w, h⟩)) ⟨.here, fun _ h => h⟩⟩
  refine .inr (.inr ⟨?_, ?_⟩)
  · exact Ir.forever_of (P := fun s => ∃ a, Q s a) (fun s ⟨a, h⟩ => by
      obtain ⟨s', a', _, hp, _, _, h'⟩ := next s a h
      exact ⟨s', hp, a', h'⟩) ⟨a0, hq⟩
  · exact forever_of_blocks (P := fun a => ∃ s, Q s a) (fun a ⟨s, h⟩ => by
      obtain ⟨s', a', k, _, hk, hst, h'⟩ := next s a h
      exact ⟨k, a', hk, hst, s', h'⟩) ⟨_, hq⟩

theorem leaf_machine_run (hCheck : checkLeaf cfg M c hint tenv f = .ok ())
    (hfm : L.frameMode = hint.frameMode) (hEntry : EntryRel M f L c args m0 a0) :
    GoesWrong W M (initLeafIrState M f args m0) ∨
    EndsReached W M f L c tenv a0 (initLeafIrState M f args m0) a0 ∨
    (Ir.Forever W M (initLeafIrState M f args m0) ∧ RunsForever c tenv a0 a0) := by
  obtain ⟨M', hM, hck⟩ := accepted_closed hCheck
  have C := close_goal W M M' f hM
  rcases closed_machine_run (W := W) hck hfm (closed_entry (close_same hM) hEntry) with ⟨w, h⟩ | ⟨e, h, hr⟩ | ⟨h, hr⟩
  · exact .inl ⟨w, C.back _ _ _ h⟩
  · refine .inr (.inl ⟨e, C.back _ _ _ h, ?_⟩)
    cases e with
    | ret v m => obtain ⟨k, a', hs, he⟩ := hr; exact ⟨k, a', hs, closed_exit (close_same hM) he⟩
    | trap kind site m => exact hr
    | wrong w => exact hr
  · exact .inr (.inr ⟨C.backForever _ _ h, hr⟩)

theorem leaf_runs_init (hCheck : checkLeaf cfg M c hint tenv f = .ok ())
    (hfm : L.frameMode = hint.frameMode) (hEntry : EntryRel M f L c args m0 a0)
    (hinit : ReadsInit W M (initLeafIrState M f args m0)) {s s' : Ir.State} {tr : List Ir.Event}
    (h : Ir.Runs W M s tr s') (hr : IrRunsInit W M (initLeafIrState M f args m0) s) :
    tr = [] ∧ IrRunsInit W M (initLeafIrState M f args m0) s' := by
  induction h with
  | here _ => exact ⟨rfl, hr⟩
  | more hs _ ih =>
    cases hs with
    | silent hst =>
      obtain ⟨h1, h2⟩ := ih (hr.snoc ⟨hinit _ hr, _, hst⟩)
      exact ⟨h1, h2⟩
    | outside hst _ => exact (leaf_no_ask hCheck hfm hEntry hr (hinit _ hr) hst).elim

theorem leaf_every_run (hCheck : checkLeaf cfg M c hint tenv f = .ok ())
    (hfm : L.frameMode = hint.frameMode) (hEntry : EntryRel M f L c args m0 a0)
    (hinit : ReadsInit W M (initLeafIrState M f args m0)) :
    (∀ tr e, Ir.Ends W M (initLeafIrState M f args m0) tr e →
      tr = [] ∧ ((∃ w, e = .wrong w) ∨ EndReached M f L c tenv a0 a0 e)) ∧
    (∀ tr o as m, ¬ Ir.Asks W M (initLeafIrState M f args m0) tr o as m) ∧
    (Ir.Forever W M (initLeafIrState M f args m0) → RunsForever c tenv a0 a0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro tr e ⟨s, ch, hr, hs⟩
    obtain ⟨h1, h2⟩ := leaf_runs_init hCheck hfm hEntry hinit hr (.here _)
    exact ⟨h1, leaf_ends (W := W) hCheck hfm hEntry ⟨s, ch, h2, hinit _ h2, hs⟩⟩
  · intro tr o as m ⟨s, ch, k, hr, hs, _⟩
    obtain ⟨_, h2⟩ := leaf_runs_init hCheck hfm hEntry hinit hr (.here _)
    exact leaf_no_ask hCheck hfm hEntry h2 (hinit _ h2) hs
  · intro ⟨g, h0, hg⟩
    have hstep : ∀ i, IrRunsInit W M (initLeafIrState M f args m0) (g i) →
        IrStepInit W M (g i) (g (i + 1)) := by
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
    exact leaf_forever hCheck hfm hEntry ⟨g, h0, fun i => hstep i (hall i)⟩

theorem ir_runs_of_init {s s' : Ir.State} (h : IrRunsInit W M s s') : Ir.Runs W M s [] s' := by
  induction h with
  | here _ => exact .here _
  | more h1 _ ih => obtain ⟨_, _, h1⟩ := h1; exact .more (.silent h1) ih

theorem ir_forever_of_init {s : Ir.State} (h : IrForeverInit W M s) : Ir.Forever W M s := by
  obtain ⟨g, h0, hg⟩ := h
  exact ⟨g, h0, fun i => let ⟨_, _, hs⟩ := hg i; .silent hs⟩

theorem ir_ends_of_init {s : Ir.State} {e : Ir.End} (h : IrEndsInit W M s e) : Ir.Ends W M s [] e := by
  obtain ⟨s', ch, hr, _, hs⟩ := h
  exact ⟨s', ch, ir_runs_of_init hr, hs⟩

theorem leaf_forever_iff (hCheck : checkLeaf cfg M c hint tenv f = .ok ())
    (hfm : L.frameMode = hint.frameMode) (hEntry : EntryRel M f L c args m0 a0)
    (hinit : ReadsInit W M (initLeafIrState M f args m0))
    (hright : ¬ GoesWrong W M (initLeafIrState M f args m0)) :
    Ir.Forever W M (initLeafIrState M f args m0) ↔ RunsForever c tenv a0 a0 := by
  refine ⟨(leaf_every_run hCheck hfm hEntry hinit).2.2, fun hf => ?_⟩
  rcases leaf_machine_run (W := W) hCheck hfm hEntry with h | ⟨e, _, hr⟩ | ⟨h, _⟩
  · exact (hright h).elim
  · exact (hr.not_forever fun hs => forever_not_term hEntry.outside hs hf).elim
  · exact h

end Leaf

namespace Spin

private def spinBytes (words : List (BitVec 32)) : ByteArray :=
  ByteArray.mk (words.flatMap (fun w =>
    [UInt8.ofNat (w.toNat % 256),
     UInt8.ofNat ((w.toNat / 256) % 256),
     UInt8.ofNat ((w.toNat / 65536) % 256),
     UInt8.ofNat ((w.toNat / 16777216) % 256)])).toArray

def module : Ir.Module where
  tab := {
    target := "aarch64-none"
    release := true
    types := { keys := #[.int false .w64], shapes := #[none], lays := #[⟨8, 8, []⟩] }
    decls := []
    strs := #[]
    sites := #[]
    statics := #[]
    main := none
    init := none
    cell := none
  }
  level := .opt
  fns := #[some {
    head := {
      name := { id := [0], unchecked := false }
      path := "spin"
      gargs := []
      params := []
      ret := none
      needs := []
      symbol := none
      library := none
      variadic := false
      known := false
      altstack := false
      unbuilt := false
      site := none
      hasBody := true
    }
    claims := []
    body := some #[
      { params := []
        insts := #[]
        term := .br ⟨1, [.int 0 (some 0)]⟩ },
      { params := [(1, 0)]
        insts := #[
          { res := some 2
            op := .total .addWrap
            ty := some 0
            tys := [some 0, some 0]
            args := [.val 1, .int 1 (some 0)]
            site := none }
        ]
        term := .br ⟨1, [.val 2]⟩ }
    ]
  }]

def code : Code where
  base := 0x1000#64
  bytes := spinBytes [0xd280_0001#32, 0x9100_0421#32, 0x17ff_ffff#32]

def badCode : Code where
  base := 0x1000#64
  bytes := spinBytes [0xd280_0001#32, 0x9100_0421#32, 0xd65f_03c0#32]

def hint : FnHint :=
  { FnHint.empty 0 with
    blocks := [.atPc 1 0x04]
    locs := [{ val := 1, place := .regX 1, lo := 0x04, hi := 0x0c }] }

def layout : Layout where
  codeSpan := ⟨0x1000#64, 12, []⟩
  frameSpan := ⟨0x2000#64, 0, []⟩
  guardSpan := ⟨0x3000#64, 4096, []⟩
  entrySp := 0x4000#64
  frameMode := .frameless

def initState : A64.State where
  gprs := fun i => if i.val = 30 then 0x5000#64 else 0#64
  sp := 0x4000#64
  pc := 0x1000#64
  nzcv := A64.Nzcv.zero
  mem := fun a => code.readU8 a
  sysregs := fun _ => 0#64

theorem checks : checkLeaf {} module code hint TrapEnv.bytesOnly 0 = .ok () := by
  have h : (checkLeaf {} module code hint TrapEnv.bytesOnly 0).isOk = true := by decide +kernel
  cases hc : checkLeaf {} module code hint TrapEnv.bytesOnly 0 with
  | error e => rw [hc] at h; cases h
  | ok u => cases u; rfl

theorem returning_code_refused :
    (checkLeaf {} module badCode hint TrapEnv.bytesOnly 0).isOk = false := by
  decide +kernel

theorem entry : EntryRel module 0 layout code [] Ir.Mem.empty initState := by
  refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, ?_, ?_, by decide,
    ⟨List.Pairwise.nil, (fun _ h => nomatch h),
      (fun _ _ h => by simp [Ir.Mem.empty, Ir.Mem.byte] at h)⟩, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, ?_⟩
  · intro _ h; nomatch h
  · intro _ h; cases h
  · exact ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, rfl⟩
  · exact ⟨rfl, fun _ h => nomatch h⟩
  · intro _ _; rfl
  · intro _ h; nomatch h
  · exact .plain ⟨fun _ hi => by simp [layout] at hi, fun _ => rfl⟩ rfl (by decide +kernel)
  · intro _ h; nomatch h
  · intro k t v ht _
    simp at ht

theorem ir_forever (W : Ir.World) : IrForeverInit W module (initLeafIrState module 0 [] Ir.Mem.empty) := by
  let P : Ir.State → Prop := fun s => ∃ env : Ir.Env, ∃ m : Ir.Mem,
    s = ⟨[⟨0, 0, 0, env, [], .none⟩], m⟩ ∨ s = ⟨[⟨0, 1, 0, env, [], .none⟩], m⟩ ∨
    s = ⟨[⟨0, 1, 1, env, [], .none⟩], m⟩
  have next : ∀ x : {s // P s}, ∃ s', IrStepInit W module x.1 s' ∧ P s' := by
    rintro ⟨_, env, m, rfl | rfl | rfl⟩
    · exact ⟨_, ⟨trivial, ⟨false, [], fun _ => 0⟩, rfl⟩, _, _, .inr (.inl rfl)⟩
    · exact ⟨_, ⟨trivial, ⟨false, [], fun _ => 0⟩, rfl⟩, _, _, .inr (.inr rfl)⟩
    · exact ⟨_, ⟨trivial, ⟨false, [], fun _ => 0⟩, rfl⟩, _, _, .inr (.inl rfl)⟩
  let g : Nat → {s // P s} := fun n =>
    Nat.rec ⟨initLeafIrState module 0 [] Ir.Mem.empty, ∅, Ir.Mem.empty, .inl rfl⟩ (fun _ x => ⟨Classical.choose (next x), (Classical.choose_spec (next x)).2⟩) n
  exact ⟨fun n => (g n).1, rfl, fun i => (Classical.choose_spec (next (g i))).1⟩

theorem runs_forever : RunsForever code TrapEnv.bytesOnly initState initState := by
  let W : Ir.World := {
    fnAddr := fun _ => 0#64
    fnAt := fun _ => none
    strAddr := fun _ => 0#64
    staticAddr := fun _ => 0#64
    table := fun _ => 0#64
    pure := fun _ _ _ _ => 0
    trap := fun _ _ _ => none
    other := fun _ _ _ _ => 0
    outside := fun _ _ _ _ _ _ => False
    less := fun h => False.elim h
    slots := fun h => False.elim h
    ok := fun h => False.elim h }
  exact leaf_forever checks rfl entry (ir_forever W)

end Spin

end A64Leaf
