import IrDrop.Cut
set_option autoImplicit false

namespace Ir.Drop

variable {W : World} {F : Fixed} {I O A B M : Module}

def Inside (I O : Module) (s : State) : Prop := ∀ fr ∈ s.frames, gone I O fr.fn = false

def nextAct (F : Fixed) (M : Module) (c : Choice) (s : State) : Option (Inst × Act) :=
  match s.frames with
  | [] => none
  | fr :: _ => (M.block? fr.fn fr.blk).bind fun b => (b.insts[fr.pos]?).bind fun i =>
      if i.op = .slot then none else some (i, act F M.tab s.mem c.fill i.op i.ty i.tys (i.args.map (opnd F M.tab fr.env)))

def Strays (F : Fixed) (I O : Module) (s : State) : Prop :=
  ∃ c i f as st, nextAct F I c s = some (i, .call f as st) ∧ gone I O f = true

theorem Cut.enter (C : Cut I O) {f : FnId} (k : gone I O f = false) (c : Choice) (as : List Val) (d : Dest) (m : Mem) :
    Ir.enter O c f as d m = Ir.enter I c f as d m := by
  unfold Ir.enter
  rw [C.block k, C.tab]

theorem Cut.jump (C : Cut I O) {fr : Frame} (k : gone I O fr.fn = false) (rest : List Frame) (m : Mem) (t : Target) :
    Ir.jump F O fr rest m t = Ir.jump F I fr rest m t := by
  unfold Ir.jump
  rw [C.block k, C.tab]

theorem Cut.term (C : Cut I O) {fr : Frame} (k : gone I O fr.fn = false) (rest : List Frame) (m : Mem) (t : Term) :
    stepTerm F O fr rest m t = stepTerm F I fr rest m t := by
  unfold stepTerm
  cases t <;> simp only [C.jump k, C.tab]

theorem Cut.act (C : Cut I O) {c : Choice} {fr : Frame} {rest : List Frame} {m : Mem} {i : Inst} {a : Act}
    (k : ∀ f as st, a = .call f as st → gone I O f = false) : stepAct O c fr rest m i a = stepAct I c fr rest m i a := by
  unfold stepAct
  cases a with
  | call f as st => simp only [C.same f (k f as st rfl), C.enter (k f as st rfl), C.tab]
  | _ => simp only [C.tab]

theorem Cut.step (C : Cut I O) {s : State} (k : Inside I O s) (h : ¬ Strays F I O s) (c : Choice) :
    Ir.step F O c s = Ir.step F I c s := by
  obtain ⟨frs, m⟩ := s
  cases frs with
  | nil => rfl
  | cons fr rest =>
    have kf := k fr (by simp)
    unfold Ir.step
    dsimp only
    rw [C.block kf]
    cases hb : I.block? fr.fn fr.blk with
    | none => rfl
    | some b =>
      dsimp only
      cases hi : b.insts[fr.pos]? with
      | none => exact C.term kf ..
      | some i =>
        dsimp only
        unfold stepInst
        by_cases ho : i.op = .slot
        · simp only [ho, ite_true]
        · simp only [ho, ite_false]
          rw [← C.tab]
          refine C.act fun f as st e => ?_
          cases hg : gone I O f with
          | false => rfl
          | true =>
            refine absurd ⟨c, i, f, as, st, ?_, hg⟩ h
            simp only [nextAct, hb, hi, Option.bind_some, ho, ite_false, e]

theorem jump_inside {fr : Frame} {rest : List Frame} {m : Mem} {t : Target} {s : State} (k : gone I O fr.fn = false)
    (kr : ∀ g ∈ rest, gone I O g.fn = false) (h : jump F M fr rest m t = .next s) : Inside I O s := by
  unfold jump at h
  split at h
  · cases h
  · cases h
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact k
    · exact kr g hg

theorem term_inside {fr : Frame} {rest : List Frame} {m : Mem} {t : Term} {s : State} (k : gone I O fr.fn = false)
    (kr : ∀ g ∈ rest, gone I O g.fn = false) (h : stepTerm F M fr rest m t = .next s) : Inside I O s := by
  unfold stepTerm at h
  split at h
  · exact jump_inside k kr h
  · exact jump_inside k kr h
  · exact jump_inside k kr h
  · dsimp only at h
    split at h
    · cases h
    · cases h
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · have := kr _ List.mem_cons_self
        exact this
      · exact kr g (List.mem_cons_of_mem _ hg)
  · cases h

theorem after_inside {fr : Frame} {rest : List Frame} {m : Mem} (k : gone I O fr.fn = false)
    (kr : ∀ g ∈ rest, gone I O g.fn = false) (d : Option Vid) (v : Option Val) : Inside I O ⟨fr.after d v :: rest, m⟩ := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl | hg
  · exact k
  · exact kr g hg

theorem enter_fn {c : Choice} {f : FnId} {as : List Val} {d : Dest} {m m' : Mem} {fr : Frame}
    (h : enter M c f as d m = .go fr m') : fr.fn = f := by
  unfold enter at h
  repeat' (first | (cases h; done) | (cases h; rfl) | split at h)

theorem step_inside {s : State} (k : Inside I O s) (n : ¬ Strays F I O s) {c : Choice} :
    (∀ s', step F I c s = .next s' → Inside I O s') ∧
      ∀ o as r x m, step F I c s = .ask o as r → Inside I O (r x m) := by
  obtain ⟨frs, m0⟩ := s
  cases frs with
  | nil => exact ⟨fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩
  | cons fr rest =>
    have kf := k fr (by simp)
    have kr : ∀ g ∈ rest, gone I O g.fn = false := fun g hg => k g (by simp [hg])
    unfold step
    dsimp only
    cases hb : I.block? fr.fn fr.blk with
    | none => exact ⟨fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩
    | some b =>
      dsimp only
      cases hi : b.insts[fr.pos]? with
      | none =>
        dsimp only
        refine ⟨fun s' h => term_inside kf kr h, fun o as r x m h => ?_⟩
        unfold stepTerm at h
        repeat' (first | (cases h; done) | split at h | unfold jump at h)
      | some i =>
        dsimp only
        unfold stepInst
        by_cases ho : i.op = .slot
        · simp only [ho, ite_true]
          cases fr.slots[fr.pos]? with
          | none => exact ⟨fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩
          | some r => exact ⟨fun _ h => (by cases h; exact after_inside kf kr _ _), fun _ _ _ _ _ h => (by cases h)⟩
        · simp only [ho, ite_false]
          generalize ha : act F I.tab m0 c.fill i.op i.ty i.tys (i.args.map (opnd F I.tab fr.env)) = a
          cases a with
          | val v m' => exact ⟨fun _ h => (by cases h; exact after_inside kf kr _ _), fun _ _ _ _ _ h => (by cases h)⟩
          | trap t => exact ⟨fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩
          | wrong w => exact ⟨fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩
          | ask o as => exact ⟨fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h; exact after_inside kf kr _ _)⟩
          | call f as st =>
            have hg : gone I O f = false := by
              cases hg : gone I O f with
              | false => rfl
              | true =>
                refine absurd ⟨c, i, f, as, st, ?_, hg⟩ n
                simp only [nextAct, hb, hi, Option.bind_some, ho, ite_false, ha]
            unfold stepAct
            dsimp only
            refine ⟨fun s' h => ?_, fun o as' r x m h => ?_⟩
            · split at h
              · cases h
              · split at h
                · cases h
                · split at h
                  · cases h
                  · split at h
                    · split at h
                      · rename_i fr' m' he
                        cases h
                        intro g hm
                        rcases List.mem_cons.mp hm with rfl | hm
                        · rw [enter_fn he]; exact hg
                        · exact after_inside (m := m0) kf kr _ _ g hm
                      · cases h
                      · cases h
                    · cases h
            · split at h
              · cases h
              · split at h
                · cases h
                · split at h
                  · cases h
                    exact after_inside kf kr _ _
                  · split at h
                    · split at h <;> cases h
                    · cases h

def Alike (W : World) (A B : Module) (s : State) : Prop :=
  ∀ tr t, Runs W A s tr t → ∀ c, step W.toFixed A c t = step W.toFixed B c t

theorem move {s s' : State} {tr : List Event} (e : ∀ c, step W.toFixed A c s = step W.toFixed B c s) (h : Step W A s tr s') :
    Step W B s tr s' := by
  cases h with
  | silent h => exact .silent (e _ ▸ h)
  | outside h w => exact .outside (e _ ▸ h) w

theorem Alike.later {s t : State} {tr : List Event} (h : Alike W A B s) (k : Runs W A s tr t) : Alike W A B t :=
  fun _ _ r => h _ _ (k.append r)

theorem Alike.to {s t : State} {tr : List Event} (h : Alike W A B s) (k : Runs W A s tr t) : Runs W B s tr t := by
  induction k with
  | here s => exact .here s
  | more a _ ih => exact .more (move (h _ _ (.here _)) a) (ih (h.later (.one a)))

theorem Alike.from {s t : State} {tr : List Event} (h : Alike W A B s) (k : Runs W B s tr t) : Runs W A s tr t := by
  induction k with
  | here s => exact .here s
  | more a _ ih =>
    have a' := move (fun c => (h _ _ (.here _) c).symm) a
    exact .more a' (ih (h.later (.one a')))

theorem Alike.symm {s : State} (h : Alike W A B s) : Alike W B A s := fun _ _ r c => (h _ _ (h.from r) c).symm

theorem Alike.runs {s t : State} {tr : List Event} (h : Alike W A B s) : Runs W A s tr t ↔ Runs W B s tr t := ⟨h.to, h.from⟩

theorem Alike.ends {s : State} {tr : List Event} {e : End} (h : Alike W A B s) : Ends W A s tr e ↔ Ends W B s tr e :=
  ⟨fun ⟨t, c, r, k⟩ => ⟨t, c, h.to r, h _ _ r c ▸ k⟩, fun ⟨t, c, r, k⟩ => ⟨t, c, h.from r, h.symm _ _ r c ▸ k⟩⟩

theorem Alike.asks {s : State} {tr : List Event} {o : Ask} {as : List Val} {m : Mem} (h : Alike W A B s) :
    Asks W A s tr o as m ↔ Asks W B s tr o as m :=
  ⟨fun ⟨t, c, q, r, k, e⟩ => ⟨t, c, q, h.to r, h _ _ r c ▸ k, e⟩, fun ⟨t, c, q, r, k, e⟩ => ⟨t, c, q, h.from r, h.symm _ _ r c ▸ k, e⟩⟩

theorem Alike.forever_to {s : State} (h : Alike W A B s) (k : Forever W A s) : Forever W B s := by
  obtain ⟨f, h0, hf⟩ := k
  have r : ∀ n, Runs W A s [] (f n) := fun n => by
    induction n with
    | zero => exact h0 ▸ .here _
    | succ n ih => exact ih.silent (.one (hf n))
  exact ⟨f, h0, fun n => move (h _ _ (r n)) (hf n)⟩

theorem Alike.stream_to {s : State} {es : Nat → Event} (h : Alike W A B s) (k : Stream W A s es) : Stream W B s es := by
  obtain ⟨f, h0, hf⟩ := k
  have r : ∀ n, Alike W A B (f n) := fun n => by
    induction n with
    | zero => exact h0 ▸ h
    | succ n ih => exact ih.later (hf n)
  exact ⟨f, h0, fun n => (r n).to (hf n)⟩

theorem Alike.forever {s : State} (h : Alike W A B s) : Forever W A s ↔ Forever W B s := ⟨h.forever_to, h.symm.forever_to⟩

theorem Alike.stream {s : State} {es : Nat → Event} (h : Alike W A B s) : Stream W A s es ↔ Stream W B s es :=
  ⟨h.stream_to, h.symm.stream_to⟩

theorem Alike.follows {s : State} (h : Alike W A B s) : Follows W A s B s where
  ends _ e k := .inl ⟨e, h.ends.mpr k, .refl e⟩
  part _ t k := .inl ⟨t, h.from k⟩
  asks _ _ _ m k := .inl ⟨m, h.asks.mpr k, .refl m⟩
  loops _ t k f := .inl ⟨t, h.from k, (h.later (h.from k)).forever.mpr f⟩
  streams _ k := .inl (h.stream.mpr k)

def Safe (W : World) (I O : Module) (s : State) : Prop := ∀ tr t, Runs W I s tr t → ¬ Strays W.toFixed I O t

theorem Safe.inside {s t : State} {tr : List Event} (h : Safe W I O s) (k : Inside I O s) (r : Runs W I s tr t) : Inside I O t := by
  induction r with
  | here => exact k
  | more a _ ih =>
    refine ih (fun _ _ r => h _ _ ((Runs.one a).append r)) ?_
    cases a with
    | silent e => exact (step_inside k (h _ _ (.here _))).1 _ e
    | outside e _ => exact (step_inside k (h _ _ (.here _))).2 _ _ _ _ _ e

theorem Cut.alike_from (C : Cut I O) {s : State} (k : Inside I O s) (h : Safe W I O s) : Alike W I O s :=
  fun _ _ r c => (C.step (h.inside k r) (h _ _ r) c).symm

theorem Cut.start (C : Cut I O) {f : FnId} (k : gone I O f = false) (c : Choice) (as : List Val) (m : Mem) :
    Ir.start O c f as m = Ir.start I c f as m := by
  unfold Ir.start
  rw [C.enter k]

theorem start_inside {c : Choice} {f : FnId} {as : List Val} {m : Mem} {s : State} (k : gone I O f = false)
    (h : start M c f as m = some s) : Inside I O s := by
  unfold start at h
  split at h
  · rename_i fr m' he
    cases h
    intro g hg
    rcases List.mem_singleton.mp hg with rfl
    rw [enter_fn he]
    exact k
  · cases h

theorem Cut.alike (C : Cut I O) {f : FnId} (k : gone I O f = false) {c : Choice} {as : List Val} {m : Mem} {s : State}
    (h : Ir.start I c f as m = some s) (safe : Safe W I O s) : Ir.start O c f as m = some s ∧ Alike W I O s :=
  ⟨(C.start k c as m).trans h, C.alike_from (start_inside k h) safe⟩

theorem act_calls {T : Tables} {m : Mem} {fill : Raw} {op : Op} {ty : Option Ty} {tys : List (Option Ty)} {as xs : List Val}
    {f : FnId} {st : Bool} (h : Ir.act F T m fill op ty tys as = .call f xs st) :
    op = .call f ∨ (op = .cpuInit ∧ T.init = some f) ∨ (op = .callOnStack ∧ T.main = some f) ∨
      ((op = .callInd ∨ op = .callOnStack) ∧ ∃ w, F.fnAt w = some f) := by
  cases op with
  | call g =>
    simp only [Ir.act, Types.param, Op.lanewise, Op.scalar, Bool.false_and, Bool.or_self, Bool.false_eq_true, ite_false] at h
    cases h
    exact .inl rfl
  | cpuInit =>
    simp only [Ir.act, Types.param, Op.lanewise, Op.scalar, Bool.false_and, Bool.or_self, Bool.false_eq_true, ite_false] at h
    split at h
    · rename_i g e; cases h; exact .inr (.inl ⟨rfl, e⟩)
    · cases h
  | callInd =>
    simp only [Ir.act, Types.param, Op.lanewise, Op.scalar, Bool.false_and, Bool.or_self, Bool.false_eq_true, ite_false] at h
    split at h
    · split at h
      · rename_i e; cases h; exact .inr (.inr (.inr ⟨.inl rfl, _, e⟩))
      · cases h
    · cases h
  | callOnStack =>
    simp only [Ir.act, Types.param, Op.lanewise, Op.scalar, Bool.false_and, Bool.or_self, Bool.false_eq_true, ite_false] at h
    split at h
    · split at h
      · rename_i e; cases h; exact .inr (.inr (.inl ⟨rfl, e⟩))
      · cases h
    · split at h
      · rename_i e; cases h; exact .inr (.inr (.inr ⟨.inr rfl, _, e⟩))
      · cases h
  | _ =>
    exfalso
    simp only [Ir.act, Fixed.lanes, loadAt, storeAt, vecMem, runLoad, runStore] at h
    repeat' (first | (cases h; done) | split at h)

theorem mem_refs {H : Hooks} {f g : FnId} {b : Bid} {k : Block} {p : Nat} {i : Inst} (hb : M.block? f b = some k)
    (hi : k.insts[p]? = some i) (hg : g ∈ instRefs H M.tab i) : g ∈ refs H M f := by
  unfold Module.block? at hb
  obtain ⟨bs, h1, h2⟩ := Option.bind_eq_some_iff.mp hb
  unfold refs
  rw [h1]
  refine List.mem_flatMap.mpr ⟨k, ?_, List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨i, ?_, hg⟩))⟩
  · exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? h2)
  · exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? hi)

theorem Cut.strays (C : Cut I O) {s : State} (k : Inside I O s) (h : Strays F I O s) :
    ∃ c i f as st, nextAct F I c s = some (i, .call f as st) ∧ gone I O f = true ∧ (i.op = .callInd ∨ i.op = .callOnStack) ∧
      ∃ w, F.fnAt w = some f := by
  obtain ⟨c, i, f, as, st, h1, h2⟩ := h
  refine ⟨c, i, f, as, st, h1, h2, ?_⟩
  obtain ⟨frs, m⟩ := s
  unfold nextAct at h1
  cases frs with
  | nil => cases h1
  | cons fr rest =>
    dsimp only at h1
    obtain ⟨b, hb, h1⟩ := Option.bind_eq_some_iff.mp h1
    obtain ⟨j, hj, h1⟩ := Option.bind_eq_some_iff.mp h1
    split at h1
    · cases h1
    · obtain ⟨rfl, ha⟩ := Prod.mk.inj (Option.some.inj h1)
      have no : f ∈ instRefs (Hooks.of I) I.tab j → False := fun hm => by
        rw [C.closed _ _ (k fr (by simp)) (mem_refs hb hj hm)] at h2
        cases h2
      rcases act_calls ha with e | ⟨e, t⟩ | ⟨e, t⟩ | e
      · exact (no (by simp [instRefs, Face.instGoals, e])).elim
      · exact (no (by simp [instRefs, hidden, e, t])).elim
      · exact (no (by simp [instRefs, hidden, e, t])).elim
      · exact e

def Placed (W : World) (I O : Module) : Prop := ∀ w f, W.fnAt w = some f → gone I O f = false

theorem Cut.safe (C : Cut I O) (h : Placed W I O) {s : State} (k : Inside I O s) : Safe W I O s := by
  intro tr t r
  have hn : ∀ {t}, Inside I O t → ¬ Strays W.toFixed I O t := fun ht hs => by
    obtain ⟨_, _, f, _, _, _, hg, _, w, hw⟩ := C.strays ht hs
    rw [h w f hw] at hg
    cases hg
  suffices Inside I O t from hn this
  induction r with
  | here => exact k
  | more a _ ih =>
    refine ih ?_
    cases a with
    | silent e => exact (step_inside k (hn k)).1 _ e
    | outside e _ => exact (step_inside k (hn k)).2 _ _ _ _ _ e

def Kept (I O : Module) (f : FnId) : Prop := gone I O f = false

theorem Cut.runs_same (C : Cut I O) (h : Placed W I O) {f : FnId} (k : Kept I O f) (c : Choice) (as : List Val) (m : Mem) :
    Ir.start O c f as m = Ir.start I c f as m ∧ ∀ s, Ir.start I c f as m = some s → Alike W I O s :=
  ⟨C.start k c as m, fun _ e => C.alike_from (start_inside k e) (C.safe h (start_inside k e))⟩

theorem Cut.refines (C : Cut I O) (h : Placed W I O) : RefinesOn (Kept I O) W I O where
  tab := C.tab
  head _ _ k e := (C.head k).trans e
  starts _ _ k _ := fun ⟨c, t, e⟩ => ⟨c, t, (C.start k ..).trans e⟩
  run f as m c t k _ _ e := by
    have e' := (C.start k c as m).symm.trans e
    exact ⟨c, t, e', ((C.runs_same h k c as m).2 t e').follows⟩

theorem Cut.refined (C : Cut I O) (h : Placed W I O) : RefinesOn (Kept I O) W O I where
  tab := C.tab.symm
  head _ _ k e := (C.head k).symm.trans e
  starts _ _ k _ := fun ⟨c, t, e⟩ => ⟨c, t, (C.start k ..).symm.trans e⟩
  run _ as m c t k _ _ e := ⟨c, t, (C.start k c as m).trans e, ((C.runs_same h k c as m).2 t e).symm.follows⟩

theorem Cut.after (C : Cut M O) (h : Placed W M O) (k : Refines W I M) : RefinesOn (Kept M O) W I O :=
  (k.mono fun _ _ => trivial).trans (C.refines h)

def Taken (M : Module) (g : FnId) : Prop :=
  ∃ f b k, M.block? f b = some k ∧
    ((∃ i ∈ k.insts.toList, i.op = .fnMake g ∨ Opnd.fn g ∈ i.args) ∨ Opnd.fn g ∈ k.term.opnds)

theorem Cut.taken (C : Cut I O) {g : FnId} (h : Taken O g) : Kept I O g := by
  obtain ⟨f, b, k, hb, h⟩ := h
  have kf : gone I O f = false := by
    unfold Module.block? at hb
    obtain ⟨bs, h1, _⟩ := Option.bind_eq_some_iff.mp hb
    simp [gone, h1]
  have hb' := (C.block kf b).symm.trans hb
  refine C.closed f g kf ?_
  rcases h with ⟨i, hi, h⟩ | h
  · obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp hi
    refine mem_refs hb' (p := p) (by simpa using hp) (List.mem_append.mpr (.inl ?_))
    unfold Face.instGoals
    rcases h with h | h
    · simp [h]
    · exact List.mem_append.mpr (.inr (List.mem_filterMap.mpr ⟨_, h, rfl⟩))
  · unfold Module.block? at hb'
    obtain ⟨bs, h1, h2⟩ := Option.bind_eq_some_iff.mp hb'
    unfold refs
    rw [h1]
    refine List.mem_flatMap.mpr ⟨k, Array.mem_toList_iff.mpr (Array.mem_of_getElem? h2), List.mem_append.mpr (.inr ?_)⟩
    exact List.mem_filterMap.mpr ⟨_, h, rfl⟩

theorem Cut.placed (C : Cut I O) (h : ∀ w g, W.fnAt w = some g → Root I g ∨ Taken O g) : Placed W I O :=
  fun w g e => (h w g e).elim (C.rooted g) C.taken

inductive Reached (I O : Module) : FnId → Prop
  | root {f : FnId} : Root I f → Reached I O f
  | step {f g : FnId} : Reached I O f → g ∈ refs (Hooks.of I) I f → Reached I O g

theorem Cut.reached (C : Cut I O) {f : FnId} (h : Reached I O f) : Kept I O f := by
  induction h with
  | root r => exact C.rooted _ r
  | step _ r ih => exact C.closed _ _ ih r

end Ir.Drop
