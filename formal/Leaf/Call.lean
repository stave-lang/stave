import Ir.Walk

set_option autoImplicit false

namespace Leaf

open Ir (World Module Frame Dest Mem Val FnId Fixed Choice Event)

def under (d : Dest) (rest : List Frame) : List Frame → List Frame
  | [] => rest
  | [b] => { b with dest := d } :: rest
  | x :: y :: l => x :: under d rest (y :: l)

def lift (d : Dest) (rest : List Frame) (s : Ir.State) : Ir.State := ⟨under d rest s.frames, s.mem⟩

theorem under_cons (d : Dest) (rest : List Frame) (x : Frame) {l : List Frame} (h : l ≠ []) :
    under d rest (x :: l) = x :: under d rest l := by
  cases l with
  | nil => exact absurd rfl h
  | cons y l => rfl

theorem under_ne (d : Dest) (rest : List Frame) {l : List Frame} (h : l ≠ []) : under d rest l ≠ [] := by
  match l, h with
  | [b], _ => simp [under]
  | x :: y :: l, _ => simp [under]

theorem under_under (d e : Dest) (rest below : List Frame) (hb : below ≠ []) :
    ∀ l : List Frame, l ≠ [] → under d rest (under e below l) = under e (under d rest below) l
  | [], h => absurd rfl h
  | [b], _ => by simp only [under]; exact under_cons _ _ _ hb
  | x :: y :: l, _ => by
    have ih := under_under d e rest below hb (y :: l) (by simp)
    simp only [under]
    rw [under_cons _ _ _ (under_ne _ _ (by simp)), ih]

theorem under_fns (d : Dest) (rest : List Frame) :
    ∀ l : List Frame, (under d rest l).map (·.fn) = l.map (·.fn) ++ rest.map (·.fn)
  | [] => rfl
  | [b] => rfl
  | x :: y :: l => by
    have ih := under_fns d rest (y :: l)
    simp only [under, List.map_cons, List.cons_append] at ih ⊢
    rw [ih]

def liftOut (d : Dest) (rest : List Frame) : Ir.Out → Ir.Out
  | .next s => .next (lift d rest s)
  | .ask o as k => .ask o as fun r m => lift d rest (k r m)
  | .fin e => .fin e
  | .noChoice => .noChoice

def back (d : Dest) (rest : List Frame) (v : Option Val) (m : Mem) : Ir.Out :=
  match rest with
  | [] => .fin (.ret v m)
  | g :: tl => .next ⟨{ g with env := Ir.give g.env d v } :: tl, m⟩

structure Lifted (d : Dest) (rest : List Frame) (o p : Ir.Out) : Prop where
  same : (∀ v m, o ≠ .fin (.ret v m)) → p = liftOut d rest o
  ret : ∀ v m, o = .fin (.ret v m) → p = back d rest v m
  next : ∀ s, o = .next s → s.frames ≠ []
  ask : ∀ q as k r m, o = .ask q as k → (k r m).frames ≠ []

theorem lifted_next {d : Dest} {rest : List Frame} {s : Ir.State} (h : s.frames ≠ []) :
    Lifted d rest (.next s) (.next (lift d rest s)) :=
  ⟨fun _ => rfl, (fun _ _ h => nomatch h), (fun _ e => by cases e; exact h), (fun _ _ _ _ _ h => nomatch h)⟩

theorem lifted_wrong {d : Dest} {rest : List Frame} {w : Ir.Wrong} :
    Lifted d rest (.fin (.wrong w)) (.fin (.wrong w)) :=
  ⟨fun _ => rfl, (fun _ _ h => nomatch h), (fun _ h => nomatch h), (fun _ _ _ _ _ h => nomatch h)⟩

theorem lifted_trap {d : Dest} {rest : List Frame} {k : Ir.TrapKind} {st : Option Nat} {m : Mem} :
    Lifted d rest (.fin (.trap k st m)) (.fin (.trap k st m)) :=
  ⟨fun _ => rfl, (fun _ _ h => nomatch h), (fun _ h => nomatch h), (fun _ _ _ _ _ h => nomatch h)⟩

theorem lifted_none {d : Dest} {rest : List Frame} : Lifted d rest .noChoice .noChoice :=
  ⟨fun _ => rfl, (fun _ _ h => nomatch h), (fun _ h => nomatch h), (fun _ _ _ _ _ h => nomatch h)⟩

theorem lifted_ask {d : Dest} {rest : List Frame} {q : Ir.Ask} {as : List Val} {k : List UInt8 → Mem → Ir.State}
    (h : ∀ r m, (k r m).frames ≠ []) :
    Lifted d rest (.ask q as k) (.ask q as fun r m => lift d rest (k r m)) :=
  ⟨fun _ => rfl, (fun _ _ h => nomatch h), (fun _ h => nomatch h), (fun _ _ _ _ _ e => by cases e; exact h _ _)⟩

theorem enter_dest {M : Module} {c : Choice} {f : FnId} {as : List Val} (d e : Dest) (m : Mem) :
    Ir.enter M c f as e m = match Ir.enter M c f as d m with
      | .go fr m' => .go { fr with dest := e } m'
      | .noRoom => .noRoom
      | .bad => .bad := by
  unfold Ir.enter
  cases M.block? f 0 with
  | none => rfl
  | some b =>
    dsimp only
    split
    · rfl
    · cases Ir.place (Ir.slotLays M.tab.types b) c.slots m.live <;> rfl

theorem enter_none {M : Module} {c : Choice} {f : FnId} {as : List Val} {d : Dest} {m m' : Mem} {fr : Frame}
    (h : Ir.enter M c f as d m = .go fr m') : fr.dest = d := by
  unfold Ir.enter at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h; rfl

theorem lifted_act {M : Module} {c : Choice} {x : Frame} {tail : List Frame} {d : Dest} {rest : List Frame} {m : Mem}
    {i : Ir.Inst} {x' : Frame} {tail' : List Frame}
    (hu : ∀ (y : Option Ir.Vid) (v : Option Val), under d rest (x.after y v :: tail) = x'.after y v :: tail')
    (a : Ir.Act) : Lifted d rest (Ir.stepAct M c x tail m i a) (Ir.stepAct M c x' tail' m i a) := by
  have hn : ∀ (y : Option Ir.Vid) (v : Option Val) (m' : Mem),
      Lifted d rest (.next ⟨x.after y v :: tail, m'⟩) (.next ⟨x'.after y v :: tail', m'⟩) := by
    intro y v m'
    have h := lifted_next (d := d) (rest := rest) (s := ⟨x.after y v :: tail, m'⟩) (by simp)
    unfold lift at h
    rw [hu] at h
    exact h
  have ha : ∀ (q : Ir.Ask) (as : List Val),
      Lifted d rest (.ask q as fun r m' => ⟨x.after i.res (Ir.answer M.tab.types i.ty r) :: tail, m'⟩)
        (.ask q as fun r m' => ⟨x'.after i.res (Ir.answer M.tab.types i.ty r) :: tail', m'⟩) := by
    intro q as
    have h := lifted_ask (d := d) (rest := rest) (q := q) (as := as)
      (k := fun r m' => ⟨x.after i.res (Ir.answer M.tab.types i.ty r) :: tail, m'⟩) (fun _ _ => by simp)
    simp only [lift, hu] at h
    exact h
  cases a with
  | val v m' => exact hn _ _ _
  | trap k => exact lifted_trap
  | wrong w => exact lifted_wrong
  | ask o as => exact ha _ _
  | call g as st =>
    unfold Ir.stepAct
    dsimp only
    split
    · exact lifted_trap
    · split
      · exact lifted_wrong
      · split
        · exact ha _ _
        · split
          · split
            · rename_i fr' m' _
              have h := lifted_next (d := d) (rest := rest) (s := ⟨fr' :: x.after none none :: tail, m'⟩) (by simp)
              unfold lift at h
              rw [under_cons _ _ _ (by simp), hu] at h
              exact h
            · exact lifted_none
            · exact lifted_wrong
          · exact lifted_wrong

theorem lifted_jump {F : Fixed} {M : Module} {x : Frame} {tail : List Frame} {d : Dest} {rest : List Frame} {m : Mem}
    {x' : Frame} {tail' : List Frame} (hf : x'.fn = x.fn) (he : x'.env = x.env)
    (hu : ∀ (b : Ir.Bid) (e : Ir.Env),
      under d rest ({ x with blk := b, pos := 0, env := e } :: tail) = { x' with blk := b, pos := 0, env := e } :: tail')
    (t : Ir.Target) : Lifted d rest (Ir.jump F M x tail m t) (Ir.jump F M x' tail' m t) := by
  unfold Ir.jump
  rw [hf, he]
  split
  · exact lifted_wrong
  · rename_i b _
    have h := lifted_next (d := d) (rest := rest)
      (s := ⟨{ x with blk := t.blk, pos := 0, env := Ir.bind b.params (t.args.map (Ir.opnd F M.tab x.env)) x.env } :: tail, m⟩)
      (by simp)
    unfold lift at h
    rw [hu, hf] at h
    exact h

theorem step_lift {F : Fixed} {M : Module} {c : Choice} {d : Dest} {rest : List Frame} {s : Ir.State}
    (hs : s.frames ≠ []) : Lifted d rest (Ir.step F M c s) (Ir.step F M c (lift d rest s)) := by
  obtain ⟨frames, m⟩ := s
  have main : ∀ (x x' : Frame) (tail tail' : List Frame), x'.fn = x.fn → x'.blk = x.blk → x'.pos = x.pos →
      x'.env = x.env → x'.slots = x.slots →
      (∀ (y : Option Ir.Vid) (v : Option Val), under d rest (x.after y v :: tail) = x'.after y v :: tail') →
      (∀ (b : Ir.Bid) (e : Ir.Env), under d rest ({ x with blk := b, pos := 0, env := e } :: tail) =
        { x' with blk := b, pos := 0, env := e } :: tail') →
      (∀ o : Option Ir.Opnd, Lifted d rest (Ir.stepTerm F M x tail m (.ret o)) (Ir.stepTerm F M x' tail' m (.ret o))) →
      Lifted d rest (Ir.step F M c ⟨x :: tail, m⟩) (Ir.step F M c ⟨x' :: tail', m⟩) := by
    intro x x' tail tail' h1 h2 h3 h4 h5 ha hj hr
    unfold Ir.step
    dsimp only
    rw [h1, h2, h3]
    split
    · exact lifted_wrong
    · split
      · unfold Ir.stepInst
        split
        · rw [h5, h3]
          split
          · have h := fun (y : Option Ir.Vid) (v : Option Val) =>
              lifted_next (d := d) (rest := rest) (s := ⟨x.after y v :: tail, m⟩) (by simp)
            simp only [lift, ha] at h
            exact h _ _
          · exact lifted_wrong
        · rw [h4]
          exact lifted_act ha _
      · rename_i b _ _ _
        cases b.term with
        | br t => exact lifted_jump h1 h4 hj t
        | cbr q t f => unfold Ir.stepTerm; dsimp only; rw [h4]; exact lifted_jump h1 h4 hj _
        | switch q cs o => unfold Ir.stepTerm; dsimp only; rw [h4]; exact lifted_jump h1 h4 hj _
        | ret o => exact hr o
        | unreachable => exact lifted_wrong
  match frames, hs with
  | [x], _ =>
    refine main x { x with dest := d } [] rest rfl rfl rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) fun o => ?_
    unfold Ir.stepTerm
    dsimp only
    refine ⟨fun h => absurd rfl (h _ _), fun v m' h => ?_, (fun _ h => nomatch h), (fun _ _ _ _ _ h => nomatch h)⟩
    cases h
    cases rest <;> rfl
  | x :: y :: l, _ =>
    refine main x x (y :: l) (under d rest (y :: l)) rfl rfl rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) fun o => ?_
    unfold Ir.stepTerm
    dsimp only
    cases l with
    | nil => exact lifted_next (s := ⟨[{ y with env := _ }], _⟩) (by simp)
    | cons z l => exact lifted_next (s := ⟨{ y with env := _ } :: z :: l, _⟩) (by simp)

def Passes (W : World) (M : Module) (s : Ir.State) (tr : List Event) (s' : Ir.State) : Prop :=
  ∃ x t1 t2, Ir.Step W M s t1 x ∧ Ir.Runs W M x t2 s' ∧ tr = t1 ++ t2

theorem Passes.runs {W : World} {M : Module} {s s' : Ir.State} {tr : List Event} (h : Passes W M s tr s') : Ir.Runs W M s tr s' := by
  obtain ⟨x, t1, t2, h1, h2, rfl⟩ := h
  exact .more h1 h2

theorem Passes.pre {W : World} {M : Module} {s t u : Ir.State} {a b : List Event} (h : Ir.Runs W M s a t) (k : Passes W M t b u) :
    Passes W M s (a ++ b) u := by
  induction h with
  | here => exact k
  | more h1 _ ih => exact ⟨_, _, _, h1, (ih k).runs, List.append_assoc _ _ _⟩

theorem Passes.of_runs {W : World} {M : Module} {s t u : Ir.State} {a : List Event} (h : Ir.Runs W M s a t) (k : Ir.Step W M t [] u) :
    Passes W M s a u := by
  have h1 := Passes.pre (b := []) h ⟨u, [], [], k, .here _, rfl⟩
  rwa [List.append_nil] at h1

section Runs

variable {W : World} {M : Module} {d : Dest} {rest : List Frame}

theorem step_live {s s' : Ir.State} {tr : List Event} (h : Ir.Step W M s tr s') : s.frames ≠ [] := by
  intro hs
  obtain ⟨frames, m⟩ := s
  dsimp only at hs
  subst hs
  cases h with
  | silent e => cases e
  | outside e _ => cases e

theorem step_under {s s' : Ir.State} {tr : List Event} (h : Ir.Step W M s tr s') :
    Ir.Step W M (lift d rest s) tr (lift d rest s') ∧ s'.frames ≠ [] := by
  have hs := step_live h
  cases h with
  | @silent c _ _ e =>
    have L := step_lift (F := W.toFixed) (M := M) (c := c) (d := d) (rest := rest) hs
    have h1 := L.same (by rw [e]; exact fun _ _ h => nomatch h)
    rw [e] at h1
    exact ⟨.silent h1, L.next _ e⟩
  | @outside c _ o as k r seen m' e hw =>
    have L := step_lift (F := W.toFixed) (M := M) (c := c) (d := d) (rest := rest) hs
    have h1 := L.same (by rw [e]; exact fun _ _ h => nomatch h)
    rw [e] at h1
    exact ⟨.outside h1 hw, L.ask _ _ _ r m' e⟩

theorem runs_under {s s' : Ir.State} {tr : List Event} (h : Ir.Runs W M s tr s') (hs : s.frames ≠ []) :
    Ir.Runs W M (lift d rest s) tr (lift d rest s') ∧ s'.frames ≠ [] := by
  induction h with
  | here => exact ⟨.here _, hs⟩
  | more h1 _ ih =>
    obtain ⟨h2, h3⟩ := step_under (d := d) (rest := rest) h1
    obtain ⟨h4, h5⟩ := ih h3
    exact ⟨.more h2 h4, h5⟩

theorem trap_under {s : Ir.State} {tr : List Event} {k : Ir.TrapKind} {st : Option Nat} {m : Mem}
    (h : Ir.Ends W M s tr (.trap k st m)) (hs : s.frames ≠ []) : Ir.Ends W M (lift d rest s) tr (.trap k st m) := by
  obtain ⟨t, c, hr, e⟩ := h
  obtain ⟨h1, h2⟩ := runs_under (d := d) (rest := rest) hr hs
  have h3 := (step_lift (F := W.toFixed) (M := M) (c := c) (d := d) (rest := rest) h2).same
    (by rw [e]; exact fun _ _ h => nomatch h)
  rw [e] at h3
  exact ⟨_, c, h1, h3⟩

theorem wrong_under {s : Ir.State} {tr : List Event} {w : Ir.Wrong}
    (h : Ir.Ends W M s tr (.wrong w)) (hs : s.frames ≠ []) : Ir.Ends W M (lift d rest s) tr (.wrong w) := by
  obtain ⟨t, c, hr, e⟩ := h
  obtain ⟨h1, h2⟩ := runs_under (d := d) (rest := rest) hr hs
  have h3 := (step_lift (F := W.toFixed) (M := M) (c := c) (d := d) (rest := rest) h2).same
    (by rw [e]; exact fun _ _ h => nomatch h)
  rw [e] at h3
  exact ⟨_, c, h1, h3⟩

theorem asks_under {s : Ir.State} {tr : List Event} {o : Ir.Ask} {as : List Val} {m : Mem}
    (h : Ir.Asks W M s tr o as m) (hs : s.frames ≠ []) : Ir.Asks W M (lift d rest s) tr o as m := by
  obtain ⟨t, c, k, hr, e, rfl⟩ := h
  obtain ⟨h1, h2⟩ := runs_under (d := d) (rest := rest) hr hs
  have h3 := (step_lift (F := W.toFixed) (M := M) (c := c) (d := d) (rest := rest) h2).same
    (by rw [e]; exact fun _ _ h => nomatch h)
  rw [e] at h3
  exact ⟨_, c, _, h1, h3, rfl⟩

theorem ret_under {s : Ir.State} {tr : List Event} {v : Option Val} {m : Mem} {g : Frame} {tl : List Frame}
    (h : Ir.Ends W M s tr (.ret v m)) (hs : s.frames ≠ []) :
    Passes W M (lift d (g :: tl) s) tr ⟨{ g with env := Ir.give g.env d v } :: tl, m⟩ := by
  obtain ⟨t, c, hr, e⟩ := h
  obtain ⟨h1, h2⟩ := runs_under (d := d) (rest := g :: tl) hr hs
  have h3 := (step_lift (F := W.toFixed) (M := M) (c := c) (d := d) (rest := g :: tl) h2).ret v m e
  exact .of_runs h1 (.silent h3)

theorem passes_under {s s' : Ir.State} {tr : List Event} (h : Passes W M s tr s') :
    Passes W M (lift d rest s) tr (lift d rest s') := by
  obtain ⟨x, t1, t2, h1, h2, rfl⟩ := h
  obtain ⟨h3, h4⟩ := step_under (d := d) (rest := rest) h1
  exact ⟨_, t1, t2, h3, (runs_under h2 h4).1, rfl⟩

end Runs

structure AtCall (F : Fixed) (M : Module) (s : Ir.State) (g : FnId) (as : List Val) (d : Dest)
    (below : List Frame) : Prop where
  live : s.frames ≠ []
  held : below ≠ []
  fns : below.map (·.fn) = s.frames.map (·.fn)
  over : ∀ c, c.overflow = true → Ir.step F M c s = .fin (.trap .stackOverflow none s.mem)
  go : ∀ c s0, c.overflow = false → Ir.start M c g as s.mem = some s0 → Ir.step F M c s = .next (lift d below s0)

theorem start_flag {M : Module} {c : Choice} {g : FnId} {as : List Val} {m : Mem} (b : Bool) :
    Ir.start M { c with overflow := b } g as m = Ir.start M c g as m := rfl

theorem start_frames {M : Module} {c : Choice} {g : FnId} {as : List Val} {m : Mem} {s0 : Ir.State}
    (h : Ir.start M c g as m = some s0) : ∃ fr, s0.frames = [fr] ∧ Ir.enter M c g as .none m = .go fr s0.mem := by
  unfold Ir.start at h
  split at h
  · rename_i fr m' he
    cases h
    exact ⟨fr, rfl, he⟩
  · cases h

theorem atCall_of {F : Fixed} {M : Module} {fr : Frame} {rest : List Frame} {m : Mem} {b : Ir.Block} {i : Ir.Inst}
    {g : FnId} {as : List Val} {st : Bool} {G : Ir.Fn} (hb : M.block? fr.fn fr.blk = some b)
    (hi : b.insts[fr.pos]? = some i) (hs : i.op ≠ .slot)
    (ha : ∀ fill, Ir.act F M.tab m fill i.op i.ty i.tys (i.args.map (Ir.opnd F M.tab fr.env)) = .call g as st)
    (hg : M.fn? g = some G) (hbody : G.body.isSome = true) (hfit : G.head.fits M.tab.types as (Ir.wants i st) = true) :
    AtCall F M ⟨fr :: rest, m⟩ g as (Ir.dest i.res st) (fr.after none none :: rest) where
  live := by simp
  held := by simp
  fns := rfl
  over c hc := by
    unfold Ir.step
    dsimp only
    rw [hb]
    dsimp only
    rw [hi]
    dsimp only
    unfold Ir.stepInst
    rw [ite_eq_right hs, ha]
    unfold Ir.stepAct
    dsimp only
    rw [hc]
    rfl
  go c s0 hc h := by
    obtain ⟨fr0, hf, he⟩ := start_frames h
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp hbody
    unfold Ir.step
    dsimp only
    rw [hb]
    dsimp only
    rw [hi]
    dsimp only
    unfold Ir.stepInst
    rw [ite_eq_right hs, ha]
    unfold Ir.stepAct
    dsimp only
    rw [hc, hg]
    dsimp only
    rw [hbs, hfit]
    dsimp only
    rw [enter_dest .none, he]
    unfold lift
    rw [hf]
    rfl

theorem AtCall.lift {F : Fixed} {M : Module} {s : Ir.State} {g : FnId} {as : List Val} {d : Dest} {below : List Frame}
    (h : AtCall F M s g as d below) (e : Dest) (rest : List Frame) :
    AtCall F M (Leaf.lift e rest s) g as d (under e rest below) where
  live := under_ne _ _ h.live
  held := under_ne _ _ h.held
  fns := by
    show _ = (under e rest s.frames).map (·.fn)
    rw [under_fns, under_fns, h.fns]
  over c hc := by
    have h1 := h.over c hc
    have h2 := (step_lift (F := F) (M := M) (c := c) (d := e) (rest := rest) h.live).same
      (by rw [h1]; exact fun _ _ h => nomatch h)
    rw [h1] at h2
    exact h2
  go c s0 hc hs := by
    have h1 := h.go c s0 hc hs
    obtain ⟨fr, hf, _⟩ := start_frames hs
    have h2 := (step_lift (F := F) (M := M) (c := c) (d := e) (rest := rest) h.live).same
      (by rw [h1]; exact fun _ _ h => nomatch h)
    rw [h1] at h2
    rw [h2]
    unfold liftOut Leaf.lift
    dsimp only
    rw [under_under _ _ _ _ h.held _ (by rw [hf]; simp)]

theorem AtCall.enter {W : World} {M : Module} {s s0 : Ir.State} {g : FnId} {as : List Val} {d : Dest}
    {below : List Frame} (h : AtCall W.toFixed M s g as d below) {c : Choice}
    (hs : Ir.start M c g as s.mem = some s0) : Ir.Step W M s [] (Leaf.lift d below s0) :=
  .silent (h.go { c with overflow := false } s0 rfl hs)

theorem AtCall.ends {W : World} {M : Module} {s : Ir.State} {g : FnId} {as : List Val} {d : Dest}
    {below : List Frame} (h : AtCall W.toFixed M s g as d below) :
    Ir.Ends W M s [] (.trap .stackOverflow none s.mem) :=
  ⟨s, ⟨true, [], fun _ => 0⟩, .here _, h.over _ rfl⟩

end Leaf
