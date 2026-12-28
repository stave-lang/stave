import Leaf.CloseOutside
import Leaf.CallSetA

set_option autoImplicit false

namespace Leaf

open Ir (World Module Mem Val FnId Event)

structure Carry (C D : Contract) (φ : C.State → D.State) : Prop where
  next : ∀ {a b}, C.next a b → D.next (φ a) (φ b)
  talk : ∀ {a e b}, C.talk a e b → D.talk (φ a) e (φ b)
  room : ∀ a, D.room (φ a) = C.room a
  size : D.size = C.size
  own : D.own = C.own
  trap : ∀ {k st m a}, C.trap k st m a → D.trap k st m (φ a)
  fault : ∀ {a}, C.fault a → D.fault (φ a)
  halt : ∀ {o as m a}, C.halt o as m a → D.halt o as m (φ a)

section Carry

variable {C D : Contract} {φ : C.State → D.State} {W : World} {M : Module}

theorem Carry.goes (c : Carry C D φ) {a b : C.State} {tr : List Event} (h : Goes C a tr b) : Goes D (φ a) tr (φ b) := by
  induction h with
  | here => exact .here _
  | more h1 _ ih => exact .more (c.next h1) ih
  | talk h1 _ ih => exact .talk (c.talk h1) ih

theorem Carry.moves (c : Carry C D φ) {a b : C.State} {tr : List Event} (h : Moves C a tr b) : Moves D (φ a) tr (φ b) := by
  rcases h with ⟨x, h1, h2⟩ | ⟨x, e, t, h1, h2, rfl⟩
  · exact .inl ⟨φ x, c.next h1, c.goes h2⟩
  · exact .inr ⟨φ x, e, t, c.talk h1, c.goes h2, rfl⟩

theorem Carry.deep (c : Carry C D φ) {s : Ir.State} {tr : List Event} {n : Nat} (h : Deep C W M s tr n) : Deep D W M s tr n := by
  unfold Deep Contract.load at h ⊢
  rw [c.size, c.own]
  exact h

theorem Carry.done (c : Carry C D φ) {f : FnId} {args : List Val} {m0 : Mem} {a0 : C.State} {s : Ir.State}
    (hl : ∀ {tr v m b}, Ir.Ends W M s tr (.ret v m) → Goes C a0 tr b → C.leave f args m0 a0 v m b → D.leave f args m0 (φ a0) v m (φ b))
    (h : Done C W M f args m0 a0 s a0) : Done D W M f args m0 (φ a0) s (φ a0) := by
  cases h with
  | wrong w b h1 h2 => exact .wrong w (φ b) h1 (c.goes h2)
  | ret v m b h1 h2 h3 => exact .ret v m (φ b) h1 (c.goes h2) (hl h1 h2 h3)
  | trap k st m b h1 h2 h3 h4 => exact .trap k st m (φ b) h1 (c.goes h2) (c.trap h3) h4
  | deep b h1 h2 h3 => exact .deep (φ b) (by rw [c.room]; exact c.deep h1) (c.goes h2) (c.fault h3)
  | tight b h1 h2 h3 => exact .tight (φ b) (by rw [c.room, c.own]; exact h1) (c.goes h2) (c.fault h3)
  | halt o as m b h1 h2 h3 => exact .halt o as m (φ b) h1 (c.goes h2) (c.halt h3)
  | forever h1 =>
    obtain ⟨f, g, t, h2, h3, h4⟩ := h1
    exact .forever ⟨f, fun i => φ (g i), t, h2, congrArg φ h3, fun i => ⟨(h4 i).1, c.moves (h4 i).2⟩⟩

end Carry

def bottom : List Ir.Frame → Option FnId
  | [] => none
  | [b] => some b.fn
  | _ :: y :: l => bottom (y :: l)

theorem bottom_top {x y : Ir.Frame} (h : x.fn = y.fn) : ∀ rest : List Ir.Frame, bottom (x :: rest) = bottom (y :: rest)
  | [] => congrArg some h
  | _ :: _ => rfl

def mute (M : Module) (f : FnId) : Bool :=
  match M.body? f with
  | some bs => bs.all fun b => match b.term with | .ret _ => false | _ => true
  | none => false

theorem mute_term {M : Module} {f : FnId} (h : mute M f = true) {b : Ir.Bid} {B : Ir.Block} (hb : M.block? f b = some B)
    (o : Option Ir.Opnd) : B.term ≠ .ret o := by
  unfold mute at h
  obtain ⟨bs, h1, h2⟩ := Option.bind_eq_some_iff.mp hb
  rw [h1] at h
  obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp h2
  intro e
  have h3 := Array.all_eq_true.mp h b hi
  rw [e] at h3
  cases h3

theorem bottom_act {M : Module} {c : Ir.Choice} {fr : Ir.Frame} {rest : List Ir.Frame} {m : Mem} {i : Ir.Inst} (a : Ir.Act) :
    (∀ s, Ir.stepAct M c fr rest m i a = .next s → bottom s.frames = bottom (fr :: rest)) ∧
      (∀ o as k r m', Ir.stepAct M c fr rest m i a = .ask o as k → bottom (k r m').frames = bottom (fr :: rest)) ∧
      ∀ v m', Ir.stepAct M c fr rest m i a ≠ .fin (.ret v m') := by
  cases a with
  | val v m' => exact ⟨fun _ h => by cases h; exact bottom_top (x := fr.after i.res v) (y := fr) rfl rest, (fun _ _ _ _ _ h => nomatch h), fun _ _ h => nomatch h⟩
  | trap k => exact ⟨(fun _ h => nomatch h), (fun _ _ _ _ _ h => nomatch h), fun _ _ h => nomatch h⟩
  | wrong w => exact ⟨(fun _ h => nomatch h), (fun _ _ _ _ _ h => nomatch h), fun _ _ h => nomatch h⟩
  | ask o as => exact ⟨(fun _ h => nomatch h), (fun _ _ _ _ _ h => by cases h; exact bottom_top (x := fr.after i.res _) (y := fr) rfl rest), fun _ _ h => nomatch h⟩
  | call f as st =>
    unfold Ir.stepAct
    dsimp only
    split
    · exact ⟨(fun _ h => nomatch h), (fun _ _ _ _ _ h => nomatch h), fun _ _ h => nomatch h⟩
    · split
      · exact ⟨(fun _ h => nomatch h), (fun _ _ _ _ _ h => nomatch h), fun _ _ h => nomatch h⟩
      · split
        · exact ⟨(fun _ h => nomatch h), (fun _ _ _ _ _ h => by cases h; exact bottom_top (x := fr.after i.res _) (y := fr) rfl rest), fun _ _ h => nomatch h⟩
        · split
          · split
            · exact ⟨fun _ h => by cases h; exact bottom_top (x := fr.after none none) (y := fr) rfl rest, (fun _ _ _ _ _ h => nomatch h),
                fun _ _ h => nomatch h⟩
            · exact ⟨(fun _ h => nomatch h), (fun _ _ _ _ _ h => nomatch h), fun _ _ h => nomatch h⟩
            · exact ⟨(fun _ h => nomatch h), (fun _ _ _ _ _ h => nomatch h), fun _ _ h => nomatch h⟩
          · exact ⟨(fun _ h => nomatch h), (fun _ _ _ _ _ h => nomatch h), fun _ _ h => nomatch h⟩

theorem bottom_jump {F : Ir.Fixed} {M : Module} {fr : Ir.Frame} {rest : List Ir.Frame} {m : Mem} {t : Ir.Target} :
    (∀ s, Ir.jump F M fr rest m t = .next s → bottom s.frames = bottom (fr :: rest)) ∧
      (∀ o as k, Ir.jump F M fr rest m t ≠ .ask o as k) ∧ ∀ v m', Ir.jump F M fr rest m t ≠ .fin (.ret v m') := by
  unfold Ir.jump
  split
  · exact ⟨(fun _ h => nomatch h), (fun _ _ _ h => nomatch h), fun _ _ h => nomatch h⟩
  · rename_i b _
    exact ⟨fun _ h => by
      cases h
      exact bottom_top (x := { fr with blk := t.blk, pos := 0, env := Ir.bind b.params (t.args.map (Ir.opnd F M.tab fr.env)) fr.env })
        (y := fr) rfl rest, (fun _ _ _ h => nomatch h), fun _ _ h => nomatch h⟩

theorem bottom_step {F : Ir.Fixed} {M : Module} {f : FnId} (hm : mute M f = true) {c : Ir.Choice} {s : Ir.State}
    (h : bottom s.frames = some f) :
    (∀ s', Ir.step F M c s = .next s' → bottom s'.frames = some f) ∧
      (∀ o as k r m', Ir.step F M c s = .ask o as k → bottom (k r m').frames = some f) ∧
      ∀ v m', Ir.step F M c s ≠ .fin (.ret v m') := by
  obtain ⟨frames, m⟩ := s
  have h : bottom frames = some f := h
  unfold Ir.step
  dsimp only
  split
  · exact ⟨(fun _ h => nomatch h), (fun _ _ _ _ _ h => nomatch h), fun _ _ h => nomatch h⟩
  · rename_i fr rest _
    split
    · exact ⟨(fun _ h => nomatch h), (fun _ _ _ _ _ h => nomatch h), fun _ _ h => nomatch h⟩
    · rename_i B hB
      split
      · rename_i i _
        unfold Ir.stepInst
        split
        · split
          · rename_i r _
            exact ⟨fun _ h1 => by cases h1; exact (bottom_top (x := fr.after i.res (some (.addr r.base))) (y := fr) rfl rest).trans h, (fun _ _ _ _ _ h => nomatch h), fun _ _ h => nomatch h⟩
          · exact ⟨(fun _ h => nomatch h), (fun _ _ _ _ _ h => nomatch h), fun _ _ h => nomatch h⟩
        · obtain ⟨h1, h2, h3⟩ := bottom_act (M := M) (c := c) (fr := fr) (rest := rest) (m := m) (i := i)
            (Ir.act F M.tab m c.fill i.op i.ty i.tys (i.args.map (Ir.opnd F M.tab fr.env)))
          exact ⟨fun s e => (h1 s e).trans h, fun o as k r m' e => (h2 o as k r m' e).trans h, h3⟩
      · have hj : ∀ t, (∀ s', Ir.jump F M fr rest m t = .next s' → bottom s'.frames = some f) ∧
            (∀ o as k r m', Ir.jump F M fr rest m t = .ask o as k → bottom (k r m').frames = some f) ∧
            ∀ v m', Ir.jump F M fr rest m t ≠ .fin (.ret v m') := fun t =>
          ⟨fun s e => (bottom_jump.1 s e).trans h, fun o as k _ _ e => absurd e (bottom_jump.2.1 o as k), bottom_jump.2.2⟩
        unfold Ir.stepTerm
        split
        · exact hj _
        · exact hj _
        · exact hj _
        · rename_i o ho
          dsimp only
          split
          · have h4 : fr.fn = f := Option.some.inj h
            rw [h4] at hB
            exact absurd ho (mute_term hm hB o)
          · rename_i g tl _
            exact ⟨fun _ h1 => by
              cases h1
              exact (bottom_top (x := { g with env := Ir.give g.env fr.dest (o.map (Ir.opnd F M.tab fr.env)) }) (y := g) rfl tl).trans h, (fun _ _ _ _ _ h => nomatch h), fun _ _ h => nomatch h⟩
        · exact ⟨(fun _ h => nomatch h), (fun _ _ _ _ _ h => nomatch h), fun _ _ h => nomatch h⟩

theorem mute_ends {W : World} {M : Module} {f : FnId} (hm : mute M f = true) {s : Ir.State} (h : bottom s.frames = some f)
    {tr : List Event} {v : Option Val} {m : Mem} : ¬ Ir.Ends W M s tr (.ret v m) := by
  rintro ⟨s', c, h1, h2⟩
  have h3 : bottom s'.frames = some f := by
    induction h1 with
    | here => exact h
    | more h4 _ ih =>
      refine ih ?_ h2
      cases h4 with
      | silent h5 => exact (bottom_step hm h).1 _ h5
      | outside h5 _ => exact (bottom_step hm h).2.1 _ _ _ _ _ h5
  exact (bottom_step hm h3).2.2 _ _ h2

theorem mute_start {W : World} {M : Module} {f : FnId} (hm : mute M f = true) {c : Ir.Choice} {as : List Val} {m0 : Mem} {s0 : Ir.State}
    (h : Ir.start M c f as m0 = some s0) {tr : List Event} {v : Option Val} {m : Mem} : ¬ Ir.Ends W M s0 tr (.ret v m) := by
  obtain ⟨fr, h1, h2⟩ := start_frames h
  refine mute_ends hm ?_
  rw [h1]
  generalize s0.mem = m1 at h2
  unfold Ir.enter at h2
  split at h2
  · cases h2
  · split at h2
    · cases h2
    · split at h2
      · cases h2
      · cases h2; rfl

def Contract.strict (C : Contract) (L : C.State → C.State → Prop) : Contract :=
  { C with leave := fun f as m a v m' b => C.leave f as m a v m' b ∧ L a b }

def Contract.loud (C : Contract) (H : Type) (Q : Ir.Ask → List Val → C.State → Prop)
    (K : H → C.State → Option (Event × C.State × H)) : Contract :=
  (C.heard H Q K).strict fun a b => Reach C a.1 b.1 ∨ 0 < C.room a.1

section Loud

variable {C : Contract} {W : World} {M : Module} {H : Type}
  {Q : Ir.Ask → List Val → C.State → Prop} {K : H → C.State → Option (Event × C.State × H)}

theorem carry_strict {L : C.State → C.State → Prop} : Carry C (C.strict L) id :=
  ⟨fun h => h, fun h => h, fun _ => rfl, rfl, rfl, fun h => h, fun h => h, fun h => h⟩

theorem carry_relax {L : C.State → C.State → Prop} : Carry (C.strict L) C id :=
  ⟨fun h => h, fun h => h, fun _ => rfl, rfl, rfl, fun h => h, fun h => h, fun h => h⟩

theorem carry_loud (hq : ∀ a e b, ¬ C.talk a e b) (h : H) : Carry C (C.loud H Q K) fun a => (a, h) :=
  ⟨fun h => ⟨h, rfl⟩, fun h => absurd h (hq _ _ _), fun _ => rfl, rfl, rfl, fun h => h, fun h => h, fun h => .inl h⟩

theorem Meets.relax {L : C.State → C.State → Prop} {f : FnId} (h : Meets (C.strict L) W M f) : Meets C W M f := by
  intro n args m0 a0 hE hn
  obtain ⟨c, s0, h1, D⟩ := h n args m0 a0 hE hn
  exact ⟨c, s0, h1, carry_relax.done (fun _ _ h2 => h2.1) D⟩

theorem Meets.strict {L : C.State → C.State → Prop} {f : FnId} (h : Meets C W M f)
    (hl : ∀ args m0 a0 tr b, C.enter f args m0 a0 → Goes C a0 tr b → L a0 b) : Meets (C.strict L) W M f := by
  intro n args m0 a0 hE hn
  obtain ⟨c, s0, h1, D⟩ := h n args m0 a0 hE hn
  exact ⟨c, s0, h1, carry_strict.done (fun _ h2 h3 => ⟨h3, hl _ _ _ _ _ hE h2⟩) D⟩

theorem Meets.strict_mute {L : C.State → C.State → Prop} {f : FnId} (h : Meets C W M f) (hm : mute M f = true) : Meets (C.strict L) W M f := by
  intro n args m0 a0 hE hn
  obtain ⟨c, s0, h1, D⟩ := h n args m0 a0 hE hn
  exact ⟨c, s0, h1, carry_strict.done (fun h2 _ _ => absurd h2 (mute_start hm h1)) D⟩

theorem loud_meets (hq : ∀ a e b, ¬ C.talk a e b) {f : FnId} (h : Meets C W M f) : Meets (C.loud H Q K) W M f := by
  intro n args m0 a0 hE hn
  obtain ⟨c, s0, h1, D⟩ := h n args m0 a0.1 hE hn
  exact ⟨c, s0, h1, (carry_loud hq a0.2).done (fun _ h2 h3 => ⟨h3, .inl (h2.reach hq)⟩) D⟩

theorem loud_sim (hq : ∀ a e b, ¬ C.talk a e b) {calls : FnId → List FnId} {f : FnId} {args : List Val} {m0 : Mem}
    {a0 : C.State × H} {R : Ir.State → C.State → Prop} (S : FnWay C W M calls f args m0 a0.1 R) :
    ∃ R, FnSim (C.loud H Q K) W M calls f args m0 a0 R := by
  obtain ⟨c, s0, h1, h2⟩ := S.start
  refine ⟨fun s p => R s p.1 ∧ (Reach C a0.1 p.1 ∨ 0 < C.room a0.1), ⟨c, s0, h1, h2, .inl (.here _)⟩, ?_⟩
  rintro s a ⟨hR, hS⟩
  have T := S.turn s a.1 hR
  have k : ∀ h : H, Carry C (C.loud H Q K) fun a => (a, h) := carry_loud hq
  have G : ∀ {b tr}, Goes C a.1 tr b → Goes (C.loud H Q K) a tr (b, a.2) := fun h => (k a.2).goes h
  have hM : ∀ {b tr}, Moves C a.1 tr b → Moves (C.loud H Q K) a tr (b, a.2) := fun h => (k a.2).moves h
  have back : ∀ {tr : List Event} {fr : Ir.Frame} {m : Mem} {g : FnId} {as : List Val} {d : Ir.Dest} {b : C.State}, Moves C a.1 tr b →
      Sent C W M f a0.1 R fr m g as d b →
      Called (C.loud H Q K) W M f a0 (fun s p => R s p.1 ∧ (Reach C a0.1 p.1 ∨ 0 < C.room a0.1)) fr m g as d (b, a.2) := by
    intro tr fr m g as d b h5 S
    refine ⟨S.enter, S.less, S.size, fun c s0 tr v m' b' e1 e2 e3 => ⟨S.back c s0 tr v m' b'.1 e1 e2 e3.2 e3.1, ?_⟩⟩
    rcases hS with h6 | h6
    · rcases e3.2 with h7 | h7
      · exact .inl ((h6.trans (h5.goes.reach hq)).trans h7)
      · exact .inr (Nat.lt_trans h7 S.less)
    · exact .inr h6
  cases T with
  | call t g as d fr b h1 h2 hf hg h3 S => exact .call t g as d fr (b, a.2) h1 h2 hf hg (hM h3) (back h3 S)
  | turn T =>
    cases T with
    | wrong w b h1 h2 => exact .wrong w (b, a.2) h1 (G h2)
    | go s' b h1 h2 h3 => exact .go s' (b, a.2) h1 (hM h2) ⟨h3, hS.imp_left fun h => h.trans (h2.goes.reach hq)⟩
    | ret v m b h1 h2 h3 => exact .ret v m (b, a.2) h1 (G h2) ⟨h3, hS.imp_left fun h => h.trans (h2.reach hq)⟩
    | trap q st m b h1 h2 h3 h4 => exact .trap q st m (b, a.2) h1 (G h2) h3 h4
    | tight b h1 h2 h3 => exact .tight (b, a0.2) h1 ((k a0.2).goes h2) h3
    | halt o as m b h1 h2 h3 => exact .halt o as m (b, a.2) h1 (G h2) (.inl h3)
    | full t g as d fr b h1 h2 hf h3 h4 h5 => exact .full t g as d fr (b, a.2) h1 h2 hf h3 (G h4) h5
    | call t g as d fr b h1 h2 hf hg h3 S =>
      exact .call t g as d fr (b, a.2) h1 h2 hf hg (hM h3)
        (back h3 ⟨S.enter, S.less, S.size, fun c s0 tr v m' b' e1 e2 _ e3 => S.back c s0 tr v m' b' e1 e2 e3⟩)

end Loud

end Leaf
