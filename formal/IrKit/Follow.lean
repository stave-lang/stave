import IrKit.Local
set_option autoImplicit false

namespace Ir.Pass

open Duo (inputs enter_owns)

section Keep
variable {W : World} {I O : Module} {P : State → State → Prop} {N : Nat} {R Q : State → Prop}

theorem runs_keep {M : Module} (hR : ∀ {s s' tr}, R s → Step W M s tr s' → R s') {s s' : State} {tr : List Event} (h : Runs W M s tr s') (r : R s) : R s' := by
  induction h with
  | here => exact r
  | more st _ ih => exact ih (hR r st)

theorem walk_keep (hR : ∀ {s s' tr}, R s → Step W I s tr s' → R s') (hQ : ∀ {t t' tr}, Q t → Step W O t tr t' → Q t') {n : Nat} :
    ∀ {i o : Bool} {s t : State}, Walk W I O P n i o s t → R s → Q t → Walk W I O (fun s t => P s t ∧ R s ∧ Q t) n i o s t := by
  induction n with
  | zero => exact fun h hs ht => ⟨h.1, h.2.1, h.2.2, hs, ht⟩
  | succ n ih =>
    intro i o s t h hs ht
    rcases h with h | h | ⟨x, hp, h⟩ | h
    · exact .inl ⟨h.1, h.2.1, h.2.2, hs, ht⟩
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl ⟨x, hp, ih h (runs_keep hR hp.runs hs) ht⟩))
    · refine .inr (.inr (.inr ⟨fun e => ih (h.next e) hs (hQ ht (.silent e)), h.fin, fun e => ?_⟩))
      refine (h.ask e).imp_left fun ⟨s1, c', k', a, b, d, g⟩ => ⟨s1, c', k', a, b, d, fun r seen m' w => ?_⟩
      obtain ⟨n', x, y⟩ := g r seen m' w
      exact ⟨n', x, ih y (hR (runs_keep hR a hs) (.outside b x)) (hQ ht (.outside e w))⟩

end Keep

structure Copied (K : Duo) (C : List Val → Prop) (a b : FnId) : Prop where
  left : ∃ x, K.A.fn? a = some x ∧ x.body.isSome = true
  right : ∃ y, K.B.fn? b = some y ∧ y.body.isSome = true
  sig : K.A.sig a = K.B.sig b
  enters : K.EntersIf C a b

inductive Hop (K : Duo) (q : FnId) (as : List Val) : Prop
  | link : K.Link q q → Hop K q as
  | given {C : List Val → Prop} : Copied K C q q → C as → Hop K q as

theorem hop_goal {K : Duo} (H : K.Sane) {f g : Frame} {fs : List Frame} {n m : Mem} {k : Nat} {i o : Bool} {a : Inst} {q : FnId} {as : List Val} {st : Bool}
    (ha : K.A.code f = some (.inl a)) (hb : K.B.code g = some (.inl a)) (sa : a.op ≠ .slot)
    (ca : ∀ fill, act K.W.toFixed K.A.tab n fill a.op a.ty a.tys (inputs K.W.toFixed K.A f a) = .call q as st)
    (cb : ∀ fill, act K.W.toFixed K.B.tab m fill a.op a.ty a.tys (inputs K.W.toFixed K.B g a) = .call q as st) (hop : Hop K q as)
    (ext : ∀ r n' m', K.Goal k true true (f.after a.res (answer K.A.tab.types a.ty r) :: fs) (g.after a.res (answer K.B.tab.types a.ty r)) n' m')
    (wait : K.Waits (dest a.res st) (dest a.res st) (f.after none none) fs (g.after none none) n m) : K.Goal (k + 1 + 1) i o (f :: fs) g n m := by
  cases hop with
  | link l => exact Duo.Goal.call H ha hb sa sa ca cb rfl l (fun _ _ _ r n' m' _ _ _ => ext r n' m') fun _ _ _ => wait
  | given c h =>
    obtain ⟨⟨x, x1, x2⟩, ⟨y, y1, y2⟩, sig, he⟩ := c
    exact Duo.Goal.callIf H ha hb sa sa ca cb rfl x1 x2 y1 y2 sig he h wait

structure Base (P : Pass) (R Q : State → Prop) : Prop where
  sane : P.duo.Sane
  hop : ∀ {f g : Frame} {a : Inst} {q : FnId} {as : List Val} {st : Bool} {fs : List Frame} {n m : Mem} {s t : State}, P.duo.On (f :: fs) g n m s t →
    R s → Q t → P.A.code f = some (.inl a) → P.B.code g = some (.inl a) → inputs P.W.toFixed P.A f a = inputs P.W.toFixed P.B g a →
    act P.W.toFixed P.A.tab n (fun _ => 0) a.op a.ty a.tys (inputs P.W.toFixed P.A f a) = .call q as st →
    (a.op = .call q → P.pairs q q) → Hop P.duo q as

section
variable {P : Pass} {R Q : State → Prop}

theorem Base.twin (H : Base P R Q) {fs : List Frame} {g : Frame} (h : P.Twin fs g) (n m : Mem) (i o : Bool) (s t : State)
    (hon : P.duo.On fs g n m s t) (r : R s) (qt : Q t) : Walk P.W P.A P.B P.duo.Cut 2 i o s t := by
  have tab : P.A.tab = P.B.tab := H.sane.tab
  obtain ⟨d, h1, h2, h3⟩ := h
  rename_i bs
  have hc : P.duo.A.code { g with dest := d } = P.duo.B.code g := by
    show P.A.code _ = P.B.code g
    simp only [Module.code, body_block h1 h2]
  have cut : ∀ (e : Env) (b : Bid) (p : Nat) n m, P.duo.Goal 0 true true
      [{ g with dest := d, env := e, blk := b, pos := p }] { g with env := e, blk := b, pos := p } n m := fun e b p n m =>
    Duo.Goal.cut (.inl (.mk (g := { g with env := e, blk := b, pos := p }) d h1 h2 h3))
  refine (?_ : P.duo.Goal 2 i o _ g n m) s t hon
  cases code : P.duo.A.code { g with dest := d } with
  | none => exact Duo.Goal.stuckIn code
  | some x =>
    have code' := hc ▸ code
    cases x with
    | inl a =>
      by_cases sa : a.op = .slot
      · exact .slotIn code sa fun r hr => .slotOut code' sa hr (cut _ _ _ n m)
      · have eq : inputs P.W.toFixed P.A { g with dest := d } a = inputs P.W.toFixed P.B g a := by
          simp only [inputs, tab]
        have same : ∀ m fill, act P.W.toFixed P.A.tab m fill a.op a.ty a.tys (inputs P.W.toFixed P.A { g with dest := d } a) =
            act P.W.toFixed P.B.tab m fill a.op a.ty a.tys (inputs P.W.toFixed P.B g a) := by
          intro m fill; rw [eq, tab]
        by_cases call : ∃ q as st, act P.W.toFixed P.A.tab n (fun _ => 0) a.op a.ty a.tys
            (inputs P.W.toFixed P.A { g with dest := d } a) = .call q as st
        · obtain ⟨q, as, st, call⟩ := call
          obtain ⟨c1, _⟩ := act_call call
          refine hop_goal H.sane code code' sa (fun fill => c1 n fill) (fun fill => (same m fill).symm.trans (c1 m fill)) (H.hop hon r qt code code' eq call fun ho => ?_)
            (fun r n' m' => ?_) (fun v n' m' _ _ _ _ _ _ _ => ?_)
          · have : P.A.code { g with dest := d } = some (.inl a) := code
            simp only [Module.code, Module.block?, h1, Option.bind_some, Option.map_eq_some_iff] at this
            obtain ⟨k, hk, e⟩ := this
            split at e
            · rename_i e'; cases e; exact h3 _ k _ a q hk e' ho
            · cases e
          · show P.duo.Goal 0 true true [_] (g.after a.res (answer P.B.tab.types a.ty r)) n' m'
            rw [← tab]
            exact cut _ _ _ n' m'
          · exact .inl (.mk (g := (g.after none none).gave (dest a.res st) v) d h1 h2 h3)
        · refine Duo.Goal.both H.sane code code' sa sa same rfl (.inl rfl) ?_ fun v n' m' _ _ _ _ _ => cut _ _ _ n' m'
          intro m fill q as st h
          exact call ⟨q, as, st, (act_call h).1 _ _⟩
    | inr e =>
      cases hp : e.pick P.W.toFixed P.A.tab g.env with
      | some t =>
        refine .jumpIn code hp fun b hb => ?_
        have hb' : P.B.block? g.fn t.blk = some b := (body_block h1 h2 _).symm.trans hb
        refine .jumpOut code' (by rw [← hp]; show _ = e.pick P.W.toFixed P.A.tab g.env; rw [tab]; rfl) hb' ?_
        have := cut (bind b.params (t.args.map (opnd P.W.toFixed P.A.tab g.env)) g.env) t.blk 0 n m
        show P.duo.Goal 0 true true [_] (g.goto P.W.toFixed P.B.tab t b) n m
        rw [← tab]
        exact this
      | none =>
        cases e with
        | br => cases hp
        | cbr => cases hp
        | switch => cases hp
        | unreachable => exact .dead code
        | ret a => exact .ret H.sane code code' (by show a.map (opnd P.W.toFixed P.A.tab g.env) = a.map (opnd P.W.toFixed P.B.tab g.env); rw [tab])

theorem link_enters {f : FnId} {as : List Val} {m m' : Mem} {c : Choice} {d : Dest} {g : Frame} (l : P.duo.Link f f) (ha : ArgsOk P.A f as)
    (hg : enter P.B c f as d m = .go g m') : P.duo.Enters f f := by
  cases l with
  | gone h =>
    obtain ⟨_, h1, _⟩ := ha
    simp only [Module.head?, show P.A.fn? f = none from h] at h1; cases h1
  | outside _ _ _ h1 h2 =>
    obtain ⟨b, h3, _⟩ := enter_go hg
    simp only [Module.block?, Module.body?, show P.B.fn? f = some _ from h1, Option.bind_some, h2] at h3
    cases h3
  | inside _ _ _ _ _ h => exact h

theorem Base.follows (H : Base P R Q) (hR : ∀ {s s' tr}, R s → Step P.W P.A s tr s' → R s')
    (hQ : ∀ {t t' tr}, Q t → Step P.W P.B t tr t' → Q t') (rR : ∀ {s}, R s → Reached P.W P.A s) (rQ : ∀ {t}, Q t → Reached P.W P.B t)
    (walk : ∃ N, ∀ fs g n m, P.rel fs g n m → ∀ s t, P.duo.On fs g n m s t → R s → Q t → Walk P.W P.A P.B P.duo.Cut N false false s t)
    {f : FnId} {as : List Val} {n m : Mem} {c : Choice} {t : State} (l : P.duo.Link f f) (ha : ArgsOk P.A f as) (less : n.Less m)
    (hn : n.Ok) (hm : m.Ok) (ht : start P.B c f as m = some t) (r0 : ∀ c s, start P.A c f as n = some s → R s) (q0 : Q t) :
    ∃ c' s, start P.A c' f as n = some s ∧ Follows P.W P.A s P.B t := by
  obtain ⟨N, hN⟩ := walk
  have first : ∃ c' s, start P.A c' f as n = some s ∧ P.duo.Cut s t := by
    unfold start at ht
    split at ht
    · rename_i g m' hg
      cases ht
      obtain ⟨ws, fr, h1, h2, h3⟩ := (link_enters l ha hg).go (d := .none) less hn hm hg
      refine ⟨⟨false, ws, c.fill⟩, ⟨[fr], n.open fr.slots⟩, by unfold start; rw [show enter P.A _ f as .none n = _ from h1], ?_⟩
      obtain ⟨o1, d1, _⟩ := enter_owns h1
      obtain ⟨o2, d2, _⟩ := enter_owns hg
      exact ⟨[fr], g, [], [], rfl, rfl, ⟨h2, n, m, .none, by simp [bottom, d1], by rwa [slotsOf_one], o2,
        .nil less⟩, h3⟩
    · cases ht
  obtain ⟨c', s, hs, cut⟩ := first
  refine ⟨c', s, hs, Walk.follows (N := N + 3) (P := fun s t => P.duo.Cut s t ∧ R s ∧ Q t) ?_ ⟨cut, r0 _ _ hs, q0⟩⟩
  rintro s t ⟨⟨fs, g, ss, ts, e1, e2, h1, h2⟩, r, q⟩
  obtain ⟨sf, sm⟩ := s
  obtain ⟨tf, tm⟩ := t
  cases e1; cases e2
  have on : P.duo.On fs g sm tm ⟨fs ++ ss, sm⟩ ⟨g :: ts, tm⟩ := ⟨h1, rR r, rQ q⟩
  rcases h2 with h2 | h2
  · exact walk_keep hR hQ ((Base.twin H h2 _ _ _ _ _ _ on r q).mono id id (by omega)) r q
  · exact walk_keep hR hQ ((hN _ _ _ _ h2 _ _ on r q).mono id id (by omega)) r q

theorem Ok.base (H : P.Ok) : Base P (Reached P.W P.A) (Reached P.W P.B) := by
  refine ⟨H.sane, fun _ _ _ _ _ _ call own => .link (link H.sane.tab (H.pair _ _ ?_))⟩
  rcases (act_call call).2 with h | ⟨w, h⟩ | h | h
  · exact own h
  · exact H.dyn w _ h
  · exact H.boot _ (.inl h)
  · exact H.boot _ (.inr h)

theorem Ok.follows (H : P.Ok) {f : FnId} {as : List Val} {n m : Mem} {c : Choice} {t : State} (hf : P.pairs f f) (ha : ArgsOk P.A f as)
    (hb : ArgsOk P.B f as) (less : n.Less m) (hn : n.Ok) (hm : m.Ok) (ht : start P.B c f as m = some t) :
    ∃ c' s, start P.A c' f as n = some s ∧ Follows P.W P.A s P.B t :=
  H.base.follows (fun h k => h.step k) (fun h k => h.step k) id id (H.walk.imp fun _ h fs g n m r s t on _ _ => h fs g n m r s t on)
    (link H.sane.tab (H.pair f f hf)) ha less hn hm ht (fun c' s hs => ⟨f, as, n, c', s, [], ha, hn, hs, .here s⟩) ⟨f, as, m, c, t, [], hb, hm, ht, .here t⟩

theorem refinesOn (H : P.Ok) {Q : FnId → Prop} (hq : ∀ f, Q f → P.pairs f f)
    (head : ∀ f h, Q f → P.A.head? f = some h → P.B.head? f = some h)
    (starts : ∀ f as, Q f → ArgsOk P.A f as → P.A.Starts f as → P.B.Starts f as) : RefinesOn Q P.W P.A P.B where
  tab := H.sane.tab
  head := head
  starts := starts
  run f as m c t q ha hm ht := H.follows (hq f q) ha (by
    obtain ⟨x, hx, hl, hv⟩ := ha
    exact ⟨x, head f x q hx, hl, H.sane.tab ▸ hv⟩) (.refl m) hm hm ht

end

def self (W : World) (M : Module) : Pass := ⟨W, M, M, Eq, fun _ _ _ _ => False⟩

theorem self_ok {W : World} {M : Module} (hM : Fine W M) : (self W M).Ok := by
  refine ⟨⟨hM, hM, rfl⟩, fun _ _ _ => rfl, fun _ _ => rfl, ?_, ⟨0, fun _ _ _ _ h => h.elim⟩⟩
  rintro a _ rfl
  cases h : M.fn? a with
  | none => exact .gone h
  | some x => cases hx : x.body with
    | none => exact .outside rfl h hx h hx
    | some bs =>
      have hb : M.body? a = some bs := by simp only [Module.body?, h, Option.bind_some, hx]
      exact .same rfl hb hb (fun _ _ _ _ _ _ _ _ => rfl) rfl

end Pass

theorem Fine.later {W : World} {M : Module} (hM : Fine W M) {f : FnId} {as : List Val} {n m : Mem} {c : Choice} {t : State} (ha : ArgsOk M f as)
    (less : n.Less m) (hn : n.Ok) (hm : m.Ok) (ht : start M c f as m = some t) : ∃ c' s, start M c' f as n = some s ∧ Follows W M s M t :=
  (Pass.self_ok hM).follows rfl ha ha less hn hm ht

theorem RefinesFrom.next {Z : Starts} {W : World} {I O : Module} (h : RefinesFrom Z W I O) (hI : Fine W I) {f : FnId} {as : List Val} {n m : Mem}
    {c : Choice} {t : State} (z : Z f as m) (ha : ArgsOk I f as) (less : n.Less m) (hn : n.Ok) (hm : m.Ok) (ht : start O c f as m = some t) :
    ∃ c' s, start I c' f as n = some s ∧ Follows W I s O t := by
  obtain ⟨c1, s1, h1, h2⟩ := h.run f as m c t z ha hm ht
  obtain ⟨c2, s2, h3, h4⟩ := hI.later ha less hn hm h1
  exact ⟨c2, s2, h3, h4.trans h2⟩

structure Visit where
  fn : FnId
  args : List Val
  seen : List Event
  got : Option Val

inductive Session (Z : Starts) (W : World) (M : Module) : Mem → List Visit → Mem → Prop
  | none (m : Mem) : Session Z W M m [] m
  | more {m m' m'' : Mem} {x : Visit} {xs : List Visit} {c : Choice} {t : State} : Z x.fn x.args m → ArgsOk M x.fn x.args →
      start M c x.fn x.args m = some t → Ends W M t x.seen (.ret x.got m') → Session Z W M m' xs m'' → Session Z W M m (x :: xs) m''

def SessionWrong (W : World) (M : Module) (n : Mem) (xs : List Visit) : Prop :=
  ∃ ys x zs n' c s, xs = ys ++ x :: zs ∧ Session (fun _ _ _ => True) W M n ys n' ∧ start M c x.fn x.args n' = some s ∧ WrongBy W M s x.seen

theorem step_ret {F : Fixed} {M : Module} {c : Choice} {s : State} {v : Option Val} {m : Mem} (h : step F M c s = .fin (.ret v m)) :
    ∃ rs, m = s.mem.close rs := by
  have jumps : ∀ {fr rest m' t}, jump F M fr rest m' t ≠ .fin (.ret v m) := by
    intro fr rest m' t h; unfold jump at h; split at h <;> cases h
  unfold step at h
  split at h
  · cases h
  · rename_i fr rest _
    split at h
    · cases h
    · split at h
      · unfold stepInst at h
        split at h
        · split at h <;> cases h
        · unfold stepAct at h
          repeat' split at h
          all_goals cases h
      · unfold stepTerm at h
        split at h
        · exact (jumps h).elim
        · exact (jumps h).elim
        · exact (jumps h).elim
        · dsimp only at h
          split at h
          · cases h; exact ⟨_, rfl⟩
          · cases h
        · cases h

theorem ends_ok {W : World} {M : Module} (hM : Fine W M) {f : FnId} {as : List Val} {m m' : Mem} {c : Choice} {t : State} {tr : List Event}
    {v : Option Val} (ha : ArgsOk M f as) (hm : m.Ok) (ht : start M c f as m = some t) (he : Ends W M t tr (.ret v m')) : m'.Ok := by
  obtain ⟨s, c', runs, e⟩ := he
  have ok := (hM f as m c t tr s ha hm ht runs).1
  obtain ⟨rs, rfl⟩ := step_ret e
  exact Mem.close_ok ok rs

theorem RefinesFrom.args_back {Z : Starts} {W : World} {I O : Module} (h : RefinesFrom Z W I O) {f : FnId} {as : List Val} {m : Mem}
    (z : Z f as m) (had : Had I f) (ha : ArgsOk O f as) : ArgsOk I f as := by
  obtain ⟨x, hx, hl, hv⟩ := ha
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp had
  have e : I.head? f = some y.head := by simp only [Module.head?, hy, Option.map_some]
  have := (h.head f as m _ z e).symm.trans hx
  cases this
  exact ⟨_, e, hl, h.tab ▸ hv⟩

theorem RefinesFrom.session {Z : Starts} {W : World} {I O : Module} (h : RefinesFrom Z W I O) (hI : Fine W I) (hO : Fine W O)
    (had : ∀ f as m, Z f as m → Had I f) {xs : List Visit} {m m' : Mem} (k : Session Z W O m xs m') :
    ∀ {n : Mem}, n.Less m → n.Ok → m.Ok → (∃ n', Session (fun _ _ _ => True) W I n xs n' ∧ n'.Less m') ∨ SessionWrong W I n xs := by
  induction k with
  | none m => exact fun {n} l _ _ => .inl ⟨n, .none n, l⟩
  | more z ha ht he _ ih =>
    intro n l hn hm
    have hai := h.args_back z (had _ _ _ z) ha
    obtain ⟨c', s, hs, hf⟩ := h.next hI z hai l hn hm ht
    rcases hf.ends _ _ he with ⟨e, h1, h2⟩ | hw
    · cases e with
      | ret v n' =>
        obtain ⟨rfl, h2⟩ := h2
        rcases ih h2 (ends_ok hI hai hn hs h1) (ends_ok hO ha hm ht he) with ⟨n'', h3, h4⟩ | ⟨ys, x, zs, n'', c'', s', rfl, h3, h4, h5⟩
        · exact .inl ⟨n'', .more trivial hai hs h1 h3, h4⟩
        · exact .inr ⟨_ :: ys, x, zs, n'', c'', s', rfl, .more trivial hai hs h1 h3, h4, h5⟩
      | trap => cases h2
      | wrong w => exact .inr ⟨[], _, _, n, c', s, rfl, .none n, hs, _, w, List.prefix_rfl, h1⟩
    · exact .inr ⟨[], _, _, n, c', s, rfl, .none n, hs, hw⟩

end Ir
