import IrElide.Track
import IrElide.Sure
set_option autoImplicit false

namespace Ir.Elide

def Link (A : Module) (F : Fixed) (c : Frame) (as : List Val) : List Frame → Prop
  | [] => True
  | w :: _ => ∃ bs b p i st, A.body? w.fn = some bs ∧ bs[w.blk]? = some b ∧ w.pos = p + 1 ∧ b.insts[p]? = some i ∧ i.op ≠ .total .not ∧
      c.dest = dest i.res st ∧ ∀ q, i.op = .call q → c.fn = q ∧ as = i.args.map (opnd F A.tab w.env)

inductive Chain (A : Module) (F : Fixed) : List Frame → Prop
  | nil : Chain A F []
  | cons {c : Frame} {rest : List Frame} (as : List Val) : Kept A as c → Link A F c as rest → Chain A F rest → Chain A F (c :: rest)

def Passed (A : Module) (F : Fixed) (f : Frame) : Prop :=
  ∀ p b i q, f.pos = p + 1 → A.block? f.fn f.blk = some b → b.insts[p]? = some i → i.op = .call q → Inst.fresh i = true →
    ∀ k, sure A q k = true → ∀ v, (i.args.map (opnd F A.tab f.env))[k]? = some v → v.isTrue = true

theorem fresh_args {F : Fixed} {B : Tables} {i : Inst} (h : Inst.fresh i = true) {e e' : Env}
    (k : i.res = none ∧ e' = e ∨ ∃ r w, i.res = some r ∧ e' = e.insert r w) : i.args.map (opnd F B e') = i.args.map (opnd F B e) := by
  rcases k with ⟨_, rfl⟩ | ⟨r, w, h1, rfl⟩
  · rfl
  refine List.map_congr_left fun o ho => ?_
  have := List.all_eq_true.mp h o ho
  cases o with
  | val v =>
    have : r ≠ v := by
      intro e; subst e
      simp [Opnd.uses, h1] at this
    show Env.val _ v = Env.val _ v
    simp only [Env.val, Std.TreeMap.getD_eq_getD_getElem?, Env.get_insert, this, ite_false]
  | _ => rfl

def Sound (A : Module) (F : Fixed) (fs : List Frame) : Prop := Chain A F fs ∧ ∀ f, fs.head? = some f → Passed A F f

section
variable {A : Module} {F : Fixed}

theorem Passed.zero {f : Frame} (h : f.pos = 0) : Passed A F f := fun p _ _ _ hp => by omega

theorem Passed.other {f : Frame} {b : Block} {i : Inst} {p : Nat} (hb : A.block? f.fn f.blk = some b) (hp : f.pos = p + 1) (hi : b.insts[p]? = some i)
    (h : ∀ q, i.op ≠ .call q) : Passed A F f := by
  intro p' b' i' q h1 h2 h3 h4
  rw [hb] at h2; cases h2
  have : p' = p := by omega
  subst this
  rw [hi] at h3; cases h3
  exact absurd h4 (h q)

theorem block_split {f : Frame} {b : Block} (h : A.block? f.fn f.blk = some b) : ∃ bs, A.body? f.fn = some bs ∧ bs[f.blk]? = some b :=
  Option.bind_eq_some_iff.mp h

theorem Chain.move {f g : Frame} {rest : List Frame} (h : Chain A F (f :: rest)) (hf : g.dest = f.dest) (hn : g.fn = f.fn)
    (k : ∀ as, Kept A as f → Kept A as g) : Chain A F (g :: rest) := by
  cases h with
  | cons as h1 h2 h3 =>
    refine .cons as (k as h1) ?_ h3
    cases rest with
    | nil => trivial
    | cons w rest => simp only [Link, hf, hn] at h2 ⊢; exact h2

theorem Chain.set {f : Frame} {rest : List Frame} {b : Block} {i : Inst} {e : Env} (h : Chain A F (f :: rest)) (hb : A.block? f.fn f.blk = some b)
    (hi : b.insts[f.pos]? = some i) (he : i.res = none ∧ e = f.env ∨ ∃ r w, i.res = some r ∧ e = f.env.insert r w)
    (how : (∃ m fill v m', act F A.tab m fill i.op i.ty i.tys (i.args.map (opnd F A.tab f.env)) = .val v m' ∧ e = f.env.set i.res v) ∨ i.op ≠ .total .not) :
    Chain A F ({ f with env := e, pos := f.pos + 1 } :: rest) := by
  obtain ⟨bs, h1, h2⟩ := block_split hb
  refine h.move rfl rfl fun as k => kept_put k h1 h2 hi he (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (fun _ k p R w _ H hd r hr => ?_) fun h => absurd rfl h
  rcases how with ⟨m, fill, v, m', ha, rfl⟩ | h
  · by_cases hw : w.isTrue = true
    · exact .inl hw
    · obtain ⟨x, rfl, hx⟩ := denied hd H.arg (by simpa using hw) ha
      exact .inr ⟨x, by rw [hr]; simp [Env.set], hx⟩
  · simp only [denies, Bool.and_eq_true, beq_iff_eq] at hd
    exact absurd hd.1.1.1 h

theorem set_cases (e : Env) (d : Option Vid) (v : Option Val) : e.set d v = e ∨ ∃ r w, d = some r ∧ e.set d v = e.insert r w := by
  cases d <;> cases v <;> first | exact .inl rfl | exact .inr ⟨_, _, rfl, rfl⟩

theorem Chain.put {f : Frame} {rest : List Frame} {b : Block} {i : Inst} {v : Option Val} (h : Chain A F (f :: rest)) (hb : A.block? f.fn f.blk = some b)
    (hi : b.insts[f.pos]? = some i)
    (how : (∃ m fill m', act F A.tab m fill i.op i.ty i.tys (i.args.map (opnd F A.tab f.env)) = .val v m') ∨ i.op ≠ .total .not) :
    Chain A F (f.after i.res v :: rest) := by
  obtain ⟨bs, h1, h2⟩ := block_split hb
  have how' : (∃ m fill v' m', act F A.tab m fill i.op i.ty i.tys (i.args.map (opnd F A.tab f.env)) = .val v' m' ∧
      f.env.set i.res v = f.env.set i.res v') ∨ i.op ≠ .total .not := how.imp (fun ⟨m, fill, m', h⟩ => ⟨m, fill, v, m', h, rfl⟩) id
  rcases set_cases f.env i.res v with he | ⟨r, w, hr, he⟩
  · refine h.move rfl rfl fun as k => ?_
    intro k0 bs' p R hbs' Q
    obtain ⟨w, h3, h4⟩ := k k0 bs' p R hbs' Q
    refine ⟨w, h3, ?_⟩
    by_cases hw : w.isTrue = true
    · exact .inl hw
    rcases h4 with h4 | H
    · exact .inl h4
    refine .inr ⟨by show (f.env.set i.res v)[p]? = _; rw [he]; exact H.arg, H.blk, ?_⟩
    intro b' j i' r hb' hj hi' hd hr
    by_cases hjn : j = f.pos
    · subst hjn
      have hb' : bs'[f.blk]? = some b' := hb'
      rw [show A.body? f.fn = some bs' from hbs'] at h1; cases h1
      rw [h2] at hb'; cases hb'
      rw [hi] at hi'; cases hi'
      rcases how with ⟨m, fill, m', ha⟩ | h
      · obtain ⟨x, rfl, hx⟩ := denied hd H.arg (by simpa using hw) ha
        exact ⟨x, by show (f.env.set i.res (some x))[r]? = _; rw [hr]; simp [Env.set], hx⟩
      · simp only [denies, Bool.and_eq_true, beq_iff_eq] at hd
        exact absurd hd.1.1.1 h
    · obtain ⟨x, h5, h6⟩ := H.nots b' j i' r hb' (by have : j < f.pos + 1 := hj; omega) hi' hd hr
      exact ⟨x, by show (f.env.set i.res v)[r]? = _; rw [he]; exact h5, h6⟩
  · exact h.set hb hi (.inr ⟨r, w, hr, he⟩) how'

theorem code_split {f : Frame} {b : Block} (h : A.block? f.fn f.blk = some b) :
    A.code f = some (match b.insts[f.pos]? with | some i => .inl i | none => .inr b.term) := by
  simp only [Module.code, h, Option.map_some]
  cases b.insts[f.pos]? <;> rfl

theorem act_op {F : Fixed} {B : Tables} {m : Mem} {fill : Raw} {op : Op} {q : FnId} {ty : Option Ty} {tys : List (Option Ty)} {as : List Val} (h : op = .call q) :
    act F B m fill op ty tys as = .call q as false := by subst h; rfl

theorem not_no_call {F : Fixed} {B : Tables} {m : Mem} {fill : Raw} {ty : Option Ty} {tys : List (Option Ty)} {as : List Val} :
    ∃ v, act F B m fill (.total .not) ty tys as = .val v m := by
  unfold act
  dsimp only
  split
  · unfold Fixed.lanes; simp [Op.mayTrap]
  · exact ⟨_, rfl⟩

theorem sound_step {W : World} {c : Choice} {s : State} (h : Sound A W.toFixed s.frames) :
    (∀ s', step W.toFixed A c s = .next s' → Sound A W.toFixed s'.frames) ∧
      ∀ o as k, step W.toFixed A c s = .ask o as k → ∀ r m, Sound A W.toFixed (k r m).frames := by
  obtain ⟨fs, n⟩ := s
  cases fs with
  | nil => exact ⟨fun s' h => (by cases h), fun o as k h => by cases h⟩
  | cons f rest =>
  obtain ⟨ch, _⟩ := h
  cases hb : A.block? f.fn f.blk with
  | none =>
    have : step W.toFixed A c ⟨f :: rest, n⟩ = .fin (.wrong .stuck) := by unfold step; simp only [hb]
    exact ⟨fun s' h => (by rw [this] at h; cases h), fun o as k h => by rw [this] at h; cases h⟩
  | some b =>
  have cd := code_split hb
  obtain ⟨bs, hbs, hbb⟩ := block_split hb
  cases hi : b.insts[f.pos]? with
  | some i =>
    rw [hi] at cd
    rw [step_inst cd]
    unfold stepInst
    split
    · rename_i hs
      refine ⟨fun s' h => ?_, fun o as k h => ?_⟩
      · split at h
        · cases h
          exact ⟨ch.put hb hi (.inr (by rw [hs]; decide)), fun g hg => by cases hg; exact .other hb rfl hi (by rw [hs]; simp)⟩
        · cases h
      · split at h <;> cases h
    · rename_i hs
      cases ha : act W.toFixed A.tab n c.fill i.op i.ty i.tys (i.args.map (opnd W.toFixed A.tab f.env)) with
      | trap q => exact ⟨fun s' h => (by cases h), fun o as k h => by cases h⟩
      | wrong q => exact ⟨fun s' h => (by cases h), fun o as k h => by cases h⟩
      | val v m' =>
        refine ⟨fun s' h => ?_, fun o as k h => by cases h⟩
        cases h
        exact ⟨ch.put hb hi (.inl ⟨_, _, _, ha⟩), fun g hg => by cases hg; exact .other hb rfl hi fun q e => by rw [act_op e] at ha; cases ha⟩
      | ask o' as' =>
        refine ⟨fun s' h => (by cases h), fun o as k h r m => ?_⟩
        cases h
        refine ⟨ch.put hb hi (.inr fun e => ?_), fun g hg => by cases hg; exact .other hb rfl hi fun q e => by rw [act_op e] at ha; cases ha⟩
        rw [e] at ha; obtain ⟨v, hv⟩ := not_no_call (F := W.toFixed) (B := A.tab) (m := n) (fill := c.fill) (ty := i.ty) (tys := i.tys) (as := i.args.map (opnd W.toFixed A.tab f.env))
        rw [hv] at ha; cases ha
      | call q as st =>
        have nn : i.op ≠ .total .not := by
          intro e
          rw [e] at ha; obtain ⟨v, hv⟩ := not_no_call (F := W.toFixed) (B := A.tab) (m := n) (fill := c.fill) (ty := i.ty) (tys := i.tys) (as := i.args.map (opnd W.toFixed A.tab f.env))
          rw [hv] at ha; cases ha
        have direct : ∀ q', i.op = .call q' → q = q' ∧ as = i.args.map (opnd W.toFixed A.tab f.env) := by
          intro q' e; rw [act_op e] at ha; cases ha; exact ⟨rfl, rfl⟩
        simp only [stepAct]
        split
        · exact ⟨fun s' h => (by cases h), fun o as k h => by cases h⟩
        split
        · exact ⟨fun s' h => (by cases h), fun o as k h => by cases h⟩
        rename_i x hx
        split
        · rename_i hn
          refine ⟨fun s' h => (by cases h), fun o as' k h r m => ?_⟩
          cases h
          refine ⟨ch.put hb hi (.inr nn), fun g hg => ?_⟩
          cases hg
          intro p b' i' q' h1 h2 h3 h4 _ k hk
          change A.block? f.fn f.blk = some b' at h2
          rw [hb] at h2; cases h2
          have : p = f.pos := by have : f.pos + 1 = p + 1 := h1; omega
          subst this
          rw [hi] at h3; cases h3
          obtain ⟨bs', _, _, h5, _⟩ := sure_quiet hk
          rw [← (direct q' h4).1] at h5
          simp only [Module.body?, hx, Option.bind_some, hn] at h5
          cases h5
        · split
          · split
            · rename_i fr m' he
              refine ⟨fun s' h => ?_, fun o as' k h => by cases h⟩
              cases h
              obtain ⟨b0, e1, e2, e3, e4, _⟩ := enter_go he
              refine ⟨.cons as ?_ ?_ ?_, fun g hg => by cases hg; exact .zero (by rw [e4])⟩
              · rw [e4]
                exact kept_enter e1 e2 fun e _ _ _ h1 h2 h3 => bind_get _ _ e h1 h2 h3
              · refine ⟨bs, b, f.pos, i, st, hbs, hbb, rfl, hi, nn, by rw [e4], fun q' e => ?_⟩
                obtain ⟨h1, h2⟩ := direct q' e
                exact ⟨by rw [e4]; exact h1, h2⟩
              · refine ch.move rfl rfl fun as' k => ?_
                intro k0 bs' p R hbs' Q
                obtain ⟨w, h3, h4⟩ := k k0 bs' p R hbs' Q
                refine ⟨w, h3, h4.imp id fun H => ⟨H.arg, H.blk, ?_⟩⟩
                intro b' j i' r hb' hj hi' hd hr
                by_cases hjn : j = f.pos
                · subst hjn
                  have hb' : bs'[f.blk]? = some b' := hb'
                  rw [show A.body? f.fn = some bs' from hbs'] at hbs; cases hbs
                  rw [hbb] at hb'; cases hb'
                  rw [hi] at hi'; cases hi'
                  simp only [denies, Bool.and_eq_true, beq_iff_eq] at hd
                  exact absurd hd.1.1.1 nn
                · exact H.nots b' j i' r hb' (by have : j < f.pos + 1 := hj; omega) hi' hd hr
            · exact ⟨fun s' h => (by cases h), fun o as k h => by cases h⟩
            · exact ⟨fun s' h => (by cases h), fun o as k h => by cases h⟩
          · exact ⟨fun s' h => (by cases h), fun o as k h => by cases h⟩
  | none =>
    rw [hi] at cd
    rw [step_term cd]
    cases hp : b.term.pick W.toFixed A.tab f.env with
    | some t =>
      rw [stepTerm_pick hp]
      cases hc : A.block? f.fn t.blk with
      | none => rw [jump_none hc]; exact ⟨fun s' h => (by cases h), fun o as k h => by cases h⟩
      | some d =>
        rw [jump_some hc]
        refine ⟨fun s' h => ?_, fun o as k h => by cases h⟩
        cases h
        obtain ⟨bs', h1, h2⟩ := Option.bind_eq_some_iff.mp hc
        rw [hbs] at h1; cases h1
        exact ⟨ch.move rfl rfl fun as k => kept_jump k hbs hbb hi hp h2 fun e vs _ hr => bind_notin _ vs e hr,
          fun g hg => by cases hg; exact .zero rfl⟩
    | none =>
      cases ht : b.term with
      | br => rw [ht] at hp; cases hp
      | cbr => rw [ht] at hp; cases hp
      | switch => rw [ht] at hp; cases hp
      | unreachable => exact ⟨fun s' h => (by cases h), fun o as k h => by cases h⟩
      | ret o =>
        cases rest with
        | nil => exact ⟨fun s' h => (by cases h), fun o as k h => by cases h⟩
        | cons w rest =>
          refine ⟨fun s' h => ?_, fun o as k h => by cases h⟩
          cases h
          cases ch with
          | cons as k0 link tail =>
            obtain ⟨ws, wb, p, i, st, w1, w2, w3, w4, w5, w6, w7⟩ := link
            have wblock : A.block? w.fn w.blk = some wb := by simp only [Module.block?, w1, Option.bind_some, w2]
            have he : i.res = none ∧ give w.env f.dest (o.map (opnd W.toFixed A.tab f.env)) = w.env ∨
                  ∃ r x, i.res = some r ∧ give w.env f.dest (o.map (opnd W.toFixed A.tab f.env)) = w.env.insert r x := by
                rw [w6]
                cases i.res with
                | none => exact .inl ⟨rfl, rfl⟩
                | some r => cases st <;> exact .inr ⟨r, _, rfl, rfl⟩
            refine ⟨?_, fun g hg => ?_⟩
            · refine tail.move rfl rfl fun as' k => ?_
              exact kept_put (f := w) k w1 w2 w4 (pos := w.pos) he (by omega) (by omega) (by omega) (fun h => by omega) fun _ p => by
                simp only [denies, Bool.and_eq_false_iff, beq_eq_false_iff_ne]; exact .inl (.inl (.inl w5))
            · cases hg
              intro p' b' i' q h1 h2 h3 h4 h5 k hk v hv
              change A.block? w.fn w.blk = some b' at h2
              rw [wblock] at h2; cases h2
              have : p' = p := by have : w.pos = p' + 1 := h1; omega
              subst this
              rw [w4] at h3; cases h3
              obtain ⟨g1, g2⟩ := w7 q h4
              obtain ⟨x, g3, g4⟩ := kept_ret k0 hbs hbb ht (g1.symm ▸ hk)
              have hv : (i.args.map (opnd W.toFixed A.tab (give w.env f.dest (o.map (opnd W.toFixed A.tab f.env)))))[k]? = some v := hv
              rw [fresh_args h5 he] at hv
              rw [← g2, g3] at hv
              cases hv
              exact g4

theorem sound_reached {W : World} {s : State} (h : Reached W A s) : Sound A W.toFixed s.frames := by
  obtain ⟨f, as, m, c, t, tr, _, _, h1, h2⟩ := h
  have base : Sound A W.toFixed t.frames := by
    unfold start at h1
    split at h1
    · rename_i fr m' he
      cases h1
      obtain ⟨b, e1, e2, _, e4, _⟩ := enter_go he
      refine ⟨.cons as ?_ trivial .nil, fun g hg => by cases hg; exact .zero (by rw [e4])⟩
      rw [e4]
      exact kept_enter e1 e2 fun e _ _ _ h1 h2 h3 => bind_get _ _ e h1 h2 h3
    · cases h1
  clear h1
  induction h2 with
  | here => exact base
  | more st _ ih =>
    refine ih ?_
    cases st with
    | silent h => exact (sound_step base).1 _ h
    | outside h _ => exact (sound_step base).2 _ _ _ h _ _

def Live (W : World) (A : Module) (f : Frame) : Prop := ∃ ss n, Reached W A ⟨f :: ss, n⟩

theorem Live.fine {W : World} {f : Frame} (H : Fine W A) (h : Live W A f) : f.Fine A := by
  obtain ⟨ss, n, h⟩ := h; exact (H.at h).2 f rfl

theorem Live.passed {W : World} {f : Frame} (h : Live W A f) : Passed A W.toFixed f := by
  obtain ⟨ss, n, h⟩ := h; exact (sound_reached h).2 f rfl

end

end Ir.Elide
