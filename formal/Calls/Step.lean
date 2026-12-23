import Calls.Site

open Checked Model

namespace Calls

theorem istep_carry {P P' : Prog} {C : CallRel} {b i : Nat} {σ : Env} {I I' : Inst} {xs xs' : List Val} {s : St}
    (hs : instSem P'.M P'.fn I' xs' = instSem P.M P.fn I xs) (hr : I'.res = I.res)
    (hb : ∀ r x, BindOk P r x → BindOk P' r x) (h : IStep P C b i σ I xs s) : IStep P' C b i σ I' xs' s := by
  cases h with
  | val h1 h2 h3 => exact .val (hs.trans h1) (hr.trans h2) (hb _ _ h3)
  | unit h1 h2 => exact .unit (hs.trans h1) (hr.trans h2)
  | trap h1 => exact .trap (hs.trans h1)
  | anyVal h1 h2 h3 => exact .anyVal (hs.trans h1) (hr.trans h2) (hb _ _ h3)
  | anyUnit h1 h2 => exact .anyUnit (hs.trans h1) (hr.trans h2)
  | anyTrap h1 => exact .anyTrap (hs.trans h1)
  | callVal h1 h2 h3 h4 => exact .callVal (hs.trans h1) h2 (hr.trans h3) (hb _ _ h4)
  | callUnit h1 h2 h3 => exact .callUnit (hs.trans h1) h2 (hr.trans h3)
  | callTrap h1 => exact .callTrap (hs.trans h1)

theorem step_of_noCall {P : Prog} {C : CallRel} {s s' : St} (h : Step P noCall s s') : Step P C s s' := by
  cases h with
  | inst hB hI hx his =>
    refine .inst hB hI hx ?_
    cases his with
    | val h1 h2 h3 => exact .val h1 h2 h3
    | unit h1 h2 => exact .unit h1 h2
    | trap h1 => exact .trap h1
    | anyVal h1 h2 h3 => exact .anyVal h1 h2 h3
    | anyUnit h1 h2 => exact .anyUnit h1 h2
    | anyTrap h1 => exact .anyTrap h1
    | callVal _ h2 => exact absurd h2 id
    | callUnit _ h2 => exact absurd h2 id
    | callTrap h1 => exact .callTrap h1
  | br hB ht hj => exact .br hB ht hj
  | cbrT hB ht hc hj => exact .cbrT hB ht hc hj
  | cbrF hB ht hc hj => exact .cbrF hB ht hc hj
  | sw hB ht hm hj => exact .sw hB ht hm hj
  | ret hB ht he => exact .ret hB ht he

theorem xstep_of_noCall {P : Prog} {C : CallRel} {s s' : St} (h : XStep P noCall s s') : XStep P C s s' :=
  ⟨step_of_noCall h.1, h.2⟩

section
variable {M : Module} {X : Nat → Pact} {fn : Fn} {bs : List Block} {fs : List Fn} {body : Option (List Block)}
  {cs js qs : List Nat} {σ₀ σ : Env} {b j : Nat}

abbrev New (M : Module) (fs : List Fn) (fn : Fn) (body : Option (List Block)) (bs : List Block) (cs js qs : List Nat) : Prog :=
  copyOf M fs fn body (rewrite M.fns.length ⟨M, fn, bs⟩ cs js qs)

structure Spot (M : Module) (X : Nat → Pact) (fn : Fn) (bs : List Block) (fs : List Fn) (cs js qs : List Nat)
    (σ₀ : Env) (b j : Nat) (σ : Env) : Prop where
  table : Table M fs
  fit : Fit M X ⟨M, fn, bs⟩ σ₀ cs js qs
  reach : XReach ⟨M, fn, bs⟩ (Keeps X) σ₀ (.run b j σ)
  named : ∀ v x, σ v = some x → Named M.fns.length x
  closed : ∀ (b : Nat) (B : Block) (I : Inst) (h : Nat) (rest : List Opnd), bs[b]? = some B → I ∈ B.insts → I.args = .func h :: rest → h < M.fns.length

theorem new_get {B : Block} (hB : bs[b]? = some B) :
    (New M fs fn body bs cs js qs).bs[b]? = some (swapBlock M.fns.length bs cs js qs b B) := by
  show (rewrite _ _ _ _ _)[b]? = _
  rw [rewrite_get]; show Option.map _ (bs[b]?) = _; rw [hB]; rfl

theorem new_back {B' : Block} (hB' : (New M fs fn body bs cs js qs).bs[b]? = some B') :
    ∃ B, bs[b]? = some B ∧ B' = swapBlock M.fns.length bs cs js qs b B := by
  have h : (rewrite M.fns.length ⟨M, fn, bs⟩ cs js qs)[b]? = some B' := hB'
  rw [rewrite_get] at h
  cases hB : bs[b]? with
  | none => rw [show (Prog.mk M fn bs).bs = bs from rfl, hB] at h; cases h
  | some B => rw [show (Prog.mk M fn bs).bs = bs from rfl, hB] at h; cases h; exact ⟨B, rfl, rfl⟩

theorem new_inst {B : Block} {I : Inst} (hI : B.insts[j]? = some I) :
    (swapBlock M.fns.length bs cs js qs b B).insts[j]? = some (swapInst M.fns.length bs cs qs b j I) := by
  rw [swapBlock_insts, hI]; rfl

theorem new_inst_back {B : Block} {I' : Inst} (hI' : (swapBlock M.fns.length bs cs js qs b B).insts[j]? = some I') :
    ∃ I, B.insts[j]? = some I ∧ I' = swapInst M.fns.length bs cs qs b j I := by
  rw [swapBlock_insts] at hI'
  cases hI : B.insts[j]? with
  | none => rw [hI] at hI'; cases hI'
  | some I => rw [hI] at hI'; cases hI'; exact ⟨I, rfl, rfl⟩

theorem jump_new {t : Nat} {as : List Opnd} {s : St} (h : Jump ⟨M, fn, bs⟩ σ t as s) :
    Jump (New M fs fn body bs cs js qs) σ t as s := by
  obtain ⟨B, xs, hB, hx, hp, rfl⟩ := h
  refine ⟨_, xs, new_get hB, ?_, ?_, ?_⟩
  · rw [swapBlock_params]; exact copy_jumpArgs.trans hx
  · rw [swapBlock_params]; exact copy_paramsOk.mpr hp
  · rw [swapBlock_params]

theorem jump_old {t : Nat} {as : List Opnd} {s : St} (h : Jump (New M fs fn body bs cs js qs) σ t as s) :
    Jump ⟨M, fn, bs⟩ σ t as s := by
  obtain ⟨B', xs, hB', hx, hp, rfl⟩ := h
  obtain ⟨B, hB, rfl⟩ := new_back hB'
  rw [swapBlock_params] at hx hp ⊢
  exact ⟨B, xs, hB, copy_jumpArgs.symm.trans hx, copy_paramsOk.mp hp, rfl⟩

theorem Spot.closedAt (S : Spot M X fn bs fs cs js qs σ₀ b j σ) {B : Block} {I : Inst} (hB : bs[b]? = some B)
    (hI : B.insts[j]? = some I) : ∀ h rest, I.args = .func h :: rest → h < M.fns.length :=
  fun h rest e => S.closed b B I h rest hB (List.mem_of_getElem? hI) e

theorem Spot.taken (S : Spot M X fn bs fs cs js qs σ₀ b j σ) {B : Block} (hB : bs[b]? = some B)
    (hj : j = B.insts.length) (hb : b ∈ js) {c : Opnd} {t f : Nat} {ta fa : List Opnd} (ht : B.term = .cbr c t ta f fa) :
    condVal fn σ c = some true := by
  subst hj
  have hbB := blockAt_of hB
  exact S.fit.taken b hb σ c t ta f fa (by show XReach _ _ _ (.run b (blockAt bs b).insts.length σ); rw [hbB]; exact S.reach)
    (by show (blockAt bs b).term = _; rw [hbB]; exact ht)

theorem step_new (S : Spot M X fn bs fs cs js qs σ₀ b j σ)
    (hnc' : ∀ k g ys, ¬ CallAt ⟨M, fn, bs⟩ ⟨k, b, j, σ⟩ g ys)
    {s : St} (h : Step ⟨M, fn, bs⟩ noCall (.run b j σ) s) :
    Step (New M fs fn body bs cs js qs) noCall (.run b j σ) s := by
  cases h with
  | @inst _ _ _ B I xs _ hB hI hx his =>
    obtain ⟨xs', hx', hm⟩ := inst_match (body := body) S.table S.fit S.reach S.named hB hI (S.closedAt hB hI) hx
    have hsem := hm.of_not_call (fun g ys e => hnc' 0 g ys ⟨B, I, xs, hB, hI, hx, e⟩)
    exact .inst (new_get hB) (new_inst hI) hx' (istep_carry (P := ⟨M, fn, bs⟩) (P' := New M fs fn body bs cs js qs) hsem (swapInst_res I) (fun _ _ => copy_bindOk.mpr) his)
  | @br _ _ B t as _ hB ht hj =>
    rcases swapBlock_term (n := M.fns.length) (cs := cs) (js := js) (qs := qs) (bs₀ := bs) (b := b) (B := B) with e | ⟨_, c, _, _, _, _, e, _⟩
    · have := Step.br (C := noCall) (new_get (M := M) (fn := fn) (fs := fs) (body := body) hB) (e.trans ht) (jump_new hj)
      rw [swapBlock_length] at this; exact this
    · rw [ht] at e; cases e
  | @cbrT _ _ B c t ta f fa _ hB ht hc hj =>
    rcases swapBlock_term (n := M.fns.length) (cs := cs) (js := js) (qs := qs) (bs₀ := bs) (b := b) (B := B) with e | ⟨_, c', t', ta', f', fa', e, e'⟩
    · have := Step.cbrT (C := noCall) (new_get (M := M) (fn := fn) (fs := fs) (body := body) hB) (e.trans ht) hc (jump_new hj)
      rw [swapBlock_length] at this; exact this
    · rw [ht] at e; cases e
      have := Step.br (C := noCall) (new_get (M := M) (fn := fn) (fs := fs) (body := body) hB) e' (jump_new hj)
      rw [swapBlock_length] at this; exact this
  | @cbrF _ _ B c t ta f fa _ hB ht hc hj =>
    rcases swapBlock_term (n := M.fns.length) (cs := cs) (js := js) (qs := qs) (bs₀ := bs) (b := b) (B := B) with e | ⟨hbJ, c', t', ta', f', fa', e, _⟩
    · have := Step.cbrF (C := noCall) (new_get (M := M) (fn := fn) (fs := fs) (body := body) hB) (e.trans ht) hc (jump_new hj)
      rw [swapBlock_length] at this; exact this
    · have := S.taken hB rfl hbJ ht
      rw [show condVal fn σ c = some false from hc] at this; cases this
  | @sw _ _ B sc ts t as _ hB ht hm hj =>
    rcases swapBlock_term (n := M.fns.length) (cs := cs) (js := js) (qs := qs) (bs₀ := bs) (b := b) (B := B) with e | ⟨_, c, _, _, _, _, e, _⟩
    · have := Step.sw (C := noCall) (new_get (M := M) (fn := fn) (fs := fs) (body := body) hB) (e.trans ht) hm (jump_new hj)
      rw [swapBlock_length] at this; exact this
    · rw [ht] at e; cases e
  | @ret _ _ B o v hB ht he =>
    rcases swapBlock_term (n := M.fns.length) (cs := cs) (js := js) (qs := qs) (bs₀ := bs) (b := b) (B := B) with e | ⟨_, c, _, _, _, _, e, _⟩
    · have := Step.ret (C := noCall) (new_get (M := M) (fn := fn) (fs := fs) (body := body) hB) (e.trans ht) (copy_evalRet.trans he)
      rw [swapBlock_length] at this; exact this
    · rw [ht] at e; cases e

theorem step_old (S : Spot M X fn bs fs cs js qs σ₀ b j σ) (hnc' : ∀ k g ys, ¬ CallAt ⟨M, fn, bs⟩ ⟨k, b, j, σ⟩ g ys)
    {s : St} (h : Step (New M fs fn body bs cs js qs) noCall (.run b j σ) s) :
    Step ⟨M, fn, bs⟩ noCall (.run b j σ) s := by
  cases h with
  | @inst _ _ _ B' I' xs' _ hB' hI' hx' his =>
    obtain ⟨B, hB, rfl⟩ := new_back hB'
    obtain ⟨I, hI, rfl⟩ := new_inst_back hI'
    obtain ⟨xs, hx, hm⟩ := inst_match_back (body := body) S.table S.fit S.reach S.named hB hI (S.closedAt hB hI) hx'
    have hsem := hm.of_not_call (fun g ys e => hnc' 0 g ys ⟨B, I, xs, hB, hI, hx, e⟩)
    exact .inst (P := ⟨M, fn, bs⟩) hB hI hx (istep_carry (P := New M fs fn body bs cs js qs) (P' := ⟨M, fn, bs⟩) hsem.symm (swapInst_res I).symm (fun _ _ => copy_bindOk.mp) his)
  | @br _ _ B' t as _ hB' ht hj =>
    obtain ⟨B, hB, rfl⟩ := new_back hB'
    rw [swapBlock_length] at S ⊢
    rcases swapBlock_term (n := M.fns.length) (cs := cs) (js := js) (qs := qs) (bs₀ := bs) (b := b) (B := B) with e | ⟨hbJ, c, t', ta', f, fa, e, e'⟩
    · exact .br (P := ⟨M, fn, bs⟩) hB (e.symm.trans ht) (jump_old hj)
    · rw [e'] at ht; cases ht
      exact .cbrT (P := ⟨M, fn, bs⟩) hB e (S.taken hB rfl hbJ e) (jump_old hj)
  | @cbrT _ _ B' c t ta f fa _ hB' ht hc hj =>
    obtain ⟨B, hB, rfl⟩ := new_back hB'
    rw [swapBlock_length]
    rcases swapBlock_term (n := M.fns.length) (cs := cs) (js := js) (qs := qs) (bs₀ := bs) (b := b) (B := B) with e | ⟨_, _, _, _, _, _, _, e'⟩
    · exact .cbrT (P := ⟨M, fn, bs⟩) hB (e.symm.trans ht) hc (jump_old hj)
    · rw [e'] at ht; cases ht
  | @cbrF _ _ B' c t ta f fa _ hB' ht hc hj =>
    obtain ⟨B, hB, rfl⟩ := new_back hB'
    rw [swapBlock_length]
    rcases swapBlock_term (n := M.fns.length) (cs := cs) (js := js) (qs := qs) (bs₀ := bs) (b := b) (B := B) with e | ⟨_, _, _, _, _, _, _, e'⟩
    · exact .cbrF (P := ⟨M, fn, bs⟩) hB (e.symm.trans ht) hc (jump_old hj)
    · rw [e'] at ht; cases ht
  | @sw _ _ B' sc ts t as _ hB' ht hm hj =>
    obtain ⟨B, hB, rfl⟩ := new_back hB'
    rw [swapBlock_length]
    rcases swapBlock_term (n := M.fns.length) (cs := cs) (js := js) (qs := qs) (bs₀ := bs) (b := b) (B := B) with e | ⟨_, _, _, _, _, _, _, e'⟩
    · exact .sw (P := ⟨M, fn, bs⟩) hB (e.symm.trans ht) hm (jump_old hj)
    · rw [e'] at ht; cases ht
  | @ret _ _ B' o v hB' ht he =>
    obtain ⟨B, hB, rfl⟩ := new_back hB'
    rw [swapBlock_length]
    rcases swapBlock_term (n := M.fns.length) (cs := cs) (js := js) (qs := qs) (bs₀ := bs) (b := b) (B := B) with e | ⟨_, _, _, _, _, _, _, e'⟩
    · exact .ret (P := ⟨M, fn, bs⟩) hB (e.symm.trans ht) (copy_evalRet.symm.trans he)
    · rw [e'] at ht; cases ht

theorem exact_new (S : Spot M X fn bs fs cs js qs σ₀ b j σ) {s : St} (h : Exact ⟨M, fn, bs⟩ (.run b j σ) s) :
    Exact (New M fs fn body bs cs js qs) (.run b j σ) s := by
  intro b' i' σ' B' I' n x y t r d e hB' hI' hop hx hres hr hd
  cases e
  obtain ⟨B, hB, rfl⟩ := new_back hB'
  obtain ⟨I, hI, rfl⟩ := new_inst_back hI'
  obtain ⟨xs, hxs⟩ := args_back S.fit S.reach hB hI hx
  have e := swap_other S.fit S.reach hB hI hxs (.inr hop)
  rw [e] at hop hx hres hr
  exact h b j σ B I n x y t r d rfl hB hI hop hx hres hr hd

theorem exact_old (S : Spot M X fn bs fs cs js qs σ₀ b j σ) {s : St}
    (h : Exact (New M fs fn body bs cs js qs) (.run b j σ) s) : Exact ⟨M, fn, bs⟩ (.run b j σ) s := by
  intro b' i' σ' B I n x y t r d e hB hI hop hx hres hr hd
  cases e
  have e := swap_other S.fit S.reach hB hI hx (.inl hop)
  have hI' := new_inst (M := M) (bs := bs) (cs := cs) (js := js) (qs := qs) (b := b) hI
  rw [e] at hI'
  exact h b j σ _ I n x y t r d rfl (new_get hB) hI' hop hx hres hr hd

theorem xstep_iff (S : Spot M X fn bs fs cs js qs σ₀ b j σ) (hnc : ∀ k g ys, ¬ CallAt ⟨M, fn, bs⟩ ⟨k, b, j, σ⟩ g ys)
    {s : St} : XStep ⟨M, fn, bs⟩ noCall (.run b j σ) s ↔ XStep (New M fs fn body bs cs js qs) noCall (.run b j σ) s :=
  ⟨fun h => ⟨step_new S hnc h.1, exact_new S h.2⟩, fun h => ⟨step_old S hnc h.1, exact_old S h.2⟩⟩

theorem callAt_new (S : Spot M X fn bs fs cs js qs σ₀ b j σ) {k k' g : Nat} {ys : List Val}
    (h : CallAt ⟨M, fn, bs⟩ ⟨k, b, j, σ⟩ g ys) :
    ∃ g', CallAt (New M fs fn body bs cs js qs) ⟨k', b, j, σ⟩ g' ys ∧ Sends M X g g' ys := by
  obtain ⟨B, I, xs, hB, hI, hx, hs⟩ := h
  obtain ⟨xs', hx', hm⟩ := inst_match (body := body) S.table S.fit S.reach S.named hB hI (S.closedAt hB hI) hx
  rcases hm with ⟨hn, _⟩ | ⟨g₁, g', ys₁, e, e', hsend⟩
  · exact absurd hs (hn g ys)
  · rw [show instSem M fn I xs = .call g ys from hs] at e; cases e
    exact ⟨g', ⟨_, _, xs', new_get hB, new_inst hI, hx', e'⟩, hsend⟩

theorem callAt_old (S : Spot M X fn bs fs cs js qs σ₀ b j σ) {k k' g' : Nat} {ys : List Val}
    (h : CallAt (New M fs fn body bs cs js qs) ⟨k', b, j, σ⟩ g' ys) :
    ∃ g, CallAt ⟨M, fn, bs⟩ ⟨k, b, j, σ⟩ g ys ∧ Sends M X g g' ys := by
  obtain ⟨B', I', xs', hB', hI', hx', hs⟩ := h
  obtain ⟨B, hB, rfl⟩ := new_back hB'
  obtain ⟨I, hI, rfl⟩ := new_inst_back hI'
  obtain ⟨xs, hx, hm⟩ := inst_match_back (body := body) S.table S.fit S.reach S.named hB hI (S.closedAt hB hI) hx'
  have hs' : instSem { M with fns := fs } { fn with body := body } (swapInst M.fns.length bs cs qs b j I) xs' = .call g' ys := hs
  rcases hm with ⟨hn, e⟩ | ⟨g, g₁, ys₁, e, e', hsend⟩
  · rw [e] at hs'; exact absurd hs' (hn g' ys)
  · rw [hs'] at e'; cases e'
    exact ⟨g, ⟨B, I, xs, hB, hI, hx, e⟩, hsend⟩

theorem resume_iff {f f' : Frame} {g₁ : Nat} {v : Option Val} (hb : f'.blk = f.blk) (hi : f'.ix = f.ix) (he : f'.env = f.env)
    (hfn : f'.fn = g₁) :
    (∀ f₂, Resume ⟨M, fn, bs⟩ f v f₂ → Resume (New M fs fn body bs cs js qs) f' v { f₂ with fn := g₁ }) ∧
    (∀ f₂', Resume (New M fs fn body bs cs js qs) f' v f₂' →
      ∃ f₂, Resume ⟨M, fn, bs⟩ f v f₂ ∧ f₂' = { f₂ with fn := g₁ }) := by
  obtain ⟨g, b, i, σ⟩ := f
  obtain ⟨g', b', i', σ'⟩ := f'
  cases hb; cases hi; cases he; cases hfn
  constructor
  · intro f₂ h
    obtain ⟨B, I, hB, hI, hm⟩ := h
    refine ⟨_, _, new_get hB, new_inst hI, ?_⟩
    rw [swapInst_res]
    cases hr : I.res with
    | none => rw [hr] at hm; simp only at hm ⊢; subst hm; rfl
    | some r =>
      rw [hr] at hm
      simp only at hm ⊢
      obtain ⟨x, hx, hb, rfl⟩ := hm
      exact ⟨x, hx, copy_bindOk.mpr hb, rfl⟩
  · intro f₂' h
    obtain ⟨B', I', hB', hI', hm⟩ := h
    obtain ⟨B, hB, rfl⟩ := new_back hB'
    obtain ⟨I, hI, rfl⟩ := new_inst_back hI'
    rw [swapInst_res] at hm
    cases hr : I.res with
    | none =>
      rw [hr] at hm
      simp only at hm
      subst hm
      exact ⟨⟨g, b, i + 1, σ⟩, ⟨B, I, hB, hI, by rw [hr]⟩, rfl⟩
    | some r =>
      rw [hr] at hm
      simp only at hm
      obtain ⟨x, hx, hb, rfl⟩ := hm
      exact ⟨⟨g, b, i + 1, upd σ r (some (seen x))⟩, ⟨B, I, hB, hI, by rw [hr]; exact ⟨x, hx, copy_bindOk.mp hb, rfl⟩⟩, rfl⟩

theorem init_new {args : List Val} : Init ⟨M, fn, bs⟩ args σ₀ ↔ Init (New M fs fn body bs cs js qs) args σ₀ := by
  constructor
  · intro ⟨B, hB, hp, hf, he⟩
    refine ⟨_, new_get hB, ?_, ?_, ?_⟩ <;> rw [swapBlock_params]
    · exact copy_paramsOk.mpr hp
    · intro i p x h1 h2; exact copy_frozen.mpr (hf i p x h1 h2)
    · exact he
  · intro ⟨B', hB', hp, hf, he⟩
    obtain ⟨B, hB, rfl⟩ := new_back hB'
    rw [swapBlock_params] at hp hf he
    exact ⟨B, hB, copy_paramsOk.mp hp, fun i p x h1 h2 => copy_frozen.mp (hf i p x h1 h2), he⟩

end

end Calls
