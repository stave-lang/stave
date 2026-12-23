import Joined.Needs

open Checked Model Calls Linear

namespace Joined

section
variable {M : Module} {fs : List Fn} {fn : Fn} {body : Option (List Block)} {bs : List Block} {C : CallRel}

theorem copy_sem (hk : ∀ g : Nat, (fs[g]?).map (·.known) = (M.fns[g]?).map (·.known)) (I : Inst) (xs : List Val) :
    instSem { M with fns := fs } { fn with body := body } I xs = instSem M fn I xs := by
  by_cases hop : I.op = .call
  · by_cases hx : ∃ g ys, xs = .fn g :: ys
    · obtain ⟨g, ys, rfl⟩ := hx
      rw [instSem_call_fn hop, instSem_call_fn hop]
      have := hk g
      show (match fs[g]? with | some gf => _ | none => _) = _
      cases h1 : fs[g]? <;> cases h2 : M.fns[g]? <;> rw [h1, h2] at this <;> simp at this ⊢
      rw [this]
    · rw [instSem_call_other hop (fun g ys e => hx ⟨g, ys, e⟩), instSem_call_other hop (fun g ys e => hx ⟨g, ys, e⟩)]
  · exact copy_instSem hop

theorem copy_jump {σ : Env} {t : Nat} {as : List Opnd} {s : St} (h : Jump ⟨M, fn, bs⟩ σ t as s) :
    Jump (copyOf M fs fn body bs) σ t as s := by
  obtain ⟨B, xs, hB, hx, hp, e⟩ := h
  exact ⟨B, xs, hB, copy_jumpArgs.trans hx, hp, e⟩

theorem copy_step (hk : ∀ g : Nat, (fs[g]?).map (·.known) = (M.fns[g]?).map (·.known)) {s s' : St}
    (h : XStep ⟨M, fn, bs⟩ C s s') : XStep (copyOf M fs fn body bs) C s s' := by
  refine ⟨?_, h.2⟩
  cases h.1 with
  | inst hB hI hx his => exact .inst hB hI hx (istep_carry (P := ⟨M, fn, bs⟩) (P' := copyOf M fs fn body bs) (copy_sem hk _ _) rfl
      (fun _ _ h => copy_bindOk.mpr h) his)
  | br hB ht hj => exact .br hB ht (copy_jump hj)
  | cbrT hB ht hc hj => exact .cbrT hB ht hc (copy_jump hj)
  | cbrF hB ht hc hj => exact .cbrF hB ht hc (copy_jump hj)
  | sw hB ht hm hj => exact .sw hB ht hm (copy_jump hj)
  | ret hB ht hv => exact .ret hB ht (by rw [copy_evalRet]; exact hv)

theorem copy_steps (hk : ∀ g : Nat, (fs[g]?).map (·.known) = (M.fns[g]?).map (·.known)) {s s' : St} :
    XStep ⟨M, fn, bs⟩ C s s' ↔ XStep (copyOf M fs fn body bs) C s s' :=
  ⟨copy_step hk, fun h => copy_step (M := { M with fns := fs }) (fs := M.fns) (fn := { fn with body := body }) (body := fn.body)
    (fun g => (hk g).symm) h⟩

theorem copy_callAt (hk : ∀ g : Nat, (fs[g]?).map (·.known) = (M.fns[g]?).map (·.known)) {f : Frame} {g : Nat} {ys : List Val} :
    CallAt ⟨M, fn, bs⟩ f g ys ↔ CallAt (copyOf M fs fn body bs) f g ys := by
  constructor
  · rintro ⟨B, I, xs, hB, hI, hx, hs⟩; exact ⟨B, I, xs, hB, hI, hx, (copy_sem hk _ _).trans hs⟩
  · rintro ⟨B, I, xs, hB, hI, hx, hs⟩; exact ⟨B, I, xs, hB, hI, hx, (copy_sem hk _ _).symm.trans hs⟩

end

section
variable {P : Prog} {C : CallRel} {σ₀ : Env} {Q F J N : List Nat}

theorem lstep_full {s s' : St} : LStep .full P C s s' ↔ XStep P C s s' := ⟨fun h => ⟨h.1.1, h.2 rfl⟩, lstep_of⟩

theorem lighter_calls {I : Inst} (h : I.op = .call ∨ I.op = .other CALL_IND) : lighter I = I := by
  unfold lighter
  rcases h with h | h <;> simp [h, MUL, CALL_IND]

theorem lighter_back {I : Inst} (h : (lighter I).op = .call ∨ (lighter I).op = .other CALL_IND) : lighter I = I := by
  unfold lighter at h ⊢
  repeat' split at h
  · simp [ADD_WRAP, CALL_IND] at h
  · simp [SUB_WRAP, CALL_IND] at h
  · simp [MUL_WRAP, CALL_IND] at h
  · rename_i h1 h2 h3; simp [h1, h2, h3]

theorem light_back {b j : Nat} {I : Inst}
    (h : (lightInst P.bs Q F b j I).op = .call ∨ (lightInst P.bs Q F b j I).op = .other CALL_IND) :
    lightInst P.bs Q F b j I = I := by
  unfold lightInst at h ⊢
  by_cases hq : delSite P.bs Q b j = true
  · rw [iteT hq] at h; simp [nopOf] at h
  · rw [iteF hq] at h ⊢
    by_cases hf : delSite P.bs F b j = true
    · rw [iteT hf] at h ⊢; exact lighter_back h
    · rw [iteF hf]

theorem light_keeps (hR : ∀ q ∈ Q, QuietAt .full P C σ₀ q) {b j : Nat} {σ : Env} (hr : XReach P C σ₀ (.run b j σ))
    {B : Block} {I : Inst} (hB : P.bs[b]? = some B) (hI : B.insts[j]? = some I) {xs : List Val}
    (hx : evalArgs P.fn σ I.args = some xs) (h : I.op = .call ∨ I.op = .other CALL_IND)
    (hs : instSem P.M P.fn I xs ≠ .unit) : lightInst P.bs Q F b j I = I := by
  unfold lightInst
  by_cases hq : delSite P.bs Q b j = true
  · obtain ⟨q, hq, hf⟩ := delSite_flat hB hI hq
    exact absurd (hR q hq b j I σ xs hf (lreach_of hr) hx) hs
  · rw [iteF hq, lighter_calls h]
    split <;> rfl

theorem light_callAt (hR : ∀ q ∈ Q, QuietAt .full P C σ₀ q) {f : Frame} (hr : XReach P C σ₀ (.run f.blk f.ix f.env))
    {g : Nat} {ys : List Val} : CallAt P f g ys ↔ CallAt (lightP P Q F J N) f g ys := by
  constructor
  · rintro ⟨B, I, xs, hB, hI, hx, hs⟩
    have e := light_keeps (F := F) hR hr hB hI hx (.inl (instSem_call_inv hs).1) (by rw [hs]; intro h; cases h)
    exact ⟨lightBlock P.bs Q F J N f.blk B, I, xs, by rw [light_get, hB]; rfl, by rw [light_insts, hI, Option.map_some, e], hx, hs⟩
  · rintro ⟨B', I', xs, hB', hI', hx, hs⟩
    rw [light_get] at hB'
    obtain ⟨B, hB, rfl⟩ := Option.map_eq_some_iff.mp hB'
    rw [light_insts] at hI'
    obtain ⟨I, hI, rfl⟩ := Option.map_eq_some_iff.mp hI'
    have e := light_back (.inl (instSem_call_inv hs).1)
    rw [e] at hx hs
    exact ⟨B, I, xs, hB, hI, hx, hs⟩

theorem light_valueCallAt (hR : ∀ q ∈ Q, QuietAt .full P C σ₀ q) {f : Frame} (hr : XReach P C σ₀ (.run f.blk f.ix f.env))
    {g : Nat} {ys : List Val} : ValueCallAt P f g ys ↔ ValueCallAt (lightP P Q F J N) f g ys := by
  constructor
  · rintro ⟨B, I, zs, hB, hI, hop, hx, hs⟩
    have e := light_keeps (F := F) hR hr hB hI hx (.inr hop) (by rw [instSem_other hop]; intro h; cases h)
    exact ⟨lightBlock P.bs Q F J N f.blk B, I, zs, by rw [light_get, hB]; rfl, by rw [light_insts, hI, Option.map_some, e], hop, hx, hs⟩
  · rintro ⟨B', I', zs, hB', hI', hop, hx, hs⟩
    rw [light_get] at hB'
    obtain ⟨B, hB, rfl⟩ := Option.map_eq_some_iff.mp hB'
    rw [light_insts] at hI'
    obtain ⟨I, hI, rfl⟩ := Option.map_eq_some_iff.mp hI'
    have e := light_back (.inr hop)
    rw [e] at hx hop
    exact ⟨B, I, zs, hB, hI, hop, hx, hs⟩

theorem lightInst_res {b j : Nat} {I : Inst} : (lightInst P.bs Q F b j I).res = I.res := by
  unfold lightInst
  split
  · rfl
  · split
    · exact (lighter_same I).2
    · rfl

theorem light_resume {f f₂ : Frame} {v : Option Val} : Resume P f v f₂ ↔ Resume (lightP P Q F J N) f v f₂ := by
  constructor
  · rintro ⟨B, I, hB, hI, hm⟩
    refine ⟨lightBlock P.bs Q F J N f.blk B, lightInst P.bs Q F f.blk f.ix I, by rw [light_get, hB]; rfl,
      by rw [light_insts, hI]; rfl, ?_⟩
    rw [lightInst_res]
    exact hm
  · rintro ⟨B', I', hB', hI', hm⟩
    rw [light_get] at hB'
    obtain ⟨B, hB, rfl⟩ := Option.map_eq_some_iff.mp hB'
    rw [light_insts] at hI'
    obtain ⟨I, hI, rfl⟩ := Option.map_eq_some_iff.mp hI'
    rw [lightInst_res] at hm
    exact ⟨B, I, hB, hI, hm⟩

theorem light_init {args : List Val} {σ : Env} : Init P args σ ↔ Init (lightP P Q F J N) args σ := by
  constructor
  · rintro ⟨B, hB, h1, h2, h3⟩
    exact ⟨lightBlock P.bs Q F J N 0 B, by rw [light_get, hB]; rfl, h1, h2, h3⟩
  · rintro ⟨B', hB', h1, h2, h3⟩
    rw [light_get] at hB'
    obtain ⟨B, hB, rfl⟩ := Option.map_eq_some_iff.mp hB'
    exact ⟨B, hB, h1, h2, h3⟩

theorem to_noCall {b j k : Nat} {σ : Env} {s : St} (hn : ∀ g ys, ¬ CallAt P ⟨k, b, j, σ⟩ g ys) (h : XStep P C (.run b j σ) s) :
    XStep P noCall (.run b j σ) s := by
  refine ⟨?_, h.2⟩
  cases h.1 with
  | inst hB hI hx his =>
    refine .inst hB hI hx ?_
    cases his with
    | val h1 h2 h3 => exact .val h1 h2 h3
    | unit h1 h2 => exact .unit h1 h2
    | trap h1 => exact .trap h1
    | anyVal h1 h2 h3 => exact .anyVal h1 h2 h3
    | anyUnit h1 h2 => exact .anyUnit h1 h2
    | anyTrap h1 => exact .anyTrap h1
    | callVal h1 _ _ _ => exact absurd ⟨_, _, _, hB, hI, hx, h1⟩ (hn _ _)
    | callUnit h1 _ _ => exact absurd ⟨_, _, _, hB, hI, hx, h1⟩ (hn _ _)
    | callTrap h1 => exact .callTrap h1
  | br hB ht hj => exact .br hB ht hj
  | cbrT hB ht hc hj => exact .cbrT hB ht hc hj
  | cbrF hB ht hc hj => exact .cbrF hB ht hc hj
  | sw hB ht hm hj => exact .sw hB ht hm hj
  | ret hB ht hv => exact .ret hB ht hv

theorem light_xstep (hR : Removable P C σ₀ Q F J N) {f : Frame} (hr : XReach P C σ₀ (.run f.blk f.ix f.env))
    (hn : ∀ g ys, ¬ CallAt P f g ys) {s : St} :
    XStep P noCall (.run f.blk f.ix f.env) s ↔ XStep (lightP P Q F J N) noCall (.run f.blk f.ix f.env) s := by
  have h := light_step hR (s' := s) (lreach_of hr)
  rw [lstep_full, lstep_full] at h
  constructor
  · exact fun hs => to_noCall (k := f.fn) (fun g ys hc => hn g ys ((light_callAt hR.quiet hr).mpr hc)) (h.mp (xstep_of_noCall hs))
  · exact fun hs => to_noCall (k := f.fn) hn (h.mpr (xstep_of_noCall hs))

end

structure Alike (M N : Module) (f : Frame) : Prop where
  both : ∃ P P', progAt M f.fn = some P ∧ progAt N f.fn = some P' ∧ (∀ g ys, CallAt P f g ys ↔ CallAt P' f g ys) ∧
    (∀ g ys, ValueCallAt P f g ys ↔ ValueCallAt P' f g ys) ∧ (∀ v f₂, Resume P f v f₂ ↔ Resume P' f v f₂) ∧
    ((∀ g ys, ¬ CallAt P f g ys) → ∀ s, XStep P noCall (.run f.blk f.ix f.env) s ↔ XStep P' noCall (.run f.blk f.ix f.env) s)

structure Doors (M N : Module) : Prop where
  enter : ∀ g ys f, Enter M g ys f ↔ Enter N g ys f
  none : ∀ g, progAt M g = none ↔ progAt N g = none

def AlikeTop (M N : Module) : Conf → Prop
  | .run f _ => Alike M N f
  | .ret _ (f :: _) => Alike M N f
  | _ => True

theorem Alike.symm {M N : Module} {f : Frame} (h : Alike M N f) : Alike N M f := by
  obtain ⟨P, P', h1, h2, h3, h4, h5, h6⟩ := h.both
  exact ⟨P', P, h2, h1, fun g ys => (h3 g ys).symm, fun g ys => (h4 g ys).symm, fun v f₂ => (h5 v f₂).symm,
    fun hn s => (h6 (fun g ys hc => hn g ys ((h3 g ys).mp hc)) s).symm⟩

theorem Doors.symm {M N : Module} (h : Doors M N) : Doors N M :=
  ⟨fun g ys f => (h.enter g ys f).symm, fun g => (h.none g).symm⟩

theorem AlikeTop.symm {M N : Module} {c : Conf} (h : AlikeTop M N c) : AlikeTop N M c := by
  cases c with
  | run f fs => exact Alike.symm h
  | ret v fs => cases fs with
    | nil => trivial
    | cons f fs => exact Alike.symm h
  | trap k => trivial

theorem go_alike {M N : Module} {F : Foreign} (hd : Doors M N) {c : Conf} (ha : AlikeTop M N c) {e : Option Event} {d : Conf}
    (h : Go M F c e d) : Go N F c e d := by
  cases h with
  | plain hv hm =>
    cases hm with
    | @inner Q f fs s hQ hn hx =>
      obtain ⟨P, P', h1, h2, h3, h4, h5, h6⟩ := ha.both
      rw [h1] at hQ; cases hQ
      refine .plain (fun f' fs' R g ys e hR hc => ?_) (.inner h2 (fun g ys hc => hn g ys ((h3 g ys).mpr hc)) ((h6 hn s).mp hx))
      cases e; rw [h2] at hR; cases hR
      exact hv f fs Q g ys rfl h1 ((h4 g ys).mpr hc)
    | @enter Q f fs g ys f' hQ hc he =>
      obtain ⟨P, P', h1, h2, h3, h4, h5, h6⟩ := ha.both
      rw [h1] at hQ; cases hQ
      refine .plain (fun f' fs' R g ys e hR hc => ?_) (.enter h2 ((h3 g ys).mp hc) ((hd.enter _ _ _).mp he))
      cases e; rw [h2] at hR; cases hR
      exact hv f fs Q g ys rfl h1 ((h4 g ys).mpr hc)
    | @foreign Q f fs g ys v f' hQ hc hnone hans hr =>
      obtain ⟨P, P', h1, h2, h3, h4, h5, h6⟩ := ha.both
      rw [h1] at hQ; cases hQ
      refine .plain (fun f' fs' R g ys e hR hc => ?_) (.foreign h2 ((h3 g ys).mp hc) ((hd.none g).mp hnone) hans ((h5 v f').mp hr))
      cases e; rw [h2] at hR; cases hR
      exact hv f fs Q g ys rfl h1 ((h4 g ys).mpr hc)
    | @foreignTrap Q f fs g ys k hQ hc hnone hans =>
      obtain ⟨P, P', h1, h2, h3, h4, h5, h6⟩ := ha.both
      rw [h1] at hQ; cases hQ
      refine .plain (fun f' fs' R g ys e hR hc => ?_) (.foreignTrap h2 ((h3 g ys).mp hc) ((hd.none g).mp hnone) hans)
      cases e; rw [h2] at hR; cases hR
      exact hv f fs Q g ys rfl h1 ((h4 g ys).mpr hc)
    | @back Q f fs v f' hQ hr =>
      obtain ⟨P, P', h1, h2, h3, h4, h5, h6⟩ := ha.both
      rw [h1] at hQ; cases hQ
      exact .plain (fun f' fs' R g ys e hR hc => by cases e) (.back h2 ((h5 v f').mp hr))
  | @enter Q f fs g ys f' hQ hc he =>
    obtain ⟨P, P', h1, h2, h3, h4, h5, h6⟩ := ha.both
    rw [h1] at hQ; cases hQ
    exact .enter h2 ((h4 g ys).mp hc) ((hd.enter _ _ _).mp he)
  | @foreign Q f fs g ys v f' hQ hc hnone hans hr =>
    obtain ⟨P, P', h1, h2, h3, h4, h5, h6⟩ := ha.both
    rw [h1] at hQ; cases hQ
    exact .foreign h2 ((h4 g ys).mp hc) ((hd.none g).mp hnone) hans ((h5 v f').mp hr)
  | @foreignTrap Q f fs g ys k hQ hc hnone hans =>
    obtain ⟨P, P', h1, h2, h3, h4, h5, h6⟩ := ha.both
    rw [h1] at hQ; cases hQ
    exact .foreignTrap h2 ((h4 g ys).mp hc) ((hd.none g).mp hnone) hans

def certAt (book : Nat → Option (Prog × Cert)) (g : Nat) : Cert :=
  match book g with
  | some e => e.2
  | none => { blocks := [], edges := [] }

def stripped (M : Module) (book : Nat → Option (Prog × Cert)) : Module :=
  { M with fns := M.fns.mapIdx (fun g fn =>
      { fn with body := fn.body.map (fun bs => ((certAt book g).strip ⟨M, fn, bs⟩).bs) }) }

def thin (M : Module) (book : Nat → Option (Prog × Cert)) (g : Nat) (fn : Fn) (bs : List Block) : Prog :=
  copyOf M (stripped M book).fns fn (some ((certAt book g).strip ⟨M, fn, bs⟩).bs) ((certAt book g).strip ⟨M, fn, bs⟩).bs

section
variable {M : Module} {book : Nat → Option (Prog × Cert)}

theorem strip_known (g : Nat) : ((stripped M book).fns[g]?).map (·.known) = (M.fns[g]?).map (·.known) := by
  simp only [stripped, List.getElem?_mapIdx, Option.map_map]
  cases M.fns[g]? <;> rfl

theorem strip_prog {g : Nat} {fn : Fn} {bs : List Block} (hf : M.fns[g]? = some fn) (hb : fn.body = some bs) :
    progAt (stripped M book) g = some (thin M book g fn bs) := by
  simp only [progAt, stripped, List.getElem?_mapIdx, hf, Option.map_some, Option.bind_some, hb]
  rfl

theorem strip_none (g : Nat) : progAt M g = none ↔ progAt (stripped M book) g = none := by
  cases hf : M.fns[g]? with
  | none => simp [progAt, stripped, List.getElem?_mapIdx, hf]
  | some fn => cases hb : fn.body <;> simp [progAt, stripped, List.getElem?_mapIdx, hf, hb]

theorem strip_init {g : Nat} {fn : Fn} {bs : List Block} {args : List Val} {σ : Env} :
    Init ⟨M, fn, bs⟩ args σ ↔ Init (thin M book g fn bs) args σ :=
  (light_init (P := ⟨M, fn, bs⟩)).trans Iff.rfl

theorem strip_doors : Doors M (stripped M book) := by
  refine ⟨fun g ys f => ?_, strip_none⟩
  constructor
  · rintro ⟨P, args, hP, h1, h2, h3⟩
    obtain ⟨fn, bs, hf, hb, rfl⟩ := progAt_some hP
    exact ⟨_, args, strip_prog hf hb, h1, strip_init.mp h2, h3⟩
  · rintro ⟨P', args, hP', h1, h2, h3⟩
    cases hP : progAt M g with
    | none => rw [(strip_none g).mp hP] at hP'; cases hP'
    | some P =>
      obtain ⟨fn, bs, hf, hb, rfl⟩ := progAt_some hP
      rw [strip_prog hf hb] at hP'; cases hP'
      exact ⟨_, args, hP, h1, strip_init.mpr h2, h3⟩

theorem frame_alike (h : ∀ g P, progAt M g = some P → Cleared book .full g P) {f : Frame} {args : List Val}
    (hk : Holds M (pactsOf book) f args) : Alike M (stripped M book) f := by
  obtain ⟨P, σ₀, hP, h₀, hpre, hr⟩ := hk
  obtain ⟨c, hb, hacc, _, _⟩ := h _ _ hP
  rw [pactsOf_some hb] at hpre
  have hA := book_agreed book
  have hrows := (pre_rows (accepted hacc) h₀).mp hpre
  have hR : Removable P (Keeps (pactsOf book)) σ₀ (c.checks.map (·.inst)) (c.fits.map (·.inst)) (c.jumps.map (·.1))
      (c.never.map (·.1)) := {
    quiet := fun q hq => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
      exact checks_pass hA.promised hacc h₀ hrows k hk
    fits := fun q hq b j I σ xs hf hr hx => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
      exact fits_value hA.promised hacc h₀ hrows hk hf hr hx
    jumps := jumps_fixed hA.promised hacc h₀ hrows
    never := never_fixed hA.promised hacc h₀ hrows }
  obtain ⟨fn, bs, hf, hbody, rfl⟩ := progAt_some hP
  have hc : certAt book f.fn = c := by unfold certAt; rw [hb]
  have hP' := strip_prog (book := book) hf hbody
  refine ⟨_, _, hP, hP', ?_, ?_, ?_, ?_⟩
  · intro g ys
    have := light_callAt (F := c.fits.map (·.inst)) (J := c.jumps.map (·.1)) (N := c.never.map (·.1)) hR.quiet hr (g := g) (ys := ys)
    rw [this]
    unfold thin
    rw [hc]
    exact copy_callAt strip_known
  · intro g ys
    rw [light_valueCallAt (F := c.fits.map (·.inst)) (J := c.jumps.map (·.1)) (N := c.never.map (·.1)) hR.quiet hr]
    unfold thin
    rw [hc]
    exact Iff.rfl
  · intro v f₂
    rw [light_resume (Q := c.checks.map (·.inst)) (F := c.fits.map (·.inst)) (J := c.jumps.map (·.1)) (N := c.never.map (·.1))]
    unfold thin
    rw [hc]
    exact Iff.rfl
  · intro hn s
    rw [light_xstep hR hr hn]
    unfold thin
    rw [hc]
    exact copy_steps strip_known

theorem conf_alike (h : ∀ g P, progAt M g = some P → Cleared book .full g P) {c : Conf} (hk : Keeping M (pactsOf book) c) :
    AlikeTop M (stripped M book) c := by
  cases c with
  | run f fs => obtain ⟨args, hf, _⟩ := hk; exact frame_alike h hf
  | ret v fs =>
    cases fs with
    | nil => trivial
    | cons f fs => obtain ⟨_, _, _, _, args, _, _, _, _, hf, _⟩ := hk; exact frame_alike h hf
  | trap k => trivial

theorem strip_steps (h : ∀ g P, progAt M g = some P → Cleared book .full g P) {c : Conf} (hk : Keeping M (pactsOf book) c)
    {n : Nat} {F : Foreign} {e : Option Event} {d : Conf} : GStep n M F c e d ↔ GStep n (stripped M book) F c e d := by
  have ha := conf_alike h hk
  exact ⟨fun hs => ⟨go_alike strip_doors ha hs.1, hs.2⟩, fun hs => ⟨go_alike strip_doors.symm ha.symm hs.1, hs.2⟩⟩

theorem strip_runs {n : Nat} (h : ∀ g P, progAt M g = some P → Cleared book .full g P) {F : Foreign}
    (hF : ForeignKeeps M (pactsOf book) F) {g : Nat} {ys : List Val} {f₀ : Frame} (h₀ : Enter M g ys f₀)
    (hpre : (pactsOf book g).pre (ys.map seen)) (hn : NamedConf n (.run f₀ [])) (tr : List Event) (c : Conf) :
    Runs (GStep n M F) (.run f₀ []) tr c ↔ Runs (GStep n (stripped M book) F) (.run f₀ []) tr c := by
  constructor
  · intro hr
    induction hr with
    | init => exact .init
    | step hr hs ih => exact .step ih ((strip_steps h (vetted_rules_hold_everywhere (book_vetted h) hF h₀ hpre hn hr)).mp hs)
  · intro hr
    induction hr with
    | init => exact .init
    | step _ hs ih => exact .step ih ((strip_steps h (vetted_rules_hold_everywhere (book_vetted h) hF h₀ hpre hn ih)).mpr hs)

end

end Joined
