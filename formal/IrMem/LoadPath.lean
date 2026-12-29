import IrMem.LoadBoth
import IrMem.LoadKnit
import IrMem.LoadNotes
set_option autoImplicit false

namespace Ir.Opt.Load

open Tab Duo Arms

structure Site where
  place : Ir.Place
  facts : List Know := []
deriving Repr

def boolSame (T : Types) (tab : Tab) (t : Ty) (w v : Tm) : Bool :=
  w.same v || match v with | .bool b => T.key t == .bool && tab.truthOf w == some b | _ => false

theorem load_bool {T : Types} {t : Ty} (h : T.key t = .bool) (r : Raw) : ∃ b, T.load t r = .bool b := by
  unfold Types.load Types.depth Types.decode
  simp only [h]
  exact ⟨_, rfl⟩

theorem boolSame_spec {F : Fixed} {T : Tables} {tab : Tab} {t : Ty} {w v : Tm} {φ : Nat → Val} {m : Mem} {a : Word} (ht : Fit F T tab φ)
    (h : boolSame T.types tab t w v = true) (r : Reads T.types m a t (w.eval F T φ)) : w.eval F T φ = v.eval F T φ := by
  unfold boolSame at h
  rcases Bool.or_eq_true .. |>.mp h with h | h
  · rw [Tm.same_eq h]
  · split at h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨_, raw, _, e⟩ := r
      obtain ⟨c, hc⟩ := load_bool h.1 raw
      have k := truthOf_spec ht h.2
      rw [← e, hc] at k ⊢
      exact congrArg Val.bool k
    · cases h

def holds (T : Types) (tab : Tab) (rs : List Know) (σ : Nat → Tm) (n : Nat) (k : Know) : Bool :=
  k.place.upto n && match k.val with
    | none => covers T rs (k.place.sub σ) k.ty
    | some v => v.upto n && rs.any fun q => q.ty == k.ty && q.place.same (k.place.sub σ) && match q.val with | some w => boolSame T tab k.ty w (v.sub σ) | none => false

def fits (rs : Aid) (T : Tables) (d : Site) (x : Sit) : Bool :=
  let σ := guess rs T d.place x
  nodesStand rs T (Arms.image σ) x.tab d.place.nodes && d.place.rest x (Arms.image σ) && d.facts.all (holds T.types x.tab x.facts (Arms.image σ) d.place.nodes.size)

def Site.Shows (K : Duo) (d : Site) (φ : Nat → Val) (f : Frame) (fs : List Frame) (g : Frame) (m : Mem) : Prop :=
  d.place.Shows K φ f fs g ∧ Knows K d.facts d.place.nodes.size φ m

variable {J : Court} {K : Duo} {x : Sit} {n m : Mem} {φ : Nat → Val} {f g : Frame} {fs : List Frame} {ps : Array Site}

theorem fits_shows {rs : Aid} (E : rs.Good K.W.toFixed K.A.tab) {d : Site} (h : fits rs K.A.tab d x = true) (s : Ir.Shows K x.toCfg φ f fs g)
    (kn : Knows K x.facts x.tab.size φ m) (hm : x.facts = [] ∨ m.Ok) : ∃ ψ, d.Shows K ψ f fs g m := by
  unfold fits at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨_, Place.rest_shows (nodesStand_ok E s.fit h1) h2 s, fun k hk => ?_⟩
  have := List.all_eq_true.mp h3 k hk
  obtain ⟨p, t, w⟩ := k
  simp only [holds, Bool.and_eq_true] at this
  obtain ⟨u1, u2⟩ := this
  cases w with
  | none =>
    refine ⟨u1, ?_, fun v e => by cases e⟩
    unfold Room
    dsimp only at u2 ⊢
    rw [← Tm.sub_eval]
    rcases hm with hm | hm
    · rw [hm] at u2; cases u2
    · exact covers_spec hm kn u2
  | some v =>
    dsimp only at u2
    rw [Bool.and_eq_true] at u2
    obtain ⟨u2, u3⟩ := u2
    obtain ⟨q, hq, h4⟩ := List.any_eq_true.mp u3
    simp only [Bool.and_eq_true, beq_iff_eq] at h4
    obtain ⟨⟨e1, e2⟩, e3⟩ := h4
    split at e3
    · rename_i w hw
      obtain ⟨_, _, r⟩ := kn q hq
      have r := (r w hw).2
      rw [Tm.same_eq e2, e1] at r
      rw [boolSame_spec s.fit e3 r] at r
      rw [Tm.sub_eval, Tm.sub_eval] at r
      have r' := r
      refine ⟨u1, r'.1, fun z e => ?_⟩
      cases e
      exact ⟨u2, r'⟩
    · cases e3

def oneTop (J : Court) (x : Sit) : Option Sit :=
  match x.top.code with
  | some (.inl a) => if a.op = .load then (match loadTop J.rules J.depth J.A.tab x a with | some y => some y | none => loadKnit J.A.tab x a) else (Arms.oneTop J x.toCfg).map (⟨·, x.facts⟩)
  | _ => (Arms.oneTop J x.toCfg).map (⟨·, x.facts⟩)

def oneOutRaw (J : Court) (x : Sit) : Option Sit :=
  match x.out.code with
  | some (.inl a) => if a.op = .load then loadOut J.A.tab (peek J.A.tab x) a else (Arms.oneOut J x.toCfg).map (⟨·, x.facts⟩)
  | _ => (Arms.oneOut J x.toCfg).map (⟨·, x.facts⟩)

def oneOut (J : Court) (x : Sit) : Option Sit :=
  match x.out.code with
  | some (.inl a) => if a.op = .load then (oneOutRaw J x).map (bloom J.rules J.depth J.A.tab) else oneOutRaw J x
  | _ => oneOutRaw J x

def twoBoth (J : Court) (x : Sit) : Option Sit :=
  match x.top.code, x.out.code with
  | some (.inl a), some (.inl b) => if a.op.pure then light J x a b else (heavy J (rends J.rules J.depth J.A.tab x a) a b).map (bloom J.rules J.depth J.A.tab)
  | _, _ => none

def oneDrop (J : Court) (x : Sit) : Option Sit := match x.top.code with | some (.inl a) => (dropF J.A.tab x a).map (bloom J.rules J.depth J.A.tab) | _ => none

def run (J : Court) (ps : Array Site) : Script → Sit → Bool → Bool → Bool
  | .top s, x, _, o => match oneTop J x with | some y => run J ps s y true o | none => false
  | .out s, x, i, _ => match oneOut J x with | some y => run J ps s y i true | none => false
  | .both s, x, _, _ => match twoBoth J x with | some y => run J ps s y true true | none => false
  | .drop s, x, _, o => match oneDrop J x with | some y => run J ps s y true o | none => false
  | .forkTop s t, x, i, o => match splitTop J x.toCfg with | some [y, z] => run J ps s ⟨y, x.facts⟩ i o && run J ps t ⟨z, x.facts⟩ i o | _ => false
  | .forkOut s t, x, i, o => match splitOut J x.toCfg with | some [y, z] => run J ps s ⟨y, x.facts⟩ i o && run J ps t ⟨z, x.facts⟩ i o | _ => false
  | .split j s t, x, i, o => match teach J x.toCfg j with | some (y, z) => run J ps s ⟨y, x.facts⟩ i o && run J ps t ⟨z, x.facts⟩ i o | none => false
  | .case j z s t, x, i, o => decide (j < x.tab.size) && run J ps s { x with tab := x.tab.test j z true } i o &&
      run J ps t { x with tab := x.tab.test j z false } i o
  | .call k, x, _, _ => match twoCall J x.toCfg, ps[k]? with | some y, some d => fits J.aid J.A.tab d ⟨y, []⟩ | _, _ => false
  | .cut k, x, i, o => i && o && match ps[k]? with | some d => fits J.aid J.A.tab d x | none => false
  | .ret, x, _, _ => ends J x.toCfg
  | .dead, x, _, _ => isDead x.toCfg
  | .enter qs s, x, _, o => match oneEnter J x.toCfg qs with | some y => run J ps s ⟨y, []⟩ true o | none => false
  | .leave s, x, _, o => match oneLeave J x.toCfg with | some y => run J ps s ⟨y, []⟩ true o | none => false

theorem run_good (H : Trial J K) (land : ∀ d ∈ ps, ∀ φ f fs g n m, d.Shows K φ f fs g m → K.rel (f :: fs) g n m) :
    ∀ (s : Script) (x : Sit) (i o : Bool), run J ps s x i o = true → GoodF K x s.cost i o
  | .top s, x, i, o, h => by
    simp only [run] at h
    split at h
    · rename_i y hy
      have ih := run_good H land s y true o h
      unfold oneTop at hy
      split at hy
      · rename_i a ha
        split at hy
        · rename_i ld
          split at hy
          · rename_i y' hl; cases hy; exact loadTop_good H.toFits ha ld hl ih
          · exact loadKnit_good H.toFits ha ld hy ih
        · rw [Option.map_eq_some_iff] at hy
          obtain ⟨z, hz, rfl⟩ := hy
          unfold Arms.oneTop at hz
          rw [ha] at hz
          dsimp only at hz
          split at hz
          · rename_i sl; exact (slotTop_step ha sl hz).good ih
          · exact (soloTop_step H.fair ha hz).good ih
      · rw [Option.map_eq_some_iff] at hy
        obtain ⟨z, hz, rfl⟩ := hy
        unfold Arms.oneTop at hz
        split at hz
        · rename_i no _ a ha; exact absurd ha (no a)
        · rename_i e he; exact (goTop_step H.toFits he hz).good ih
        · cases hz
    · cases h
  | .out s, x, i, o, h => by
    simp only [run] at h
    split at h
    · rename_i y hy
      have ih := run_good H land s y i true h
      obtain ⟨y', hy, ih⟩ : ∃ y', oneOutRaw J x = some y' ∧ GoodF K y' s.cost i true := by
        unfold oneOut at hy
        split at hy
        · split at hy
          · rw [Option.map_eq_some_iff] at hy
            obtain ⟨y', h1, rfl⟩ := hy
            exact ⟨y', h1, bloom_good H.toFits ih⟩
          · exact ⟨y, hy, ih⟩
        · exact ⟨y, hy, ih⟩
      unfold oneOutRaw at hy
      split at hy
      · rename_i a ha
        split at hy
        · rename_i ld; exact peek_good H.toFits (loadOut_good H.toFits (by rw [peek_out]; exact ha) ld hy ih)
        · rw [Option.map_eq_some_iff] at hy
          obtain ⟨z, hz, rfl⟩ := hy
          unfold Arms.oneOut at hz
          rw [ha] at hz
          dsimp only at hz
          split at hz
          · rename_i sl; exact (slotOut_step ha sl hz).good ih
          · exact (soloOut_step H.fair ha hz).good ih
      · rw [Option.map_eq_some_iff] at hy
        obtain ⟨z, hz, rfl⟩ := hy
        unfold Arms.oneOut at hz
        split at hz
        · rename_i no _ a ha; exact absurd ha (no a)
        · rename_i e he; exact (goOut_step H.toFits he hz).good ih
        · cases hz
    · cases h
  | .both s, x, i, o, h => by
    simp only [run] at h
    split at h
    · rename_i y hy
      unfold twoBoth at hy
      split at hy
      · rename_i a b ha hb
        split at hy
        · rename_i pu; exact light_good H.toFits ha hb pu hy (run_good H land s y true true h)
        · rw [Option.map_eq_some_iff] at hy
          obtain ⟨z, hz, rfl⟩ := hy
          exact rends_good H.toFits (heavy_good H.toFits (by rw [(rends_top ..).1]; exact ha) (by rw [(rends_top ..).2]; exact hb) hz (bloom_good H.toFits (run_good H land s _ true true h)))
      · cases hy
    · cases h
  | .drop s, x, i, o, h => by
    simp only [run] at h
    split at h
    · rename_i y hy
      unfold oneDrop at hy
      split at hy
      · rename_i a ha
        rw [Option.map_eq_some_iff] at hy
        obtain ⟨z, hz, rfl⟩ := hy
        exact dropF_good H.toFits ha hz (bloom_good H.toFits (run_good H land s _ true o h))
      · cases hy
    · cases h
  | .forkTop s t, x, i, o, h => by
    simp only [run] at h
    split at h
    · rename_i y z hy
      simp only [Bool.and_eq_true] at h
      unfold splitTop at hy
      split at hy
      · refine forkTop_step (y := x.toCfg) (ks := x.facts) H.toFits hy fun c hc => ?_
        rcases List.mem_cons.mp hc with rfl | hc
        · exact (run_good H land s _ i o h.1).at_least (Nat.le_max_left _ _)
        · rcases List.mem_cons.mp hc with rfl | hc
          · exact (run_good H land t _ i o h.2).at_least (Nat.le_max_right _ _)
          · cases hc
      · cases hy
    · cases h
  | .forkOut s t, x, i, o, h => by
    simp only [run] at h
    split at h
    · rename_i y z hy
      simp only [Bool.and_eq_true] at h
      unfold splitOut at hy
      split at hy
      · refine forkOut_step (y := x.toCfg) (ks := x.facts) H.toFits hy fun c hc => ?_
        rcases List.mem_cons.mp hc with rfl | hc
        · exact (run_good H land s _ i o h.1).at_least (Nat.le_max_left _ _)
        · rcases List.mem_cons.mp hc with rfl | hc
          · exact (run_good H land t _ i o h.2).at_least (Nat.le_max_right _ _)
          · cases hc
      · cases hy
    · cases h
  | .split j s t, x, i, o, h => by
    simp only [run] at h
    split at h
    · rename_i y z hy
      rw [Bool.and_eq_true] at h
      exact teach_step (y := x.toCfg) (ks := x.facts) H.fair hy ((run_good H land s _ i o h.1).at_least (Nat.le_max_left _ _))
        ((run_good H land t _ i o h.2).at_least (Nat.le_max_right _ _))
    · cases h
  | .case j z s t, x, i, o, h => by
    simp only [run, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have a := (run_good H land s _ i o h2).at_least (Nat.le_max_left s.cost t.cost)
    have b := (run_good H land t _ i o h3).at_least (Nat.le_max_right s.cost t.cost)
    intro φ f fs g n m sh kn
    refine Goal.fork (.bool (decide ((φ j).toInt = z))) (fun h => ?_) fun h => ?_
    · exact a φ f fs g n m (sh.moveTab (sh.fit.test h1 h) (fun _ _ => rfl) (Nat.le_refl _)) kn
    · exact b φ f fs g n m (sh.moveTab (sh.fit.test h1 h) (fun _ _ => rfl) (Nat.le_refl _)) kn
  | .call k, x, i, o, h => by
    simp only [run] at h
    split at h
    · rename_i y d hy hd
      unfold twoCall at hy
      split at hy
      · rename_i a b ha hb
        refine .of_good (callBoth_good H.toHolds ha hb hy fun φ f fs g n m s => ?_)
        obtain ⟨ψ, p⟩ := fits_shows (x := ⟨y, []⟩) (m := m) H.good (H.a ▸ h) s .nil (.inl rfl)
        exact land d (Array.mem_of_getElem? hd) ψ f fs g n m p
      · cases hy
    · cases h
  | .cut k, x, i, o, h => by
    simp only [run, Bool.and_eq_true] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    split at h
    · rename_i d hd
      intro φ f fs g n m s kn
      refine Goal.on fun _ _ on => ?_
      obtain ⟨ψ, p⟩ := fits_shows H.good (H.a ▸ h) s kn (.inr (on.okOut H.sane))
      exact Goal.cut (land d (Array.mem_of_getElem? hd) ψ f fs g n m p)
    · cases h
  | .ret, x, i, o, h => by
    simp only [run, ends] at h
    split at h
    · rename_i a b ha hb
      simp only [Bool.and_eq_true, List.isEmpty_iff] at h
      exact .of_good (retBoth_good H.toFits ha hb h.1 h.2)
    · cases h
  | .dead, x, i, o, h => by
    simp only [run, isDead] at h
    split at h
    · rename_i ha; exact .of_good (dead_good ha)
    · cases h
  | .enter qs s, x, i, o, h => by
    simp only [run] at h
    split at h
    · rename_i y hy
      unfold oneEnter at hy
      split at hy
      · rename_i a ha; exact .of_good (enterTop_good H.toFits ha hy (run_good H land s ⟨y, []⟩ true o h).bare)
      · cases hy
    · cases h
  | .leave s, x, i, o, h => by
    simp only [run] at h
    split at h
    · rename_i y hy
      unfold oneLeave at hy
      split at hy
      · rename_i a ha; exact .of_good (leaveTop_good H.toFits ha hy (run_good H land s ⟨y, []⟩ true o h).bare)
      · cases hy
    · cases h

def lent (T : Types) (f : FnId) (x : Block) (ks : List Nat) (h : Half) : List Know :=
  if h.fn = f then ks.filterMap fun k => (x.params[k]?).bind fun p => match T.key p.2 with
    | .ref _ u => if T.wide u then none else (h.env[p.1]?).map fun t => ⟨t, u, none⟩
    | _ => none
  else []

def Lends (A : Module) (f : FnId) (ks : List Nat) (s : State) : Prop :=
  ∀ k ∈ ks, ∀ g ∈ s.frames, g.fn = f → ∀ b, A.block? f 0 = some b → ∀ p, b.params[k]? = some p → ∀ w u, A.tab.types.key p.2 = .ref w u →
    A.tab.types.wide u = false → s.mem.reach (g.env.val p.1).word (A.tab.types.lay u).size false = none

theorem lent_spec {F : Fixed} {A : Module} {N : Nat} {h : Half} {f0 : FnId} {b : Block} {ls : List Nat} {fs' : List Frame} (o : HalfOk F A.tab A N φ h f)
    (hb : A.block? f0 0 = some b) (l : Lends A f0 ls ⟨f :: fs', n⟩) (less : n.Less m) : ∀ k ∈ lent A.tab.types f0 b ls h, k.Holds F A.tab N φ m := by
  intro q hq
  unfold lent at hq
  split at hq
  · rename_i e
    obtain ⟨k, hk, h1⟩ := List.mem_filterMap.mp hq
    rw [Option.bind_eq_some_iff] at h1
    obtain ⟨p, hp, h2⟩ := h1
    split at h2
    · rename_i w u hu
      split at h2
      · cases h2
      · rename_i nw
        rw [Option.map_eq_some_iff] at h2
        obtain ⟨t, ht, rfl⟩ := h2
        obtain ⟨u1, u2⟩ := o.env _ _ ht
        refine ⟨u1, ?_, fun v e => by cases e⟩
        have := l k hk f (List.mem_cons_self ..) (o.fn.trans e) b hb p hp w u hu (by simpa using nw)
        rw [u2] at this
        exact Mem.reach_less less this
    · cases h2
  · cases hq

def early (A B : Module) (f : FnId) (k : Nat) : Bool :=
  match A.body? f, B.body? f with
  | some x, some y => match (x[0]?).bind (·.params[k]?), (y[0]?).bind (·.params[k]?) with
    | some p, some q =>
      let count := fun (l : List Vid) (b : Option Block) => match b with
        | some b => b.insts.toList.countP fun i => i.op == .load && i.args.any (names · l)
        | none => 0
      let l := derived x 8 [p.1]
      let r := derived y 8 [q.1]
      (List.range y.size).any fun b => if x.size == y.size then decide (count l x[b]? < count r y[b]?) else decide (0 < count r y[b]?)
    | _, _ => false
  | _, _ => false

def grants (A B : Module) (f : FnId) : List Nat :=
  match A.block? f 0 with
  | some b => (List.range b.params.length).filter fun k =>
      (match (b.params[k]?).map (A.tab.types.key ·.2) with | some (.ref _ _) => true | _ => false) && early A B f k && guarded A f k
  | none => []

theorem grants_guarded {A B : Module} {f : FnId} {k : Nat} (h : k ∈ grants A B f) : guarded A f k = true := by
  unfold grants at h
  split at h
  · have := (List.mem_filter.mp h).2
    simp only [Bool.and_eq_true] at this
    exact this.2
  · cases h

def spelt (T : Tables) (h : Half) (o : Opnd) : Option Tm := match o with | .val v => h.env[v]? | o => some (constTm T o)

def handed (T : Tables) (h : Half) (ns : List Note) : List Know :=
  ns.filterMap fun n => n.val.bind fun o => (h.env[n.reg]?).bind fun p => (spelt T h o).map fun t => ⟨p, n.ty, some t⟩

theorem spelt_const {F : Fixed} {T : Tables} {N : Nat} {o : Opnd} (e : Env) (h : ∀ v, o ≠ .val v) :
    (constTm T o).upto N = true ∧ opnd F T e o = (constTm T o).eval F T φ := by
  have := constTm_spec (F := F) (φ := φ) T o h e
  exact ⟨this.2 N, this.1.symm⟩

theorem spelt_spec {F : Fixed} {A : Module} {N : Nat} {h : Half} (hf : HalfOk F A.tab A N φ h f) {o : Opnd} {t : Tm} (e : spelt A.tab h o = some t) :
    t.upto N = true ∧ opnd F A.tab f.env o = t.eval F A.tab φ := by
  cases o with
  | val v => exact hf.env v t e
  | int z u => cases e; exact spelt_const f.env (fun v e => by cases e)
  | float w b => cases e; exact spelt_const f.env (fun v e => by cases e)
  | str s => cases e; exact spelt_const f.env (fun v e => by cases e)
  | fn q => cases e; exact spelt_const f.env (fun v e => by cases e)
  | ty t => cases e; exact spelt_const f.env (fun v e => by cases e)

theorem handed_spec {F : Fixed} {A : Module} {N : Nat} {h : Half} {ns : List Note} (hf : HalfOk F A.tab A N φ h f) (ok : n.Ok)
    (live : ∀ r ∈ hidden A f, r ∈ n.live) (hn : ∀ k ∈ ns, k.True F A f n) (less : n.Less m) : ∀ k ∈ handed A.tab h ns, k.Holds F A.tab N φ m := by
  intro q hq
  obtain ⟨k, hk, h1⟩ := List.mem_filterMap.mp hq
  obtain ⟨o, ho, h2⟩ := Option.bind_eq_some_iff.mp h1
  obtain ⟨p, hp, h3⟩ := Option.bind_eq_some_iff.mp h2
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h3
  obtain ⟨r, r1, r2, r3⟩ := hn k hk
  obtain ⟨d1, d2, d3⟩ := r3 o ho
  obtain ⟨p1, p2⟩ := hf.env _ _ hp
  obtain ⟨t1, t2⟩ := spelt_spec hf ht
  have w : (p.eval F A.tab φ).word = r.base := by rw [← p2, r2]; rfl
  have room : m.reach r.base (A.tab.types.lay k.ty).size false = none := Mem.reach_less less (reach_base (live r (mem_hidden d1 r1)) d2)
  refine ⟨p1, by rw [Room, w]; exact room, fun v e => ?_⟩
  cases e
  refine ⟨t1, ?_⟩
  rw [w, ← t2]
  exact d3.reads less room

def tally (S : Secret) (A : Module) (f : FnId) : Nat := match A.body? f with
  | some bs => bs.foldl (fun n b => n + b.insts.toList.countP fun i => i.op == .load && i.args.any (names · S.marks)) 0
  | none => 0

structure Gift where
  ks : List Nat
  on : Bool
  S : Secret
  bk : Book

def gift (A B : Module) (f : FnId) : Gift :=
  let S := secret A f
  let on := !S.priv.isEmpty && decide (A.body? f ≠ B.body? f) && decide (tally (secret B f) B f < tally S A f)
  ⟨grants A B f, on, S, if on then bookOn S A f else []⟩

def Gift.notes (G : Gift) (A : Module) (f : FnId) (h : Half) : List Note := if G.on && h.fn == f then notesOn G.S A G.bk f h.blk h.pos else []

def Gift.facts (G : Gift) (A : Module) (f : FnId) (b : Block) (h : Half) : List Know := lent A.tab.types f b G.ks h ++ handed A.tab h (G.notes A f h)

def Given (W : World) (A B : Module) (s : State) : Prop := ∀ f, Lends A f (grants A B f) s ∧ ((gift A B f).on = true → Noted W A s)

theorem gift_spec {W : World} {A B : Module} {N : Nat} {h : Half} {f0 : FnId} {b : Block} {fs' ss : List Frame} (hf : HalfOk W.toFixed A.tab A N φ h f)
    (hb : A.block? f0 0 = some b) (r : Reached W A ⟨f :: fs' ++ ss, n⟩) (hA : Fine W A) (l : Given W A B ⟨f :: fs' ++ ss, n⟩) (less : n.Less m) : ∀ k ∈ (gift A B f0).facts A f0 b h, k.Holds W.toFixed A.tab N φ m := by
  intro k hk
  rcases List.mem_append.mp hk with hk | hk
  · exact lent_spec hf hb (fs' := fs' ++ ss) (l f0).1 less k hk
  · unfold Gift.notes at hk
    split at hk
    · rename_i on
      rw [Bool.and_eq_true] at on
      have e := eq_of_beq on.2
      have nt := (l f0).2 on.1 f (List.mem_cons_self ..)
      refine handed_spec hf (hA.at r).1 nt.1 (fun k hk => nt.2 k ?_) less k hk
      rw [hf.fn, hf.blk, hf.pos, e]
      unfold gift at hk on
      dsimp only at hk on
      rw [on.1] at hk
      exact hk
    · cases hk

structure Cert where
  homes : List FnId := []
  pick : List Nat := []
  places : Array (Site × Script)
deriving Repr

def Cert.cost (c : Cert) : Nat := (c.places.toList.map (·.2.cost)).foldr max 0

theorem cost_le {c : Cert} {p : Site × Script} (hp : p ∈ c.places) : p.2.cost ≤ c.cost := by
  have : ∀ l : List (Site × Script), p ∈ l → p.2.cost ≤ (l.map (·.2.cost)).foldr max 0 := by
    intro l h
    induction l with
    | nil => cases h
    | cons q l ih =>
      simp only [List.map_cons, List.foldr_cons]
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)
  exact this _ (Array.mem_toList_iff.mpr hp)

def verify (kit : Kit) (A B : Module) (f : FnId) (c : Cert) (soft : Bool := false) : Bool :=
  match A.body? f, B.body? f with
  | some x, some y =>
    match x[0]?, y[0]? with
    | some x0, some y0 =>
      let homeA := bodiesOf A (f :: c.homes)
      let homeB := bodiesOf B [f]
      let ps := c.places.map (·.1)
      let G := gift A B f
      match homeA[f]?, homeB[f]?, ps[0]? with
      | some hx, some hy, some d =>
        c.homes.all (A.opens f) && decide (A.sig f = B.sig f) && decide (x0.params.length = y0.params.length) && roomy (slotLays B.tab.types y0) &&
          sameLays c.pick (slotLays A.tab.types x0) (slotLays A.tab.types y0) &&
          (d.facts.isEmpty && d.place.fits (entryCfg A.tab f f hx hy x0 y0 c.pick)) &&
          c.places.all fun p => match p.1.place.open_ homeA homeB with
            | some x => run (judge kit A B f c.homes soft) ps p.2 ⟨x, p.1.facts ++ G.facts A f x0 x.top⟩ false false
            | none => false
      | _, _, _ => false
    | _, _ => false
  | _, _ => false

structure Shown (kit : Kit) (A B : Module) (f : FnId) (c : Cert) (soft : Bool) : Prop where
  opens : ∀ q ∈ c.homes, A.opens f q = true
  run : ∀ p ∈ c.places, ∃ x x0, A.block? f 0 = some x0 ∧ p.1.place.open_ (bodiesOf A (f :: c.homes)) (bodiesOf B [f]) = some x ∧
    run (judge kit A B f c.homes soft) (c.places.map (·.1)) p.2 ⟨x, p.1.facts ++ (gift A B f).facts A f x0 x.top⟩ false false = true
  start : ∃ x y x0 y0 hx hy d, A.body? f = some x ∧ B.body? f = some y ∧ A.sig f = B.sig f ∧ x[0]? = some x0 ∧ y[0]? = some y0 ∧
    hx.Of A f ∧ hy.Of B f ∧ (c.places.map (·.1))[0]? = some d ∧ x0.params.length = y0.params.length ∧
    roomy (slotLays B.tab.types y0) = true ∧ sameLays c.pick (slotLays A.tab.types x0) (slotLays A.tab.types y0) = true ∧
    d.facts = [] ∧ d.place.fits (entryCfg A.tab f f hx hy x0 y0 c.pick) = true

theorem shown {kit : Kit} {A B : Module} {f : FnId} {c : Cert} {soft : Bool} (h : verify kit A B f c soft = true) :
    Shown kit A B f c soft := by
  unfold verify at h
  split at h
  · rename_i x y hx hy
    split at h
    · rename_i x0 y0 hx0 hy0
      dsimp only at h
      split at h
      · rename_i u v d hu hv hd
        simp only [Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true_iff_forall_mem, List.isEmpty_iff] at h
        obtain ⟨⟨⟨⟨⟨⟨h5, h0⟩, h1⟩, room⟩, h2⟩, h6, h3⟩, h4⟩ := h
        refine ⟨fun q hq => List.all_eq_true.mp h5 q hq, fun p hp => ?_, x, y, x0, y0, u, v, d, hx, hy, h0, hx0, hy0, bodiesOf_ok _ _ _ _ hu, bodiesOf_ok _ _ _ _ hv,
          hd, h1, room, h2, h6, h3⟩
        have := h4 p hp
        split at this
        · rename_i z hz; exact ⟨z, x0, by simp only [Module.block?, hx, Option.bind_some, hx0], hz, this⟩
        · cases this
      · cases h
    · cases h
  · cases h

inductive Settled (kit : Kit) (A B : Module) (cert : FnId → Option Cert) (f : FnId) : Prop
  | gone : A.fn? f = none → Settled kit A B cert f
  | same : A.head? f = B.head? f → A.body? f = B.body? f → Settled kit A B cert f
  | shown {c : Cert} : cert f = some c → verify kit A B f c = true → Settled kit A B cert f

def rel (kit : Kit) (A B : Module) (cert : FnId → Option Cert) (W : World) (fs : List Frame) (g : Frame) (_ m : Mem) : Prop :=
  ∃ a c, cert a = some c ∧ verify kit A B a c = true ∧
    ∃ d ∈ c.places.map (·.1), ∃ φ f fs', fs = f :: fs' ∧ d.Shows (bare W A B) φ f fs' g m

def pass (kit : Kit) (A B : Module) (cert : FnId → Option Cert) (W : World) : Pass :=
  ⟨W, A, B, fun a b => a = b, rel kit A B cert W⟩

structure Whole (kit : Kit) (A B : Module) (cert : FnId → Option Cert) (W : World) : Prop where
  fineA : Fine W A
  fineB : Fine W B
  tab : A.tab = B.tab
  settled : ∀ f, Settled kit A B cert f
  bound : ∃ N, ∀ f c, cert f = some c → c.cost ≤ N

variable {kit : Kit} {A B : Module} {cert : FnId → Option Cert} {W : World}

theorem pairOf (H : Whole kit A B cert W) (a : FnId) : (pass kit A B cert W).Pair a a := by
  cases H.settled a with
  | gone h => exact .gone h
  | same h2 h3 =>
    cases ha : A.fn? a with
    | none => exact .gone ha
    | some x =>
      cases hb : B.fn? a with
      | none => simp only [Module.head?, ha, hb] at h2; cases h2
      | some y =>
        rw [Scheme.body_none ha, Scheme.body_none hb] at h3
        cases hx : x.body with
        | none => exact .outside rfl ha hx hb (h3 ▸ hx)
        | some bs =>
          exact .same rfl ((Scheme.body_none ha).trans hx) ((Scheme.body_none hb).trans (h3 ▸ hx)) (fun _ _ _ _ _ _ _ _ => rfl) (by
            show Option.map _ (A.head? a) = Option.map _ (B.head? a); rw [h2])
  | shown h1 h2 =>
    rename_i c
    obtain ⟨x, y, x0, y0, hx, hy, d, s1, s2, sig, s3, s4, s5, s6, s7, s8, _, s9, s0, s10⟩ := (shown h2).start
    refine .changed s1 s2 sig (Enters.of_pick (x := x0) (y := y0) (ps := c.pick) ?_ ?_ s8 ?_ fun as d1 d2 rs n m r1 r2 _ => ?_)
    · show A.block? a 0 = _
      simp only [Module.block?, s1, Option.bind_some, s3]
    · show B.block? a 0 = _
      simp only [Module.block?, s2, Option.bind_some, s4]
    · show sameLays c.pick (slotLays A.tab.types x0) (slotLays B.tab.types y0) = true
      rw [← H.tab]; exact s9
    · refine .inr ⟨a, c, h1, h2, d, Array.mem_of_getElem? s7, ?_⟩
      have r1 : Placeds (slotLays A.tab.types y0) rs := by rw [H.tab]; exact r1
      have e := entryCfg_shows (K := bare W A B) (d := d1) (e := d2) s5 s6 s8 s9 r1 r2
      obtain ⟨ψ, q⟩ := Place.fits_shows s10 e
      exact ⟨ψ, _, _, rfl, q, by rw [s0]; exact .nil⟩

theorem walks (H : Whole kit A B cert W) : ∃ N, ∀ fs g n m, (pass kit A B cert W).rel fs g n m → ∀ s t, (pass kit A B cert W).duo.On fs g n m s t →
    Given W A B s → Reached W A s → Walk W A B (pass kit A B cert W).duo.Cut N false false s t := by
  obtain ⟨N, hN⟩ := H.bound
  refine ⟨N, fun fs g n m h s t on le re => ?_⟩
  obtain ⟨a, c, h2, h3, d, hd, φ, f, fs', rfl, h4, h5⟩ := h
  obtain ⟨p, hp, rfl⟩ := Array.mem_map.mp hd
  obtain ⟨x, x0, hx0, hx, run⟩ := (shown h3).run p hp
  have link : ∀ q, (pass kit A B cert W).duo.Link q q := fun q => Pass.link H.tab (pairOf H q)
  have holds : Trial (judge kit A B a c.homes false) (pass kit A B cert W).duo :=
    ⟨⟨⟨rfl, rfl, ⟨H.fineA, H.fineB, H.tab⟩, bodiesOf_ok A (a :: c.homes)⟩, fun q r h => eq_of_beq h ▸ link q, fun _ q _ => link q, fun q _ => link q⟩,
      fun e => by cases e⟩
  have good := run_good holds (ps := c.places.map (·.1)) (fun d hd φ f fs g n m sh =>
    .inr ⟨a, c, h2, h3, d, hd, φ, f, fs, rfl, Place.Shows.other (K := (pass kit A B cert W).duo) (L := bare W A B) rfl rfl rfl sh.1, sh.2⟩)
    p.2 _ false false run
  have sh := Place.open_shows (K := (pass kit A B cert W).duo) (bodiesOf_ok A (a :: c.homes)) (bodiesOf_ok B [a])
    (Place.Shows.other (K := bare W A B) (L := (pass kit A B cert W).duo) rfl rfl rfl h4) hx
  have sz : x.tab.size = p.1.place.nodes.size := by
    unfold Place.open_ at hx
    split at hx
    · cases hx; rfl
    · cases hx
  have less := on.less
  refine (good φ f fs' g n m sh fun k hk => ?_).at_least (Nat.le_trans (cost_le hp) (hN a c h2)) s t on
  rcases List.mem_append.mp hk with hk | hk
  · show k.Holds _ _ x.tab.size _ _
    rw [sz]; exact h5 k hk
  · obtain ⟨ss, ts, e1, e2, e3⟩ := on
    exact gift_spec sh.top hx0 re H.fineA le less k hk

theorem starts (H : Whole kit A B cert W) {f : FnId} {as : List Val} (ha : ArgsOk A f as) (hs : A.Starts f as) : B.Starts f as := by
  obtain ⟨c, hc⟩ := hs
  obtain ⟨b, h1, h2, h3⟩ := start_iff.mp hc
  cases H.settled f with
  | gone h =>
    obtain ⟨_, e, _⟩ := ha
    simp only [Module.head?, h, Option.map_none] at e
    cases e
  | same _ e =>
    refine ⟨c, start_iff.mpr ⟨b, ?_, h2, H.tab ▸ h3⟩⟩
    simpa only [Module.block?, e] using h1
  | shown _ h5 =>
    obtain ⟨x, y, x0, y0, _, _, _, s1, s2, _, s3, s4, _, _, _, s8, room, _⟩ := (shown h5).start
    simp only [Module.block?, s1, Option.bind_some, s3] at h1
    cases h1
    exact Starts.of_roomy (b := y0) (by simp only [Module.block?, s2, Option.bind_some, s4]) (by omega) room

theorem refines_from {Z : Starts} (H : Whole kit A B cert W) (head : ∀ f h, A.head? f = some h → B.head? f = some h)
    (le : ∀ s, Elide.From Z W A s → Given W A B s) : RefinesFrom Z W A B where
  tab := H.tab
  head f _ _ h _ hh := head f h hh
  starts _ _ _ _ ha hs := starts H ha hs
  run f as m c t z ha hm ht := by
    have link := fun q => Pass.link (P := pass kit A B cert W) H.tab (pairOf H q)
    have base : Pass.Base (pass kit A B cert W) (Elide.From Z W A) (Reached W B) :=
      ⟨⟨H.fineA, H.fineB, H.tab⟩, fun _ _ _ _ _ _ _ _ => .link (link _)⟩
    have hb : ArgsOk B f as := by
      obtain ⟨x, hx, hl, hv⟩ := ha
      exact ⟨x, head f x hx, hl, H.tab ▸ hv⟩
    refine base.follows (fun h k => h.step k) (fun h k => h.step k) (fun h => h.reached) id
      ((walks H).imp fun N h fs g n m r s t on z _ => h fs g n m r s t on (le s z) z.reached) (link f) ha
      (.refl m) hm hm ht (fun c' s hs => ⟨f, as, m, c', s, [], z, ha, hm, hs, .here _⟩) ⟨f, as, m, c, t, [], hb, hm, ht, .here _⟩

abbrev Search := Module → Module → FnId → Except Why Cert

def checkWith (kit : Kit) (search : Search) : Check := fun A B f =>
  if (A.fn? f).isNone then onlyOut B f else
    match search A B f with
    | .ok c => if verify kit A B f c then .ok () else .error (.search 0 "the certificate that was found does not pass")
    | .error e => .error e

theorem checkWith_shown {kit : Kit} {search : Search} {A B : Module} {f : FnId} (h : checkWith kit search A B f = .ok ()) :
    A.fn? f = none ∨ (A.fn? f).isSome = true ∧ ∃ c, (search A B f).toOption = some c ∧ verify kit A B f c = true := by
  unfold checkWith at h
  split at h
  · rename_i hn; exact .inl (by simpa using hn)
  · rename_i hn
    split at h
    · rename_i c hc
      split at h
      · rename_i hv
        refine .inr ⟨?_, c, by rw [hc]; rfl, hv⟩
        cases e : A.fn? f <;> simp_all
      · cases h
    · cases h

theorem bounded (g : Nat → Option Cert) (n : Nat) (h : ∀ f c, g f = some c → f < n) : ∃ N, ∀ f c, g f = some c → c.cost ≤ N := by
  induction n generalizing g with
  | zero => exact ⟨0, fun f c e => absurd (h f c e) (by omega)⟩
  | succ n ih =>
    obtain ⟨N, hN⟩ := ih (fun f => if f < n then g f else none) (fun f c e => by
      split at e
      · assumption
      · cases e)
    refine ⟨max N ((g n).elim 0 Cert.cost), fun f c e => ?_⟩
    by_cases hf : f < n
    · exact Nat.le_trans (hN f c (by simp [hf, e])) (Nat.le_max_left _ _)
    · have : f = n := by have := h f c e; omega
      subst this
      rw [e]
      exact Nat.le_max_right _ _

theorem checkWith_sound (kit : Kit) (search : Search) {Z : Starts} {W : World} {A B : Module} (hA : Fine W A) (hB : Fine W B)
    (h : Pairwise (checkWith kit search) A B) (le : ∀ s, Elide.From Z W A s → Given W A B s) : RefinesFrom Z W A B := by
  obtain ⟨tab, _, all⟩ := h
  have H : Whole kit A B (fun f => if (A.fn? f).isSome then (search A B f).toOption else none) W := by
    refine ⟨hA, hB, tab, fun a => ?_, ?_⟩
    · rcases all a with ⟨h1, h2⟩ | ⟨_, h2⟩
      · exact .same h1 h2
      · rcases checkWith_shown h2 with h | ⟨h1, c, h3, h4⟩
        · exact .gone h
        · exact .shown (c := c) (by rw [ite_eq_left h1]; exact h3) h4
    · exact bounded _ A.fns.size fun f c e => by
        split at e
        · rename_i h; obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h; exact fn_small hx
        · cases e
  refine refines_from H (fun f h hh => ?_) le
  rcases all f with ⟨h1, _⟩ | ⟨h1 | h1, _⟩
  · exact h1 ▸ hh
  · change A.head? f = some h at hh; rw [h1] at hh; cases hh
  · exact h1 ▸ hh

end Ir.Opt.Load
