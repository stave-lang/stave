import IrKit.Parts
set_option autoImplicit false

namespace Ir

open Tab Duo

structure Home where
  body : Array Block
  tys : Std.TreeMap Vid Ty

def Home.Of (M : Module) (f : FnId) (h : Home) : Prop := M.body? f = some h.body ∧ h.tys = typeMap h.body

structure Judge where
  A : Module
  B : Module
  rules : List Rule
  forms : List Form
  sures : List Sure
  depth : Nat
  home : Std.TreeMap Nat Home
  pairs : FnId → FnId → Bool

variable {J : Judge} {K : Duo} {x x' : Cfg} {n m : Mem} {k : Nat} {i o : Bool}

structure Fits (J : Judge) (K : Duo) : Prop where
  a : K.A = J.A
  b : K.B = J.B
  sane : K.Sane
  home : ∀ (f : FnId) (h : Home), J.home[f]? = some h → h.Of J.A f

def Cfg.withTop (x : Cfg) (r : Tab × Half) : Cfg := { x with tab := r.1, top := r.2 }
def Cfg.withOut (x : Cfg) (r : Tab × Half) : Cfg := { x with tab := r.1, out := r.2 }

def slotTop (x : Cfg) (a : Inst) : Option Cfg :=
  match x.top.pick[x.top.pos]? with
  | some k => match x.slots[k]? with
    | some t => some { x with top := match a.res with
        | some r => { x.top with blk := x.top.blk, pos := x.top.pos + 1, env := x.top.env.insert r t }
        | none => { x.top with blk := x.top.blk, pos := x.top.pos + 1 } }
    | none => none
  | none => none

theorem slotTop_good {a : Inst} (hc : x.top.code = some (.inl a)) (sa : a.op = .slot) (hs : slotTop x a = some x')
    (next : Good K x' k true o) : Good K x (k + 1) i o := by
  intro φ f fs g n m sh
  refine Goal.slotIn (a := a) (sh.top.code.trans hc) sa fun r hr => ?_
  unfold slotTop at hs
  split at hs
  · rename_i j hj
    split at hs
    · rename_i t ht
      cases hs
      obtain ⟨u, q, h1, h2⟩ := sh.slots j t ht
      have hq : r = q := by
        rw [sh.topSlots, sh.top.pos] at hr
        simp only [pickSlots, List.getElem?_map, hj, h1, Option.map_some, Option.getD_some, Option.some.injEq] at hr
        exact hr.symm
      subst hq
      refine next φ (f.after a.res (some (.addr r.base))) fs g n m
        (sh.moveTop (tab' := x.tab) (ψ := φ) ⟨sh.fit, fun _ _ => rfl, Nat.le_refl _, ?_, ?_, ?_⟩ rfl rfl)
      · cases hr : a.res with
        | none => exact sh.top.go _ _ (by simp only [Frame.after, Env.set, sh.top.blk, sh.top.pos])
        | some v => exact sh.top.assign u h2 (by simp only [Frame.after, Env.set, sh.top.blk, sh.top.pos])
      · cases a.res <;> rfl
      · cases a.res <;> rfl
    · cases hs
  · cases hs

def slotOut (x : Cfg) (a : Inst) : Option Cfg :=
  match a.res with
  | some r => if x.out.pos < x.lays.length then
      some { x with tab := x.tab.free.1, slots := x.slots.insert x.out.pos x.tab.free.2,
                    out := { x.out with blk := x.out.blk, pos := x.out.pos + 1, env := x.out.env.insert r x.tab.free.2 } }
    else none
  | none => none

theorem slotOut_good {a : Inst} (hc : x.out.code = some (.inl a)) (sa : a.op = .slot) (hs : slotOut x a = some x')
    (next : Good K x' k i true) : Good K x (k + 1) i o := by
  intro φ f fs g n m sh
  unfold slotOut at hs
  split at hs
  · rename_i v hv
    split at hs
    · rename_i hl
      cases hs
      have hl' : g.pos < g.slots.length := by rw [sh.out.pos, ← sh.lays.get.1]; exact hl
      have hr : g.slots[g.pos]? = some g.slots[g.pos] := List.getElem?_eq_getElem hl'
      refine Goal.slotOut (sh.out.code.trans hc) sa hr ?_
      obtain ⟨ψ, w⟩ := free_spec sh.fit (.addr (g.slots[g.pos]).base)
      have := sh.moveOut (g' := g.after a.res (some (.addr (g.slots[g.pos]).base))) (tab' := x.tab.free.1) (ψ := ψ)
        (h' := { x.out with blk := x.out.blk, pos := x.out.pos + 1, env := x.out.env.insert v x.tab.free.2 })
        ⟨w.fit, w.agree, w.size, (sh.out.mono w.agree w.size).assign w.upto w.eval
          (by simp only [Frame.after, Env.set, hv, sh.out.blk, sh.out.pos]), rfl, rfl⟩ rfl
      refine next ψ f fs _ n m { this with slots := fun j t e => ?_ }
      simp only [Std.TreeMap.getElem?_insert] at e
      split at e
      · rename_i c
        cases Nat.compare_eq_eq.mp c
        cases e
        exact ⟨w.upto, _, by rw [← sh.out.pos]; exact hr, w.eval⟩
      · exact this.slots j t e
    · cases hs
  · cases hs

def soloTop (J : Judge) (x : Cfg) (a : Inst) : Option Cfg :=
  match partTop J.A.tab x a with
  | some y => some y
  | none => (solo J.rules J.sures J.depth J.A.tab x.tab x.top a).map x.withTop

def soloOut (J : Judge) (x : Cfg) (a : Inst) : Option Cfg :=
  match partOut J.A.tab x a with
  | some y => some y
  | none => (solo J.rules J.sures J.depth J.A.tab x.tab x.out a).map x.withOut

theorem pure_of_solo {rs : List Rule} {ss : List Sure} {d : Nat} {T : Tables} {tab : Tab} {h : Half} {a : Inst} {r : Tab × Half}
    (hs : solo rs ss d T tab h a = some r) : a.op.pure = true := by
  unfold solo at hs
  split at hs
  · assumption
  · cases hs

theorem soloTop_good (H : Fits J K) {a : Inst} (hc : x.top.code = some (.inl a)) (hs : soloTop J x a = some x')
    (next : Good K x' k true o) : Good K x (k + 1) i o := by
  intro φ f fs g n m sh
  refine Goal.on fun s t on => ?_
  unfold soloTop at hs
  split at hs
  · rename_i y hy
    cases hs
    rw [← H.a] at hy
    obtain ⟨hp, v, h3, h4⟩ := partTop_spec sh H.sane.tab (on.fineIn H.sane) (on.fineOut H.sane) hy
    refine Goal.pureIn (sh.top.code.trans hc) hp (fun q e => by rw [show inputs K.W.toFixed K.A f a = _ from rfl, h3] at e; cases e)
      fun u hu => ?_
    rw [show inputs K.W.toFixed K.A f a = _ from rfl, h3] at hu
    cases hu
    exact next φ _ fs g n m h4
  simp only [Option.map_eq_some_iff] at hs
  obtain ⟨⟨tab', h'⟩, h1, h2⟩ := hs
  rw [← H.a] at h1
  obtain ⟨v, ψ, h3, h4⟩ := solo_spec sh.fit sh.top (on.fineIn H.sane) rfl hc h1
  refine Goal.pureIn (sh.top.code.trans hc) (pure_of_solo h1) (fun q e => by rw [show inputs K.W.toFixed K.A f a = _ from rfl, h3] at e; cases e)
    fun u hu => ?_
  rw [show inputs K.W.toFixed K.A f a = _ from rfl, h3] at hu
  cases hu
  exact next ψ _ fs g n m (h2 ▸ sh.moveTop h4 rfl rfl)

theorem soloOut_good (H : Fits J K) {a : Inst} (hc : x.out.code = some (.inl a)) (hs : soloOut J x a = some x')
    (next : Good K x' k i true) : Good K x (k + 1) i o := by
  intro φ f fs g n m sh
  refine Goal.on fun s t on => ?_
  unfold soloOut at hs
  split at hs
  · rename_i y hy
    cases hs
    rw [← H.a] at hy
    obtain ⟨hp, v, h3, h4⟩ := partOut_spec sh H.sane.tab (on.fineIn H.sane) (on.fineOut H.sane) hy
    refine Goal.pureOut (v := v) (sh.out.code.trans hc) hp ?_ (next φ f fs _ n m h4)
    have e : inputs K.W.toFixed K.B g a = a.args.map (opnd K.W.toFixed K.A.tab g.env) := by simp only [inputs, H.sane.tab]
    rw [← H.sane.tab, e]
    exact h3
  simp only [Option.map_eq_some_iff] at hs
  obtain ⟨⟨tab', h'⟩, h1, h2⟩ := hs
  rw [← H.a] at h1
  obtain ⟨v, ψ, h3, h4⟩ := solo_spec sh.fit sh.out (on.fineOut H.sane) H.sane.tab.symm hc h1
  refine Goal.pureOut (v := v) (sh.out.code.trans hc) (pure_of_solo h1) ?_ (next ψ f fs _ n m (h2 ▸ sh.moveOut h4 rfl))
  have e : inputs K.W.toFixed K.B g a = a.args.map (opnd K.W.toFixed K.A.tab g.env) := by simp only [inputs, H.sane.tab]
  rw [← H.sane.tab, e]
  exact h3

inductive Way | go (t : Target) | fork (j : Nat) | none

def Half.way (T : Tables) (tab : Tab) (h : Half) (e : Term) : Tab × Half × Way :=
  match e with
  | .br t => (tab, h, .go t)
  | .cbr c t f =>
    let r := h.read T tab c
    (r.1, r.2.1, match r.1.truthOf r.2.2 with
      | some b => .go (if b then t else f)
      | none => match r.2.2 with | .name j => if j < r.1.size then .fork j else .none | _ => .none)
  | .switch c cs d =>
    let r := h.read T tab c
    (r.1, r.2.1, match r.2.2 with
      | .int z => .go (((cs.find? (·.1 == z)).map (·.2)).getD d)
      | .name j => match r.1.ints[j]? with
        | some l => match caseOf l cs d with | some t => .go t | none => .none
        | none => match caseOf [] cs d with | some t => .go t | none => .none
      | _ => .none)
  | _ => (tab, h, .none)

theorem way_spec {F : Fixed} {T : Tables} {M : Module} {tab : Tab} {φ : Nat → Val} {h : Half} {f : Frame}
    (ht : Fit F T tab φ) (hh : HalfOk F T M tab.size φ h f) (e : Term) :
    ∃ ψ, Moved F T M tab φ h (h.way T tab e).1 (h.way T tab e).2.1 f ψ ∧
      ∀ t, (h.way T tab e).2.2 = .go t → e.pick F T f.env = some t := by
  unfold Half.way
  split
  · exact ⟨φ, ⟨ht, fun _ _ => rfl, Nat.le_refl _, hh, rfl, rfl⟩, fun t e => by cases e; rfl⟩
  · rename_i c t' f'
    obtain ⟨ψ, r⟩ := read_spec ht hh c
    refine ⟨ψ, Moved.of_read r, fun t e => ?_⟩
    dsimp only at e
    split at e
    · rename_i b hb
      cases e
      have := truthOf_spec r.grown.fit hb
      rw [r.grown.eval] at this
      simp only [Term.pick, this]
    · split at e
      · split at e <;> cases e
      · cases e
  · rename_i c cs d
    obtain ⟨ψ, r⟩ := read_spec ht hh c
    refine ⟨ψ, Moved.of_read r, fun t e => ?_⟩
    dsimp only at e
    split at e
    · rename_i z hz
      cases e
      have := r.grown.eval
      rw [hz] at this
      simp only [Term.pick, ← this, Tm.eval, Val.toInt]
    · rename_i j hj
      split at e
      · rename_i l hl
        split at e
        · rename_i u hu
          cases e
          have h1 := (r.grown.fit.ints j l hl).2
          have h2 := r.grown.eval
          rw [hj] at h2
          simp only [Term.pick, ← h2, Tm.eval]
          exact congrArg some (caseOf_spec h1 hu)
        · cases e
      · split at e
        · rename_i u hu
          cases e
          have h2 := r.grown.eval
          rw [hj] at h2
          simp only [Term.pick, ← h2, Tm.eval]
          exact congrArg some (caseOf_spec (l := []) (fun _ h => by cases h) hu)
        · cases e
    · cases e
  · exact ⟨φ, ⟨ht, fun _ _ => rfl, Nat.le_refl _, hh, rfl, rfl⟩, fun t e => by cases e⟩

def goTop (J : Judge) (x : Cfg) (e : Term) : Option Cfg :=
  let r := x.top.way J.A.tab x.tab e
  match r.2.2 with
  | .go t => (r.2.1.jump J.A.tab r.1 t).map x.withTop
  | _ => none

def goOut (J : Judge) (x : Cfg) (e : Term) : Option Cfg :=
  let r := x.out.way J.A.tab x.tab e
  match r.2.2 with
  | .go t => (r.2.1.jump J.A.tab r.1 t).map x.withOut
  | _ => none

theorem Moved.trans {F : Fixed} {T : Tables} {M : Module} {tab tab1 tab2 : Tab} {φ ψ χ : Nat → Val} {h h1 h2 : Half} {f1 f2 : Frame}
    (a : Moved F T M tab φ h tab1 h1 f1 ψ) (b : Moved F T M tab1 ψ h1 tab2 h2 f2 χ) : Moved F T M tab φ h tab2 h2 f2 χ :=
  ⟨b.fit, a.agree.trans b.agree a.size, Nat.le_trans a.size b.size, b.half, b.pick.trans a.pick, b.dest.trans a.dest⟩

theorem goTop_good (H : Fits J K) {e : Term} (hc : x.top.code = some (.inr e)) (hs : goTop J x e = some x')
    (next : Good K x' k true o) : Good K x (k + 1) i o := by
  intro φ f fs g n m sh
  unfold goTop at hs
  dsimp only at hs
  rw [← H.a] at hs
  obtain ⟨ψ, m1, h1⟩ := way_spec sh.fit sh.top e
  split at hs
  · rename_i t ht
    refine Goal.jumpIn (sh.top.code.trans hc) (h1 t ht) fun b hb => ?_
    obtain ⟨tab', h', χ, h2, m2⟩ := jump_spec m1.fit m1.half hb
    rw [h2] at hs
    cases hs
    exact next χ _ fs g n m (sh.moveTop (m1.trans m2) rfl rfl)
  · cases hs

theorem goOut_good (H : Fits J K) {e : Term} (hc : x.out.code = some (.inr e)) (hs : goOut J x e = some x')
    (next : Good K x' k i true) : Good K x (k + 1) i o := by
  intro φ f fs g n m sh
  unfold goOut at hs
  dsimp only at hs
  rw [← H.a] at hs
  obtain ⟨ψ, m1, h1⟩ := way_spec sh.fit sh.out e
  split at hs
  · rename_i t ht
    simp only [Option.map_eq_some_iff] at hs
    obtain ⟨r, hr, rfl⟩ := hs
    obtain ⟨b, hb⟩ := jump_block hr
    have hb' : K.B.block? g.fn t.blk = some b := (m1.half.block _).trans hb
    obtain ⟨tab', h', χ, h2, m2⟩ := jump_spec m1.fit m1.half hb'
    rw [h2] at hr
    cases hr
    refine Goal.jumpOut (sh.out.code.trans hc) (by rw [← H.sane.tab]; exact h1 t ht) hb' ?_
    rw [← H.sane.tab]
    exact next χ f fs _ n m (sh.moveOut (m1.trans m2) rfl)
  · cases hs

def forkTop (J : Judge) (x : Cfg) (e : Term) : Option (List Cfg) :=
  let r := x.top.way J.A.tab x.tab e
  match r.2.2 with
  | .fork j => if j < r.1.size then some [x.withTop (r.1.know j true, r.2.1), x.withTop (r.1.know j false, r.2.1)] else none
  | _ => none

def forkOut (J : Judge) (x : Cfg) (e : Term) : Option (List Cfg) :=
  let r := x.out.way J.A.tab x.tab e
  match r.2.2 with
  | .fork j => if j < r.1.size then some [x.withOut (r.1.know j true, r.2.1), x.withOut (r.1.know j false, r.2.1)] else none
  | _ => none

theorem Moved.know {F : Fixed} {T : Tables} {M : Module} {tab tab1 : Tab} {φ ψ : Nat → Val} {h h1 : Half} {f1 : Frame}
    (a : Moved F T M tab φ h tab1 h1 f1 ψ) {j : Nat} {b : Bool} (hj : j < tab1.size) (hb : (ψ j).isTrue = b) :
    Moved F T M tab φ h (tab1.know j b) h1 f1 ψ := ⟨a.fit.know hj hb, a.agree, a.size, a.half, a.pick, a.dest⟩

theorem forkTop_good (H : Fits J K) {e : Term} {cs : List Cfg} (hs : forkTop J x e = some cs)
    (next : ∀ c ∈ cs, Good K c k i o) : Good K x k i o := by
  intro φ f fs g n m sh
  unfold forkTop at hs
  dsimp only at hs
  rw [← H.a] at hs
  obtain ⟨ψ, m1, _⟩ := way_spec sh.fit sh.top e
  split at hs
  · rename_i j hj
    split at hs
    · rename_i hl
      cases hs
      refine Goal.fork (ψ j) (fun h => ?_) fun h => ?_
      · exact next _ (.head _) ψ f fs g n m (sh.moveTop (m1.know hl h) rfl rfl)
      · exact next _ (.tail _ (.head _)) ψ f fs g n m (sh.moveTop (m1.know hl h) rfl rfl)
    · cases hs
  · cases hs

theorem forkOut_good (H : Fits J K) {e : Term} {cs : List Cfg} (hs : forkOut J x e = some cs)
    (next : ∀ c ∈ cs, Good K c k i o) : Good K x k i o := by
  intro φ f fs g n m sh
  unfold forkOut at hs
  dsimp only at hs
  rw [← H.a] at hs
  obtain ⟨ψ, m1, _⟩ := way_spec sh.fit sh.out e
  split at hs
  · rename_i j hj
    split at hs
    · rename_i hl
      cases hs
      refine Goal.fork (ψ j) (fun h => ?_) fun h => ?_
      · exact next _ (.head _) ψ f fs g n m (sh.moveOut (m1.know hl h) rfl)
      · exact next _ (.tail _ (.head _)) ψ f fs g n m (sh.moveOut (m1.know hl h) rfl)
    · cases hs
  · cases hs

def enterTop (J : Judge) (x : Cfg) (a : Inst) (ps : List Nat) : Option Cfg :=
  match a.op with
  | .call q => match J.home[q]? with
    | some bs => match bs.body[0]? with
      | some b =>
        let r := x.top.reads J.A.tab x.tab a.args
        if b.params.length ≤ a.args.length && sameLays ps (slotLays J.A.tab.types b) x.lays && decide (∀ j ∈ ps, j ∉ x.picks) then
          some { x with
            tab := r.1
            top := { fn := q, body := bs.body, tys := bs.tys, env := bindTm b.params r.2.2 ∅, pick := ps, dest := dest a.res false }
            low := { r.2.1 with blk := r.2.1.blk, pos := r.2.1.pos + 1 } :: x.low }
        else none
      | none => none
    | none => none
  | _ => none

theorem enterTop_good (H : Fits J K) {a : Inst} {ps : List Nat} (hc : x.top.code = some (.inl a))
    (hs : enterTop J x a ps = some x') (next : Good K x' k true o) : Good K x (k + 1) i o := by
  intro φ f fs g n m sh
  refine Goal.on fun s t on => ?_
  unfold enterTop at hs
  rw [← H.a] at hs
  split at hs
  · rename_i q hq
    split at hs
    · rename_i bs hbs'
      obtain ⟨hbs, htys⟩ := H.home q bs hbs'
      rw [← H.a] at hbs
      split at hs
      · rename_i b hb
        dsimp only at hs
        split at hs
        · rename_i hg
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
          obtain ⟨⟨g1, g2⟩, g3⟩ := hg
          cases hs
          obtain ⟨y, y1, y2⟩ := Pass.body_fn hbs
          obtain ⟨ψ, r⟩ := reads_spec a.args sh.fit sh.top
          have mv := Moved.of_reads r
          obtain ⟨p1, p2, p3⟩ := pick_placed g2 sh.lays
          have nd : g.slots.Nodup := by
            obtain ⟨⟨_, _, _, _, _, _, h, _⟩, _, _⟩ := on; exact h.once
          have all : ∀ j ∈ ps ++ x.picks, j < g.slots.length := by
            intro j hj
            rcases List.mem_append.mp hj with h | h
            · exact p2 j h
            · rw [← sh.lays.get.1]; exact sh.within j h
          have once : (ps ++ x.picks).Nodup :=
            List.nodup_append.mpr ⟨p3, sh.once, fun u hu v hv e => g3 u hu (e ▸ hv)⟩
          have hsl : slotsOf (f :: fs) = pickSlots x.picks g.slots := by
            rw [slotsOf_cons, sh.topSlots, sh.low.slots]; simp only [Cfg.picks, pickSlots, List.map_append]
          have sep := pick_nodup all once nd
          simp only [pickSlots, List.map_append] at sep
          refine Goal.enter (q := q) (as := inputs K.W.toFixed K.A f a) (st := false) (x := y) (b := b) (rs := pickSlots ps g.slots)
            (fill := fun _ => 0) H.sane (sh.top.code.trans hc) (by rw [hq]; exact fun h => by cases h) (by rw [hq]; rfl) y1 (by rw [y2]; rfl)
            (by simp only [Module.block?, hbs, Option.bind_some, hb]) (by simpa [inputs] using g1) p1 (pick_nodup p2 p3 nd)
            (fun r hr => by obtain ⟨j, _, h⟩ := pick_mem p2 hr; exact List.mem_of_getElem? h)
            (fun r hr hc => by
              rw [hsl] at hc
              exact (List.nodup_append.mp sep).2.2 r hr r hc rfl) ?_
          have base := sh.moveTop mv rfl rfl
          refine next ψ _ _ g _ m ?_
          refine ⟨r.grown.fit, ⟨rfl, rfl, rfl, hbs, htys, ?_⟩, rfl, fun _ => rfl, .cons ?_ ?_ ?_ ?_, base.out, base.slots, sh.lays, ?_, ?_⟩
          · have := bindTm_spec b.params (x.top.reads K.A.tab x.tab a.args).2.2 (σ := ∅) (e := ∅) (F := K.W.toFixed) (T := K.A.tab) (φ := ψ)
              r.grown.uptos (by simp)
            rw [r.grown.evals] at this
            exact this
          · exact r.half.go _ _ (by simp only [Frame.after, Env.set, r.half.blk, r.half.pos])
          · show f.slots = _
            rw [r.same]; exact sh.topSlots
          · intro hl
            show f.dest = _
            rw [r.same]; exact sh.topDest hl
          · exact base.low
          · have : (ps ++ x.picks).Nodup := once
            simp only [Cfg.picks, List.flatMap_cons] at this ⊢
            rw [r.same]; exact this
          · intro j hj
            have : j ∈ ps ++ x.picks := by
              simp only [Cfg.picks, List.flatMap_cons] at hj ⊢
              rw [r.same] at hj; exact hj
            show j < x.lays.length
            rw [sh.lays.get.1]; exact all j this
        · cases hs
      · cases hs
    · cases hs
  · cases hs

def giveTm (tab : Tab) (e : Std.TreeMap Vid Tm) (d : Dest) (v : Option Tm) : Tab × Std.TreeMap Vid Tm :=
  match d with
  | .none => (tab, e)
  | .reg r => (tab, e.insert r (v.getD (.int 0)))
  | .status r => (tab.free.1, e.insert r tab.free.2)

theorem giveTm_spec {F : Fixed} {T : Tables} {M : Module} {tab : Tab} {φ : Nat → Val} {h : Half} {f : Frame}
    (ht : Fit F T tab φ) (o : HalfOk F T M tab.size φ h f) (d : Dest) (v : Option Tm) (hv : ∀ t, v = some t → t.upto tab.size = true) :
    ∃ ψ, Moved F T M tab φ h (giveTm tab h.env d v).1 { h with blk := h.blk, pos := h.pos, env := (giveTm tab h.env d v).2 }
      (f.gave d (v.map (Tm.eval F T φ))) ψ := by
  cases d with
  | none => exact ⟨φ, ht, fun _ _ => rfl, Nat.le_refl _, o.go _ _ (by simp only [Frame.gave, give, o.blk, o.pos]), rfl, rfl⟩
  | reg r =>
    refine ⟨φ, ht, fun _ _ => rfl, Nat.le_refl _, ?_, rfl, rfl⟩
    cases v with
    | none => exact o.assign rfl rfl (by simp only [Frame.gave, give, o.blk, o.pos]; rfl)
    | some t => exact o.assign (hv t rfl) rfl (by simp only [Frame.gave, give, o.blk, o.pos]; rfl)
  | status r =>
    obtain ⟨ψ, w⟩ := free_spec ht (match v.map (Tm.eval F T φ) with | some v => .int ((IT.mk false 64).wrap v.toInt) | none => .int 0)
    exact ⟨ψ, w.fit, w.agree, w.size, (o.mono w.agree w.size).assign w.upto w.eval
      (by cases v <;> simp only [Frame.gave, give, o.blk, o.pos, Option.map]), rfl, rfl⟩

def leaveTop (J : Judge) (x : Cfg) (a : Option Opnd) : Option Cfg :=
  match x.low with
  | [] => none
  | h :: hs =>
    let r : Tab × Option Tm := match a with
      | some a => let r := x.top.read J.A.tab x.tab a; (r.1, some r.2.2)
      | none => (x.tab, none)
    let q := giveTm r.1 h.env x.top.dest r.2
    some { x with tab := q.1, top := { h with blk := h.blk, pos := h.pos, env := q.2 }, low := hs }

theorem leaveTop_good (H : Fits J K) {a : Option Opnd} (hc : x.top.code = some (.inr (.ret a))) (hs : leaveTop J x a = some x')
    (next : Good K x' k true o) : Good K x (k + 1) i o := by
  intro φ f fs g n m sh
  unfold leaveTop at hs
  rw [← H.a] at hs
  split at hs
  · cases hs
  · rename_i h hs' hl
    have low := sh.low
    rw [hl] at low
    cases low with
    | cons l1 l2 l3 l4 =>
      rename_i f2 fs2
      have hd : f.dest = x.top.dest := sh.topDest (by rw [hl]; simp)
      refine Goal.leave (sh.top.code.trans hc) ?_
      rw [hd]
      have step1 : ∃ (r : Tab × Option Tm) (ψ : Nat → Val), r = (match a with
          | some a => ((x.top.read K.A.tab x.tab a).1, some (x.top.read K.A.tab x.tab a).2.2)
          | none => (x.tab, none)) ∧ Fit K.W.toFixed K.A.tab r.1 ψ ∧ Agree x.tab.size φ ψ ∧ x.tab.size ≤ r.1.size ∧
          (∀ t, r.2 = some t → t.upto r.1.size = true) ∧
          r.2.map (Tm.eval K.W.toFixed K.A.tab ψ) = a.map (opnd K.W.toFixed K.A.tab f.env) := by
        cases a with
        | none => exact ⟨_, φ, rfl, sh.fit, fun _ _ => rfl, Nat.le_refl _, by simp, rfl⟩
        | some a =>
          obtain ⟨ψ, r⟩ := read_spec sh.fit sh.top a
          exact ⟨_, ψ, rfl, r.grown.fit, r.grown.agree, r.grown.size, fun t e => by cases e; exact r.grown.upto,
            by simp only [Option.map_some, r.grown.eval]⟩
      obtain ⟨r, ψ, r1, r2, r3, r4, r5, r6⟩ := step1
      have hs2 : some { x with tab := (giveTm r.1 h.env x.top.dest r.2).1, top := { h with blk := h.blk, pos := h.pos, env := (giveTm r.1 h.env x.top.dest r.2).2 }, low := hs' } = some x' := by
        rw [r1]; cases a <;> exact hs
      cases hs2
      obtain ⟨χ, mv⟩ := giveTm_spec r2 (l1.mono r3 r4) x.top.dest r.2 r5
      have ag := r3.trans mv.agree r4
      have sz := Nat.le_trans r4 mv.size
      rw [r6] at mv
      refine next χ _ fs2 g _ m ⟨mv.fit, mv.half, l2, l3, l4.mono ag sz, sh.out.mono ag sz, fun j t e => ?_, sh.lays, ?_, ?_⟩
      · obtain ⟨u, q, h3, h4⟩ := sh.slots j t e
        exact ⟨upto_mono sz t u, q, h3, (Tm.eval_congr ag t u).symm.trans h4⟩
      · have := sh.once
        simp only [Cfg.picks, hl, List.flatMap_cons] at this ⊢
        exact (List.nodup_append.mp this).2.1
      · intro j hj
        refine sh.within j ?_
        simp only [Cfg.picks, hl, List.flatMap_cons] at hj ⊢
        exact List.mem_append_right _ hj

end Ir
