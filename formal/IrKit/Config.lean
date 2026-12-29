import IrKit.Half
set_option autoImplicit false

namespace Ir

open Tab Duo

def Op.silent : Op → Bool
  | .checkBounds | .fenceStream | .prefetch _ | .panic _ => true
  | _ => false

theorem act_loud {op : Op} (hp : op.pure = true) (hs : op.silent = false) {F : Fixed} {T : Tables} {m m' : Mem} {fill : Raw}
    {ty : Option Ty} {tys : List (Option Ty)} {vs : List Val} (h : act F T m fill op ty tys vs = .val none m') : False := by
  unfold act at h
  dsimp only at h
  split at h
  · unfold Fixed.lanes at h
    dsimp only at h
    split at h <;> cases h
  · cases op <;> first
      | (cases hp; done)
      | (cases hs; done)
      | (cases h; done)
      | (dsimp only at h
         repeat' split at h
         all_goals cases h)

theorem got_loud {op : Op} (hp : op.pure = true) (hs : op.silent = false) {F : Fixed} {T : Tables} {ty : Option Ty}
    {tys : List (Option Ty)} {vs : List Val} {v : Option Val} (h : got F T op ty tys vs = .val v) : v.isSome := by
  cases v with
  | some v => rfl
  | none =>
    have := act_pure hp F T ⟨∅, [], 0⟩ (fun _ => 0) ty tys vs
    rw [h] at this
    exact (act_loud hp hs this).elim

structure Moved (F : Fixed) (T : Tables) (M : Module) (tab : Tab) (φ : Nat → Val) (h : Half) (tab' : Tab) (h' : Half) (f' : Frame)
    (ψ : Nat → Val) : Prop where
  fit : Fit F T tab' ψ
  agree : Agree tab.size φ ψ
  size : tab.size ≤ tab'.size
  half : HalfOk F T M tab'.size ψ h' f'
  pick : h'.pick = h.pick
  dest : h'.dest = h.dest

variable {F : Fixed} {T : Tables} {M : Module} {tab tab' : Tab} {φ ψ : Nat → Val} {h h' : Half} {f f' : Frame} {n k : Nat}

def settle (rs : List Rule) (depth : Nat) (T : Tables) (tab : Tab) (h : Half) (a : Inst) (as : List Tm) (typed : Bool) :
    Option (Tab × Half) :=
  let tab := if a.op.sure then tab else tab.oblige (T := T) a.op a.ty a.tys as
  match a.res with
  | none => some (tab, { h with blk := h.blk, pos := h.pos + 1 })
  | some r => if a.op.silent then none else
      let q := tab.node (T := T) rs depth a.op a.ty a.tys as typed
      some (q.1, { h with blk := h.blk, pos := h.pos + 1, env := h.env.insert r q.2 })

theorem settle_spec {rs : List Rule} {depth : Nat} {a : Inst} {as : List Tm} {typed : Bool} {v : Option Val} {vs : List Val}
    (ht : Fit F T tab φ) (o : HalfOk F T M tab.size φ h f) (hp : a.op.pure = true) (hu : Tm.uptos tab.size as = true)
    (hv : Tm.evals F T φ as = vs) (hy : typed = true → Typed T a.tys vs) (hg : got F T a.op a.ty a.tys vs = .val v)
    (hs : settle rs depth T tab h a as typed = some (tab', h')) :
    ∃ ψ, Moved F T M tab φ h tab' h' (f.after a.res v) ψ := by
  subst hv
  have step1 : ∃ ψ, Fit F T (if a.op.sure then tab else tab.oblige (T := T) a.op a.ty a.tys as) ψ ∧ Agree tab.size φ ψ ∧
      tab.size ≤ (if a.op.sure then tab else tab.oblige (T := T) a.op a.ty a.tys as).size := by
    split
    · exact ⟨φ, ht, fun _ _ => rfl, Nat.le_refl _⟩
    · exact oblige_spec ht hu hg
  obtain ⟨ψ, h1, h2, h3⟩ := step1
  unfold settle at hs
  dsimp only at hs
  generalize (if a.op.sure then tab else tab.oblige (T := T) a.op a.ty a.tys as) = tab1 at h1 h2 h3 hs
  have ev : Tm.evals F T ψ as = Tm.evals F T φ as := (Tm.evals_congr h2 as hu).symm
  cases hr : a.res with
  | none =>
    rw [hr] at hs
    cases hs
    exact ⟨ψ, h1, h2, h3, (o.mono h2 h3).go _ _ (by simp only [Frame.after, Env.set, o.blk, o.pos]), rfl, rfl⟩
  | some r =>
    rw [hr] at hs
    dsimp only at hs
    split at hs
    · cases hs
    · rename_i hl
      cases hs
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (got_loud hp (by simpa using hl) hg)
      subst hw
      obtain ⟨χ, g⟩ := node_spec (rs := rs) (depth := depth) h1 (typed := typed) (uptos_mono h3 as hu) (by rw [ev]; exact hy)
        (by rw [ev]; exact hg)
      refine ⟨χ, g.fit, h2.trans g.agree h3, Nat.le_trans h3 g.size, ?_, rfl, rfl⟩
      exact ((o.mono h2 h3).mono g.agree g.size).assign g.upto g.eval (by simp only [Frame.after, Env.set, o.blk, o.pos])

def solo (rs : List Rule) (ss : List Sure) (depth : Nat) (T : Tables) (tab : Tab) (h : Half) (a : Inst) : Option (Tab × Half) :=
  if a.op.pure then
    let r := h.reads T tab a.args
    let ty := h.typed T a.args a.tys
    if r.1.seen (T := T) a.op a.ty a.tys r.2.2 || r.1.clear (T := T) rs ss depth (ownOf (r.2.1.owned T.types)) a.op a.ty a.tys r.2.2 ty then
      settle rs depth T r.1 r.2.1 a r.2.2 ty
    else none
  else none

theorem Moved.after_reads {r : Tab × Half × List Tm} {vs : List Val} (g : Tooks F T M tab φ h f r vs ψ) {χ : Nat → Val}
    (m : Moved F T M r.1 ψ r.2.1 tab' h' f' χ) : Moved F T M tab φ h tab' h' f' χ :=
  ⟨m.fit, g.grown.agree.trans m.agree g.grown.size, Nat.le_trans g.grown.size m.size, m.half,
    m.pick.trans (by rw [g.same]), m.dest.trans (by rw [g.same])⟩

theorem solo_spec {rs : List Rule} {ss : List Sure} {depth : Nat} {a : Inst} (ht : Fit F T tab φ) (o : HalfOk F T M tab.size φ h f)
    (hf : f.Fine M) (hT : M.tab = T) (hc : h.code = some (.inl a)) (hs : solo rs ss depth T tab h a = some (tab', h')) :
    ∃ v ψ, got F T a.op a.ty a.tys (a.args.map (opnd F T f.env)) = .val v ∧ Moved F T M tab φ h tab' h' (f.after a.res v) ψ := by
  unfold solo at hs
  split at hs
  · rename_i hp
    dsimp only at hs
    split at hs
    · rename_i hk
      obtain ⟨ψ, g⟩ := reads_spec a.args ht o
      have ty := typed_inst o hf hT hc
      have hv : ∃ v, got F T a.op a.ty a.tys (a.args.map (opnd F T f.env)) = .val v := by
        rw [Bool.or_eq_true] at hk
        rcases hk with h1 | h1
        · obtain ⟨v, hv⟩ := seen_spec g.grown.fit h1
          exact ⟨v, by rw [g.grown.evals] at hv; exact hv⟩
        · obtain ⟨v, hv⟩ := clear_spec g.grown.fit (own_spec g.half hf hT) g.grown.uptos (fun h => by rw [g.grown.evals]; exact ty h) h1
          exact ⟨v, by rw [g.grown.evals] at hv; exact hv⟩
      obtain ⟨v, hv⟩ := hv
      obtain ⟨χ, m⟩ := settle_spec g.grown.fit g.half hp g.grown.uptos g.grown.evals ty hv hs
      exact ⟨v, χ, hv, m.after_reads g⟩
    · cases hs
  · cases hs

def bindTm (ps : List (Vid × Ty)) (ts : List Tm) (e : Std.TreeMap Vid Tm) : Std.TreeMap Vid Tm :=
  (ps.zip ts).foldl (fun e p => e.insert p.1.1 p.2) e

theorem bindTm_spec : ∀ (ps : List (Vid × Ty)) (ts : List Tm) {σ : Std.TreeMap Vid Tm} {e : Env}, Tm.uptos n ts = true →
    (∀ (v : Vid) (t : Tm), σ[v]? = some t → t.upto n = true ∧ e.val v = t.eval F T φ) →
    ∀ (v : Vid) (t : Tm), (bindTm ps ts σ)[v]? = some t → t.upto n = true ∧ (bind ps (Tm.evals F T φ ts) e).val v = t.eval F T φ
  | [], _, _, _, _, h => by simpa [bindTm, bind] using h
  | _ :: _, [], _, _, _, h => by simpa [bindTm, bind, Tm.evals] using h
  | p :: ps, t :: ts, σ, e, hu, h => by
    simp only [Tm.uptos, Bool.and_eq_true] at hu
    have := bindTm_spec ps ts (σ := σ.insert p.1 t) (e := e.insert p.1 (t.eval F T φ)) hu.2 (fun v s hs => by
      simp only [Std.TreeMap.getElem?_insert] at hs
      rw [Env.val_insert]
      split at hs
      · rename_i c; cases Nat.compare_eq_eq.mp c; cases hs; rw [ite_eq_left rfl]; exact ⟨hu.1, rfl⟩
      · rename_i c; rw [ite_eq_right fun e => c (Nat.compare_eq_eq.mpr e)]; exact h v s hs)
    simpa [bindTm, bind, Tm.evals] using this

def Half.jump (T : Tables) (tab : Tab) (h : Half) (t : Target) : Option (Tab × Half) :=
  match h.body[t.blk]? with
  | some b =>
    let r := h.reads T tab t.args
    some (r.1, { r.2.1 with blk := t.blk, pos := 0, env := bindTm b.params r.2.2 r.2.1.env })
  | none => none

theorem jump_spec {t : Target} {b : Block} (ht : Fit F T tab φ) (o : HalfOk F T M tab.size φ h f)
    (hb : M.block? f.fn t.blk = some b) : ∃ tab' h' ψ, h.jump T tab t = some (tab', h') ∧
      Moved F T M tab φ h tab' h' (f.goto F T t b) ψ := by
  rw [o.block] at hb
  obtain ⟨ψ, g⟩ := reads_spec t.args ht o
  refine ⟨_, _, ψ, by unfold Half.jump; rw [hb], g.grown.fit, g.grown.agree, g.grown.size, ?_, by rw [g.same], by rw [g.same]⟩
  refine ⟨g.half.fn, rfl, rfl, g.half.body, g.half.tys, ?_⟩
  have := bindTm_spec b.params (h.reads T tab t.args).2.2 (φ := ψ) (e := f.env) g.grown.uptos g.half.env
  rw [g.grown.evals] at this
  exact this

theorem jump_block {t : Target} (hs : h.jump T tab t = some (tab', h')) : ∃ b, h.body[t.blk]? = some b := by
  unfold Half.jump at hs
  split at hs
  · exact ⟨_, by assumption⟩
  · cases hs

structure Cfg where
  tab : Tab
  top : Half
  low : List Half
  out : Half
  slots : Std.TreeMap Nat Tm
  lays : List Lay

inductive Lows (F : Fixed) (T : Tables) (M : Module) (n : Nat) (φ : Nat → Val) (rs : List Region) :
    List Half → List Frame → Prop
  | nil : Lows F T M n φ rs [] []
  | cons {h hs f fs} : HalfOk F T M n φ h f → f.slots = pickSlots h.pick rs → (hs ≠ [] → f.dest = h.dest) →
      Lows F T M n φ rs hs fs → Lows F T M n φ rs (h :: hs) (f :: fs)

theorem Lows.mono {rs : List Region} {hs : List Half} {fs : List Frame} (l : Lows F T M n φ rs hs fs) (a : Agree n φ ψ)
    (hk : n ≤ k) : Lows F T M k ψ rs hs fs := by
  induction l with
  | nil => exact .nil
  | cons h1 h2 h3 _ ih => exact .cons (h1.mono a hk) h2 h3 ih

theorem Lows.slots {rs : List Region} {hs : List Half} {fs : List Frame} (l : Lows F T M n φ rs hs fs) :
    slotsOf fs = pickSlots (hs.flatMap (·.pick)) rs := by
  induction l with
  | nil => rfl
  | cons _ h2 _ _ ih => simp only [slotsOf_cons, ih, h2, List.flatMap_cons, pickSlots, List.map_append]

def Cfg.picks (x : Cfg) : List Nat := x.top.pick ++ x.low.flatMap (·.pick)

structure Shows (K : Duo) (x : Cfg) (φ : Nat → Val) (f : Frame) (fs : List Frame) (g : Frame) : Prop where
  fit : Fit K.W.toFixed K.A.tab x.tab φ
  top : HalfOk K.W.toFixed K.A.tab K.A x.tab.size φ x.top f
  topSlots : f.slots = pickSlots x.top.pick g.slots
  topDest : x.low ≠ [] → f.dest = x.top.dest
  low : Lows K.W.toFixed K.A.tab K.A x.tab.size φ g.slots x.low fs
  out : HalfOk K.W.toFixed K.A.tab K.B x.tab.size φ x.out g
  slots : ∀ (k : Nat) (t : Tm), x.slots[k]? = some t → t.upto x.tab.size = true ∧
    ∃ r, g.slots[k]? = some r ∧ t.eval K.W.toFixed K.A.tab φ = .addr r.base
  lays : Placeds x.lays g.slots
  once : x.picks.Nodup
  within : ∀ i ∈ x.picks, i < x.lays.length

variable {K : Duo} {x : Cfg} {fs : List Frame} {g g' : Frame}

theorem Shows.moveTop (s : Shows K x φ f fs g) (m : Moved K.W.toFixed K.A.tab K.A x.tab φ x.top tab' h' f' ψ)
    (h1 : f'.slots = f.slots) (h2 : f'.dest = f.dest) : Shows K { x with tab := tab', top := h' } ψ f' fs g where
  fit := m.fit
  top := m.half
  topSlots := by rw [h1, s.topSlots, m.pick]
  topDest hl := by rw [h2, s.topDest hl, m.dest]
  low := s.low.mono m.agree m.size
  out := s.out.mono m.agree m.size
  slots k t e := by
    obtain ⟨u, r, h3, h4⟩ := s.slots k t e
    exact ⟨upto_mono m.size t u, r, h3, (Tm.eval_congr m.agree t u).symm.trans h4⟩
  lays := s.lays
  once := by have := s.once; simp only [Cfg.picks, m.pick] at this ⊢; exact this
  within := by have := s.within; simp only [Cfg.picks, m.pick] at this ⊢; exact this

theorem Shows.moveOut (s : Shows K x φ f fs g) (m : Moved K.W.toFixed K.A.tab K.B x.tab φ x.out tab' h' g' ψ)
    (h1 : g'.slots = g.slots) : Shows K { x with tab := tab', out := h' } ψ f fs g' where
  fit := m.fit
  top := s.top.mono m.agree m.size
  topSlots := by rw [h1]; exact s.topSlots
  topDest := s.topDest
  low := by rw [h1]; exact s.low.mono m.agree m.size
  out := m.half
  slots k t e := by
    obtain ⟨u, r, h3, h4⟩ := s.slots k t e
    exact ⟨upto_mono m.size t u, r, by rw [h1]; exact h3, (Tm.eval_congr m.agree t u).symm.trans h4⟩
  lays := by rw [h1]; exact s.lays
  once := s.once
  within := s.within

theorem Moved.of_read {r : Tab × Half × Tm} {v : Val} (g : Took F T M tab φ h f r v ψ) : Moved F T M tab φ h r.1 r.2.1 f ψ :=
  ⟨g.grown.fit, g.grown.agree, g.grown.size, g.half, by rw [g.same], by rw [g.same]⟩

theorem Moved.of_reads {r : Tab × Half × List Tm} {vs : List Val} (g : Tooks F T M tab φ h f r vs ψ) :
    Moved F T M tab φ h r.1 r.2.1 f ψ :=
  ⟨g.grown.fit, g.grown.agree, g.grown.size, g.half, by rw [g.same], by rw [g.same]⟩

def Good (K : Duo) (x : Cfg) (k : Nat) (i o : Bool) : Prop :=
  ∀ φ f fs g n m, Shows K x φ f fs g → K.Goal k i o (f :: fs) g n m

theorem Good.at_least {i o : Bool} (h : Good K x n i o) (hk : n ≤ k) : Good K x k i o :=
  fun φ f fs g n m s => (h φ f fs g n m s).at_least hk

end Ir
