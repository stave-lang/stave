import IrLoops.Lap
set_option autoImplicit false

namespace Ir.Loops

open Tab Duo Arms

structure Job where
  to : Addr
  src : Option Addr
  idx : Tm
  ty : Ty
  size : Nat
  lanes : Nat
deriving Repr

structure Lap where
  x : Cfg
  at_ : Nat := 0
  val : Option Tm := none

def Half.on (h : Half) : Half := { h with blk := h.blk, pos := h.pos + 1 }
def Half.give (h : Half) (v : Vid) (t : Tm) : Half := { h with blk := h.blk, pos := h.pos + 1, env := h.env.insert v t }

def quiet (J : Court) (idx : Tm) (x : Cfg) (a : Inst) : Option Cfg :=
  let r := x.top.reads J.A.tab x.tab a.args
  match known J.A.tab r.1 idx a r.2.2 with
  | some none => if a.op.pure && a.res.isNone then some (x.withTop (r.1, Half.on r.2.1)) else none
  | some (some u) => match a.res with
    | some v => if a.op.pure then let z := r.1.put u; some (x.withTop (z.1, Half.give r.2.1 v z.2)) else none
    | none => none
  | none => Arms.soloTop J x a

def stored (J : Court) (q : Job) (s : Lap) (a : Inst) : Option Lap :=
  let r := s.x.top.reads J.A.tab s.x.tab a.args
  match s.val, r.2.2 with
  | some u, [p, v] =>
    if decide (s.at_ < q.lanes) && a.res.isNone && v == u && decide (spot J.A.tab r.1 8 p = q.to.on (s.at_ * q.size)) &&
        J.A.tab.types.pointee ((a.tys.getD 0 none).getD 0) == q.ty && a.tys[1]? == some (some q.ty) && s.x.top.typed J.A.tab a.args a.tys then
      some { x := s.x.withTop (r.1, Half.on r.2.1), at_ := s.at_ + 1, val := if q.src.isSome then none else s.val }
    else none
  | _, _ => none

def loaded (J : Court) (q : Job) (s : Lap) (a : Inst) : Option Lap :=
  let r := s.x.top.reads J.A.tab s.x.tab a.args
  match s.val, q.src, a.res, r.2.2 with
  | none, some f, some v, [p] =>
    if decide (s.at_ < q.lanes) && decide (spot J.A.tab r.1 8 p = f.on (s.at_ * q.size)) && a.ty == some q.ty then
      let z := r.1.free
      some { x := s.x.withTop (z.1, Half.give r.2.1 v z.2), at_ := s.at_, val := some z.2 }
    else none
  | _, _, _, _ => none

def lapTop (J : Court) (q : Job) (s : Lap) : Option Lap :=
  match s.x.top.code with
  | some (.inl a) =>
    if a.op = .store then stored J q s a
    else if a.op = .load then loaded J q s a
    else (quiet J q.idx s.x a).map fun x => { s with x := x }
  | some (.inr e) => (goTop J s.x e).map fun x => { s with x := x }
  | none => none

def many {α : Type} (f : α → Option α) : Nat → α → Option α
  | 0, s => some s
  | n + 1, s => (f s).bind (many f n)

section
variable {J : Court} {K : Duo} {x y : Cfg} {φ : Nat → Val} {f g : Frame} {fs ss : List Frame} {n m : Mem}

def Went (K : Duo) (x y : Cfg) (φ : Nat → Val) (f : Frame) (fs : List Frame) (g : Frame) (ss : List Frame) (n : Mem) : Prop :=
  ∃ ψ f', step K.W.toFixed K.A quietly ⟨f :: fs ++ ss, n⟩ = .next ⟨f' :: fs ++ ss, n⟩ ∧ Shows K y ψ f' fs g ∧ Agree x.tab.size φ ψ ∧
    x.tab.size ≤ y.tab.size ∧ f'.slots = f.slots ∧ f'.dest = f.dest

theorem act_steps {a : Inst} {v : Option Val} {n' : Mem} {c : Choice} (hc : K.A.code f = some (.inl a)) (sa : a.op ≠ .slot)
    (h : act K.W.toFixed K.A.tab n c.fill a.op a.ty a.tys (inputs K.W.toFixed K.A f a) = .val v n') :
    step K.W.toFixed K.A c ⟨f :: fs ++ ss, n⟩ = .next ⟨f.after a.res v :: fs ++ ss, n'⟩ := by
  rw [List.cons_append, step_act hc sa, h]; rfl

theorem quiet_went (H : Fair J K) {idx : Tm} {a : Inst} (hc : x.top.code = some (.inl a)) (hs : quiet J idx x a = some y)
    (fine : f.Fine K.A) (sh : Shows K x φ f fs g) (up : idx.upto x.tab.size = true) (h0 : 0 ≤ (idx.eval K.W.toFixed K.A.tab φ).toInt) :
    Went K x y φ f fs g ss n := by
  unfold quiet at hs
  dsimp only at hs
  rw [← H.a] at hs
  obtain ⟨ψ, q⟩ := reads_spec a.args sh.fit sh.top
  have ag := q.grown.agree
  have h0' : 0 ≤ (idx.eval K.W.toFixed K.A.tab ψ).toInt := by rw [← Tm.eval_congr ag _ up]; exact h0
  have go : ∀ (hp : a.op.pure = true) {v : Option Val},
      got K.W.toFixed K.A.tab a.op a.ty a.tys (inputs K.W.toFixed K.A f a) = .val v →
      step K.W.toFixed K.A quietly ⟨f :: fs ++ ss, n⟩ = .next ⟨f.after a.res v :: fs ++ ss, n⟩ := fun hp v hv =>
    act_steps (sh.top.code.trans hc) (Op.pure_slot hp) (by rw [act_pure hp, hv]; rfl)
  split at hs
  · rename_i hk
    split at hs
    · rename_i hp
      rw [Bool.and_eq_true, Option.isNone_iff_eq_none] at hp
      cases hs
      have hv := (known_spec q.grown.fit h0' hk).1
      rw [q.grown.evals] at hv
      refine ⟨ψ, _, go hp.1 hv, sh.moveTop (tab' := _) (h' := Half.on _) ⟨q.grown.fit, ag, q.grown.size, ?_, ?_, ?_⟩ rfl rfl, ag, q.grown.size, rfl, rfl⟩
      · rw [hp.2]; exact q.half.go _ _ (by simp only [Frame.after, Env.set, q.half.blk, q.half.pos])
      · show (Half.on _).pick = _; unfold Half.on; rw [q.same]
      · show (Half.on _).dest = _; unfold Half.on; rw [q.same]
    · cases hs
  · rename_i u hk
    split at hs
    · rename_i v hr
      split at hs
      · rename_i hp
        cases hs
        obtain ⟨hv, hu⟩ := known_spec q.grown.fit h0' hk
        rw [q.grown.evals] at hv
        obtain ⟨χ, z⟩ := put_spec u q.grown.fit (hu u rfl)
        have ag2 := ag.trans z.agree q.grown.size
        have sz := Nat.le_trans q.grown.size z.size
        refine ⟨χ, _, go hp hv, sh.moveTop (tab' := _) (h' := Half.give _ v _) ⟨z.fit, ag2, sz, ?_, ?_, ?_⟩ rfl rfl, ag2, sz, rfl, rfl⟩
        · exact (q.half.mono z.agree z.size).assign z.upto z.eval (by simp only [hr, Option.map_some, Frame.after, Env.set, q.half.blk, q.half.pos])
        · show (Half.give _ v _).pick = _; unfold Half.give; rw [q.same]
        · show (Half.give _ v _).dest = _; unfold Half.give; rw [q.same]
      · cases hs
    · cases hs
  · unfold Arms.soloTop at hs
    simp only [Option.map_eq_some_iff] at hs
    obtain ⟨⟨tab', h'⟩, h1, h2⟩ := hs
    rw [← H.a] at h1 h2
    obtain ⟨hp, v, χ, h3, h4⟩ := Arms.solo_spec sh.fit sh.top fine rfl hc h1
    have mv := tidy_moved H.good (d := a.res) (r := (tab', h')) h4
    cases h2
    exact ⟨χ, _, go hp h3, sh.moveTop mv rfl rfl, mv.agree, mv.size, rfl, rfl⟩

theorem jump_went (H : Fits J.toJudge K) {e : Term} (hc : x.top.code = some (.inr e)) (hs : goTop J x e = some y)
    (sh : Shows K x φ f fs g) : Went K x y φ f fs g ss n := by
  unfold goTop at hs
  dsimp only at hs
  rw [← H.a] at hs
  obtain ⟨ψ, m1, h1⟩ := way_spec sh.fit sh.top e
  split at hs
  · rename_i t ht
    simp only [Option.map_eq_some_iff] at hs
    obtain ⟨r, hr, rfl⟩ := hs
    obtain ⟨b, hb⟩ := jump_block hr
    have hb' : K.A.block? f.fn t.blk = some b := (m1.half.block _).trans hb
    obtain ⟨tab', h', χ, h2, m2⟩ := jump_spec m1.fit m1.half hb'
    rw [h2] at hr
    cases hr
    have mv := m1.trans m2
    refine ⟨χ, f.goto K.W.toFixed K.A.tab t b, ?_, sh.moveTop mv rfl rfl, mv.agree, mv.size, rfl, rfl⟩
    rw [List.cons_append, step_term (sh.top.code.trans hc), stepTerm_pick (h1 t ht), jump_some hb']; rfl
  · cases hs

end

structure Work (K : Duo) where
  q : Job
  ss : List Frame
  fs : List Frame
  g : Frame
  f0 : Frame
  m : Mem
  n0 : Mem
  to : Word
  src : Word
  raw : Raw
  cs : Nat → Cells

namespace Work

variable {K : Duo} (w : Work K)

def lane (a : Word) (l : Nat) : Word := a + BitVec.ofNat 64 (l * w.q.size)

def laid (i : Nat) : Mem := Loops.laid (w.lane w.to) w.cs w.m i

structure Copies : Prop where
  cells : ∀ l < w.q.lanes, w.cs l = Ir.cells (w.raw.at (l * w.q.size) w.q.size)
  from_ : ∀ l < w.q.lanes, ∀ j < w.q.size, ∀ b, w.m.byte (w.lane w.src l + BitVec.ofNat 64 j) = some b → w.raw (l * w.q.size + j) = b
  apart : ∀ i < w.q.lanes, ∀ l < i, ∀ j < w.q.size, ∀ k < w.q.size,
    w.lane w.src i + BitVec.ofNat 64 j ≠ w.lane w.to l + BitVec.ofNat 64 k

structure Ok : Prop where
  whole : whole K.A.tab.types w.q.ty = true
  size : (K.A.tab.types.lay w.q.ty).size = w.q.size
  copies : w.q.src.isSome = true → w.Copies

structure Held (s : Lap) (φ : Nat → Val) (f : Frame) (n : Mem) : Prop where
  shows : Shows K s.x φ f w.fs w.g
  less : n.Less (w.laid s.at_)
  live : n.live = w.n0.live
  come : Reached K.W K.A ⟨f :: w.fs ++ w.ss, n⟩
  toUp : w.q.to.upto s.x.tab.size = true
  toIs : w.q.to.word K.W.toFixed K.A.tab φ = w.to
  srcUp : ∀ p, w.q.src = some p → p.upto s.x.tab.size = true
  srcIs : ∀ p, w.q.src = some p → p.word K.W.toFixed K.A.tab φ = w.src
  idxUp : w.q.idx.upto s.x.tab.size = true
  idxIs : 0 ≤ (w.q.idx.eval K.W.toFixed K.A.tab φ).toInt
  valUp : ∀ u, s.val = some u → u.upto s.x.tab.size = true
  valIs : ∀ u, s.val = some u → K.A.tab.types.ok w.q.ty (u.eval K.W.toFixed K.A.tab φ) →
    ∀ l, s.at_ ≤ l → l < w.q.lanes → (w.q.src.isSome = true → l = s.at_) →
      K.A.tab.types.store w.q.ty (u.eval K.W.toFixed K.A.tab φ) = w.cs l
  valRead : ∀ u, s.val = some u → w.q.src.isSome = true → w.n0.reach (w.lane w.src s.at_) w.q.size false = none
  wrote : ∀ l < s.at_, w.n0.reach (w.lane w.to l) w.q.size true = none
  read : w.q.src.isSome = true → ∀ l < s.at_, w.n0.reach (w.lane w.src l) w.q.size false = none
  slots : f.slots = w.f0.slots
  dest : f.dest = w.f0.dest

variable {w}

theorem Held.fine (H : K.Sane) {s : Lap} {φ : Nat → Val} {f : Frame} {n : Mem} (h : w.Held s φ f n) : f.Fine K.A :=
  (H.fineA.at h.come).2 f rfl

theorem Held.went {s : Lap} {φ : Nat → Val} {f : Frame} {n : Mem} {y : Cfg} (h : w.Held s φ f n) (k : Went K s.x y φ f w.fs w.g w.ss n) :
    ∃ ψ f', Step K.W K.A ⟨f :: w.fs ++ w.ss, n⟩ [] ⟨f' :: w.fs ++ w.ss, n⟩ ∧ w.Held { s with x := y } ψ f' n := by
  obtain ⟨ψ, f', h1, h2, ag, sz, e1, e2⟩ := k
  have st := Step.silent (W := K.W) h1
  refine ⟨ψ, f', st, ?_⟩
  have same : ∀ u : Tm, u.upto s.x.tab.size = true → u.eval K.W.toFixed K.A.tab ψ = u.eval K.W.toFixed K.A.tab φ :=
    fun u hu => (Tm.eval_congr ag u hu).symm
  exact {
    shows := h2, less := h.less, live := h.live, come := h.come.step st
    toUp := Addr.upto_mono sz h.toUp
    toIs := by rw [← Addr.congr ag h.toUp]; exact h.toIs
    srcUp := fun p e => Addr.upto_mono sz (h.srcUp p e)
    srcIs := fun p e => by rw [← Addr.congr ag (h.srcUp p e)]; exact h.srcIs p e
    idxUp := upto_mono sz _ h.idxUp
    idxIs := by rw [same _ h.idxUp]; exact h.idxIs
    valUp := fun u e => upto_mono sz _ (h.valUp u e)
    valIs := fun u e => by rw [same _ (h.valUp u e)]; exact h.valIs u e
    valRead := h.valRead, wrote := h.wrote, read := h.read
    slots := e1.trans h.slots, dest := e2.trans h.dest }

theorem wrong_by {s : State} {c : Choice} {v : Wrong} (h : step K.W.toFixed K.A c s = .fin (.wrong v)) : WrongBy K.W K.A s [] :=
  ⟨[], v, List.prefix_refl _, _, c, .here _, h⟩

theorem Held.stored {J : Court} (H : Fair J K) (ok : w.Ok) {s s' : Lap} {φ : Nat → Val} {f : Frame} {n : Mem} {a : Inst}
    (h : w.Held s φ f n) (hc : s.x.top.code = some (.inl a)) (ho : a.op = .store) (hs : Loops.stored J w.q s a = some s') :
    WrongBy K.W K.A ⟨f :: w.fs ++ w.ss, n⟩ [] ∨
      ∃ ψ f' n', Step K.W K.A ⟨f :: w.fs ++ w.ss, n⟩ [] ⟨f' :: w.fs ++ w.ss, n'⟩ ∧ w.Held s' ψ f' n' := by
  unfold Loops.stored at hs
  dsimp only at hs
  rw [← H.a] at hs
  obtain ⟨ψ, r⟩ := reads_spec a.args h.shows.fit h.shows.top
  have ag := r.grown.agree
  have sz := r.grown.size
  split at hs
  · rename_i u p v hu hr
    split at hs
    · rename_i hk
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Option.isNone_iff_eq_none] at hk
      obtain ⟨⟨⟨⟨⟨⟨lt, res⟩, rfl⟩, sp⟩, pt⟩, t1⟩, ty⟩ := hk
      cases hs
      have hc' := h.shows.top.code.trans hc
      have ev := r.grown.evals
      have up := r.grown.uptos
      rw [hr] at ev up
      have hin : inputs K.W.toFixed K.A f a = [p.eval K.W.toFixed K.A.tab ψ, v.eval K.W.toFixed K.A.tab ψ] := ev.symm
      have wh : (p.eval K.W.toFixed K.A.tab ψ).word = w.lane w.to s.at_ := by
        rw [← spot_spec r.grown.fit 8 p, sp, Addr.on_word, ← Addr.congr ag h.toUp, h.toIs]; rfl
      have okv : K.A.tab.types.ok w.q.ty (v.eval K.W.toFixed K.A.tab φ) := by
        have := typed_inst h.shows.top (h.fine H.sane) rfl hc ty 1 w.q.ty (v.eval K.W.toFixed K.A.tab ψ) t1 (by
          rw [show a.args.map (opnd K.W.toFixed K.A.tab f.env) = _ from hin]; rfl)
        rwa [← Tm.eval_congr ag v (h.valUp v hu)] at this
      have cs : K.A.tab.types.store w.q.ty (v.eval K.W.toFixed K.A.tab ψ) = w.cs s.at_ := by
        rw [← Tm.eval_congr ag v (h.valUp v hu)]
        exact h.valIs v hu okv s.at_ (Nat.le_refl _) lt fun _ => rfl
      have ha : act K.W.toFixed K.A.tab n (fun _ => 0) a.op a.ty a.tys (inputs K.W.toFixed K.A f a) =
          storeAt K.A.tab.types n (w.lane w.to s.at_) w.q.ty (v.eval K.W.toFixed K.A.tab ψ) := by
        rw [ho, act_store, hin, ← pt]
        simp only [List.getD_cons_zero, List.getD_cons_succ, wh]
      unfold storeAt at ha
      rw [ok.size] at ha
      have sa : a.op ≠ .slot := by rw [ho]; exact fun h => by cases h
      split at ha
      · rename_i e he
        refine .inl (wrong_by (c := quietly) (v := e) ?_)
        rw [List.cons_append, step_act hc' sa]
        show stepAct _ _ _ _ _ _ (act K.W.toFixed K.A.tab n (fun _ => 0) a.op a.ty a.tys (inputs K.W.toFixed K.A f a)) = _
        rw [ha]; rfl
      · rename_i he
        have st := Step.silent (W := K.W) (act_steps (c := quietly) (fs := w.fs) (ss := w.ss) hc' sa ha)
        rw [cs] at st
        refine .inr ⟨ψ, _, _, st, ?_⟩
        have he' : w.n0.reach (w.lane w.to s.at_) w.q.size true = none := by rw [← reach_live h.live]; exact he
        exact {
          shows := h.shows.moveTop (tab' := _) (h' := Half.on _) ⟨r.grown.fit, ag, sz, by
              rw [res]; exact r.half.go _ _ (by simp only [Frame.after, Env.set, r.half.blk, r.half.pos]),
            by show (Half.on _).pick = _; unfold Half.on; rw [r.same], by show (Half.on _).dest = _; unfold Half.on; rw [r.same]⟩ rfl rfl
          less := Mem.write_less h.less _ _
          live := (Mem.write_live _ _ _).trans h.live
          come := h.come.step st
          toUp := Addr.upto_mono sz h.toUp
          toIs := by rw [← Addr.congr ag h.toUp]; exact h.toIs
          srcUp := fun p e => Addr.upto_mono sz (h.srcUp p e)
          srcIs := fun p e => by rw [← Addr.congr ag (h.srcUp p e)]; exact h.srcIs p e
          idxUp := upto_mono sz _ h.idxUp
          idxIs := by rw [← Tm.eval_congr ag _ h.idxUp]; exact h.idxIs
          valUp := fun u e => by
            dsimp only at e
            split at e
            · cases e
            · exact upto_mono sz _ (h.valUp u e)
          valIs := fun u e k l l1 l2 l3 => by
            dsimp only at e l1 l3
            split at e
            · cases e
            · rename_i no
              rw [← Tm.eval_congr ag u (h.valUp u e)] at k ⊢
              exact h.valIs u e k l (by omega) l2 fun y => absurd y no
          valRead := fun u e k => by
            dsimp only at e
            rw [ite_eq_left k] at e; cases e
          wrote := fun l hl => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | rfl
            · exact h.wrote l hl
            · exact he'
          read := fun k l hl => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | rfl
            · exact h.read k l hl
            · exact h.valRead v hu k
          slots := h.slots
          dest := h.dest }
    · cases hs
  · cases hs

theorem Held.loaded {J : Court} (H : Fair J K) (ok : w.Ok) {s s' : Lap} {φ : Nat → Val} {f : Frame} {n : Mem} {a : Inst}
    (h : w.Held s φ f n) (hc : s.x.top.code = some (.inl a)) (ho : a.op = .load) (hs : Loops.loaded J w.q s a = some s') :
    WrongBy K.W K.A ⟨f :: w.fs ++ w.ss, n⟩ [] ∨
      ∃ ψ f' n', Step K.W K.A ⟨f :: w.fs ++ w.ss, n⟩ [] ⟨f' :: w.fs ++ w.ss, n'⟩ ∧ w.Held s' ψ f' n' := by
  unfold Loops.loaded at hs
  dsimp only at hs
  rw [← H.a] at hs
  obtain ⟨ψ, r⟩ := reads_spec a.args h.shows.fit h.shows.top
  split at hs
  · rename_i fr v p hu hf res hr
    split at hs
    · rename_i hk
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hk
      obtain ⟨⟨lt, sp⟩, ty⟩ := hk
      cases hs
      have cp : w.q.src.isSome = true := by rw [hf]; rfl
      obtain ⟨c1, c2, c3⟩ := ok.copies cp
      have hc' := h.shows.top.code.trans hc
      have ev := r.grown.evals
      rw [hr] at ev
      have hin : inputs K.W.toFixed K.A f a = [p.eval K.W.toFixed K.A.tab ψ] := ev.symm
      have wh : (p.eval K.W.toFixed K.A.tab ψ).word = w.lane w.src s.at_ := by
        rw [← spot_spec r.grown.fit 8 p, sp, Addr.on_word, ← Addr.congr r.grown.agree (h.srcUp fr hf), h.srcIs fr hf]; rfl
      have ha : ∀ fill, act K.W.toFixed K.A.tab n fill a.op a.ty a.tys (inputs K.W.toFixed K.A f a) =
          loadAt K.A.tab.types n fill (w.lane w.src s.at_) w.q.ty := fun fill => by
        rw [ho, act_load, hin, ty]
        simp only [List.getD_cons_zero, wh, Option.getD_some]
      have sa : a.op ≠ .slot := by rw [ho]; exact fun h => by cases h
      let c : Choice := ⟨false, [], fun j => w.raw (s.at_ * w.q.size + j)⟩
      have ha := ha c.fill
      unfold loadAt at ha
      rw [ok.size] at ha
      split at ha
      · rename_i e he
        refine .inl (wrong_by (c := c) (v := e) ?_)
        rw [List.cons_append, step_act hc' sa]
        show stepAct _ _ _ _ _ _ (act K.W.toFixed K.A.tab n c.fill a.op a.ty a.tys (inputs K.W.toFixed K.A f a)) = _
        rw [ha]; rfl
      · rename_i he
        have st := Step.silent (W := K.W) (act_steps (c := c) (fs := w.fs) (ss := w.ss) hc' sa ha)
        generalize hz : K.A.tab.types.load w.q.ty (n.raw (w.lane w.src s.at_) c.fill) = z at st
        obtain ⟨χ, e⟩ := free_spec r.grown.fit z
        have ag := r.grown.agree.trans e.agree r.grown.size
        have sz := Nat.le_trans r.grown.size e.size
        have cs : K.A.tab.types.store w.q.ty z = w.cs s.at_ := by
          rw [← hz, store_load ok.whole, ok.size, c1 _ lt]
          refine congrArg Ir.cells (List.map_congr_left fun j hj => ?_)
          have hj := List.mem_range.mp hj
          rw [Nat.zero_add]
          unfold Mem.raw
          cases hb : n.byte (w.lane w.src s.at_ + BitVec.ofNat 64 j) with
          | none => rfl
          | some b =>
            have h1 := h.less.1 _ _ hb
            unfold Work.laid at h1
            rw [laid_byte _ _ _ _ _ fun l hl k hk => c3 _ lt l hl j hj k (by
              rw [c1 l (Nat.lt_trans hl lt)] at hk; simpa [Ir.cells, at_length] using hk)] at h1
            exact (c2 _ lt j hj b h1).symm
        refine .inr ⟨χ, _, _, st, ?_⟩
        exact {
          shows := h.shows.moveTop (tab' := _) (h' := Half.give _ v _) ⟨e.fit, ag, sz, by
              rw [res]; exact (r.half.mono e.agree e.size).assign e.upto e.eval (by simp only [Frame.after, Env.set, r.half.blk, r.half.pos]),
            by show (Half.give _ v _).pick = _; unfold Half.give; rw [r.same],
            by show (Half.give _ v _).dest = _; unfold Half.give; rw [r.same]⟩ rfl rfl
          less := h.less
          live := h.live
          come := h.come.step st
          toUp := Addr.upto_mono sz h.toUp
          toIs := by rw [← Addr.congr ag h.toUp]; exact h.toIs
          srcUp := fun p e => Addr.upto_mono sz (h.srcUp p e)
          srcIs := fun p e => by rw [← Addr.congr ag (h.srcUp p e)]; exact h.srcIs p e
          idxUp := upto_mono sz _ h.idxUp
          idxIs := by rw [← Tm.eval_congr ag _ h.idxUp]; exact h.idxIs
          valUp := fun u i => by cases i; exact e.upto
          valIs := fun u i _ l _ _ l3 => by cases i; rw [e.eval, l3 cp]; exact cs
          valRead := fun u i _ => by rw [← reach_live h.live]; exact he
          wrote := h.wrote
          read := h.read
          slots := h.slots
          dest := h.dest }
    · cases hs
  · cases hs

theorem Held.lap {J : Court} (H : Fair J K) (ok : w.Ok) {s s' : Lap} {φ : Nat → Val} {f : Frame} {n : Mem}
    (h : w.Held s φ f n) (hs : lapTop J w.q s = some s') :
    WrongBy K.W K.A ⟨f :: w.fs ++ w.ss, n⟩ [] ∨
      ∃ ψ f' n', Step K.W K.A ⟨f :: w.fs ++ w.ss, n⟩ [] ⟨f' :: w.fs ++ w.ss, n'⟩ ∧ w.Held s' ψ f' n' := by
  unfold lapTop at hs
  split at hs
  · rename_i a hc
    split at hs
    · rename_i ho; exact h.stored H ok hc ho hs
    · split at hs
      · rename_i ho; exact h.loaded H ok hc ho hs
      · simp only [Option.map_eq_some_iff] at hs
        obtain ⟨y, hy, rfl⟩ := hs
        obtain ⟨ψ, f', h1, h2⟩ := h.went (quiet_went H hc hy (h.fine H.sane) h.shows h.idxUp h.idxIs)
        exact .inr ⟨ψ, f', n, h1, h2⟩
  · rename_i e hc
    simp only [Option.map_eq_some_iff] at hs
    obtain ⟨y, hy, rfl⟩ := hs
    obtain ⟨ψ, f', h1, h2⟩ := h.went (jump_went H.toFits hc hy h.shows)
    exact .inr ⟨ψ, f', n, h1, h2⟩
  · cases hs

theorem Held.laps {J : Court} (H : Fair J K) (ok : w.Ok) : ∀ (c : Nat) {s s' : Lap} {φ : Nat → Val} {f : Frame} {n : Mem},
    w.Held s φ f n → many (lapTop J w.q) c s = some s' →
    WrongBy K.W K.A ⟨f :: w.fs ++ w.ss, n⟩ [] ∨
      ∃ ψ f' n', Runs K.W K.A ⟨f :: w.fs ++ w.ss, n⟩ [] ⟨f' :: w.fs ++ w.ss, n'⟩ ∧ w.Held s' ψ f' n'
  | 0, s, s', φ, f, n, h, hs => by cases hs; exact .inr ⟨φ, f, n, .here _, h⟩
  | c + 1, s, s', φ, f, n, h, hs => by
    simp only [many, Option.bind_eq_some_iff] at hs
    obtain ⟨z, h1, h2⟩ := hs
    rcases h.lap H ok h1 with hw | ⟨ψ, f', n', st, h'⟩
    · exact .inl hw
    · rcases h'.laps H ok c h2 with hw | ⟨χ, f2, n2, r, h3⟩
      · exact .inl (by simpa using hw.pre (Runs.one st))
      · exact .inr ⟨χ, f2, n2, by simpa using Runs.more st r, h3⟩

theorem Held.done {J : Court} (H : Fair J K) (ok : w.Ok) {c : Nat} {s s' : Lap} {φ : Nat → Val} {f : Frame} {n : Mem}
    (h : w.Held s φ f n) (hs : many (lapTop J w.q) (c + 1) s = some s') :
    WrongBy K.W K.A ⟨f :: w.fs ++ w.ss, n⟩ [] ∨
      ∃ ψ f' n', Plus K.W K.A ⟨f :: w.fs ++ w.ss, n⟩ ⟨f' :: w.fs ++ w.ss, n'⟩ ∧ w.Held s' ψ f' n' := by
  simp only [many, Option.bind_eq_some_iff] at hs
  obtain ⟨z, h1, h2⟩ := hs
  rcases h.lap H ok h1 with hw | ⟨ψ, f', n', st, h'⟩
  · exact .inl hw
  · rcases h'.laps H ok c h2 with hw | ⟨χ, f2, n2, r, h3⟩
    · exact .inl (by simpa using hw.pre (Runs.one st))
    · exact .inr ⟨χ, f2, n2, ⟨_, st, r⟩, h3⟩

end Work

end Ir.Loops
