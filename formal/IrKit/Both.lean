import IrKit.Solo
set_option autoImplicit false

namespace Ir

open Tab Duo

variable {J : Judge} {K : Duo} {x x' : Cfg} {n m : Mem} {k : Nat} {i o : Bool} {φ : Nat → Val} {f g : Frame} {fs : List Frame}

def Half.put (h : Half) (d : Option Vid) (t : Tm) : Half :=
  match d with
  | some r => { h with blk := h.blk, pos := h.pos + 1, env := h.env.insert r t }
  | none => { h with blk := h.blk, pos := h.pos + 1 }

def Frame.put (f : Frame) (d : Option Vid) (w : Val) : Frame :=
  match d with
  | some r => { f with pos := f.pos + 1, env := f.env.insert r w }
  | none => { f with pos := f.pos + 1 }

theorem Frame.after_put {f : Frame} {d : Option Vid} {v : Option Val} (h : d = none ∨ v.isSome) :
    f.after d v = f.put d (v.getD (.int 0)) := by
  cases d with
  | none => rfl
  | some r => cases v with
    | some v => rfl
    | none => simp at h

def gaveVal (st : Bool) (v : Option Val) : Val :=
  if st then (match v with | some v => .int ((IT.mk false 64).wrap v.toInt) | none => .int 0) else v.getD (.int 0)

theorem Frame.gave_put {f : Frame} {d : Option Vid} {st : Bool} {v : Option Val} :
    (f.after none none).gave (Ir.dest d st) v = f.put d (gaveVal st v) := by
  cases d <;> cases st <;> rfl

theorem HalfOk.put {F : Fixed} {T : Tables} {M : Module} {n : Nat} {φ : Nat → Val} {h : Half} {f : Frame}
    (o : HalfOk F T M n φ h f) (d : Option Vid) {t : Tm} {w : Val} (h1 : t.upto n = true) (h2 : t.eval F T φ = w) :
    HalfOk F T M n φ (h.put d t) (f.put d w) := by
  cases d with
  | none => exact o.go _ _ (by simp only [Frame.put, o.blk, o.pos])
  | some r => exact o.assign h1 h2 (by simp only [Frame.put, o.blk, o.pos])

def Cfg.stamp (x : Cfg) (d e : Option Vid) : Cfg :=
  let v := x.tab.free
  { x with tab := v.1, top := x.top.put d v.2, out := x.out.put e v.2 }

theorem Half.put_pick (h : Half) (d : Option Vid) (t : Tm) : (h.put d t).pick = h.pick := by cases d <;> rfl
theorem Half.put_dest (h : Half) (d : Option Vid) (t : Tm) : (h.put d t).dest = h.dest := by cases d <;> rfl
theorem Frame.put_slots (f : Frame) (d : Option Vid) (w : Val) : (f.put d w).slots = f.slots := by cases d <;> rfl
theorem Frame.put_dest (f : Frame) (d : Option Vid) (w : Val) : (f.put d w).dest = f.dest := by cases d <;> rfl

theorem Shows.stamp (s : Shows K x φ f fs g) (d e : Option Vid) (w : Val) :
    ∃ ψ, Shows K (x.stamp d e) ψ (f.put d w) fs (g.put e w) := by
  obtain ⟨ψ, v⟩ := free_spec s.fit w
  have s1 := s.moveTop (f' := f.put d w) (tab' := x.tab.free.1) (h' := x.top.put d x.tab.free.2) (ψ := ψ)
    ⟨v.fit, v.agree, v.size, (s.top.mono v.agree v.size).put d v.upto v.eval, x.top.put_pick _ _, x.top.put_dest _ _⟩
    (f.put_slots _ _) (f.put_dest _ _)
  exact ⟨ψ, s1.moveOut (g' := g.put e w) (tab' := x.tab.free.1) (h' := x.out.put e x.tab.free.2) (ψ := ψ)
    ⟨v.fit, fun _ _ => rfl, Nat.le_refl _, s1.out.put e v.upto v.eval, x.out.put_pick _ _, x.out.put_dest _ _⟩ (g.put_slots _ _)⟩

def Cfg.stampTop (x : Cfg) (d : Option Vid) : Cfg :=
  let v := x.tab.free
  { x with tab := v.1, top := x.top.put d v.2 }

theorem Shows.stampTop (s : Shows K x φ f fs g) (d : Option Vid) (w : Val) : ∃ ψ, Shows K (x.stampTop d) ψ (f.put d w) fs g := by
  obtain ⟨ψ, v⟩ := free_spec s.fit w
  exact ⟨ψ, s.moveTop (f' := f.put d w) (tab' := x.tab.free.1) (h' := x.top.put d x.tab.free.2) (ψ := ψ)
    ⟨v.fit, v.agree, v.size, (s.top.mono v.agree v.size).put d v.upto v.eval, x.top.put_pick _ _, x.top.put_dest _ _⟩
    (f.put_slots _ _) (f.put_dest _ _)⟩

def Op.drops : Op → Bool | .load | .threadBlock => true | _ => false

theorem act_drops {op : Op} (h : op.drops = true) (F : Fixed) (T : Tables) (m : Mem) (fill : Raw) (ty : Option Ty)
    (tys : List (Option Ty)) (as : List Val) :
    (∃ v, act F T m fill op ty tys as = .val (some v) m) ∨ ∃ w, act F T m fill op ty tys as = .wrong w := by
  cases op <;> first | (cases h; done) | skip
  · show (∃ v, loadAt _ _ _ _ _ = _) ∨ ∃ w, loadAt _ _ _ _ _ = _
    unfold loadAt
    split
    · exact .inr ⟨_, rfl⟩
    · exact .inl ⟨_, rfl⟩
  · show (∃ v, (if T.selfThread then loadAt _ _ _ _ _ else _) = _) ∨ ∃ w, (if T.selfThread then loadAt _ _ _ _ _ else _) = _
    split
    · unfold loadAt
      split
      · exact .inr ⟨_, rfl⟩
      · exact .inl ⟨_, rfl⟩
    · exact .inl ⟨_, rfl⟩

def dropTop (x : Cfg) (a : Inst) : Option Cfg := if a.op.drops then some (x.stampTop a.res) else none

theorem dropTop_good {a : Inst} (hc : x.top.code = some (.inl a)) (hs : dropTop x a = some x') (next : Good K x' k true o) :
    Good K x (k + 1) i o := by
  intro φ f fs g n m sh
  unfold dropTop at hs
  split at hs
  · rename_i hd
    cases hs
    have ne : a.op ≠ .slot := by rintro e; rw [e] at hd; cases hd
    rcases act_drops hd K.W.toFixed K.A.tab n (fun _ => 0) a.ty a.tys (inputs K.W.toFixed K.A f a) with ⟨v, hv⟩ | ⟨w, hw⟩
    · refine Goal.skipIn (sh.top.code.trans hc) ne hv ?_
      obtain ⟨ψ, s⟩ := sh.stampTop a.res v
      rw [Frame.after_put (.inr rfl)]
      exact next ψ _ fs g n m s
    · exact Goal.wrongIn (sh.top.code.trans hc) ne hw
  · cases hs

def Op.blind : Op → Bool
  | .callInd | .callOnStack | .prefetch _ | .fenceStream | .load | .setThreadBlock | .copyBytes | .fillBytes | .sys _ => true
  | _ => false

theorem act_blind {op : Op} (h : op.blind = true) (F : Fixed) (T : Tables) (m : Mem) (fill : Raw) (ty : Option Ty)
    (tys us : List (Option Ty)) (as : List Val) : act F T m fill op ty tys as = act F T m fill op ty us as := by
  cases op <;> first | rfl | (cases h; done)

def alike (T : Tables) (op op' : Op) (ty ty' : Option Ty) (tys us : List (Option Ty)) : Bool :=
  decide (op = op') && decide (ty = ty') &&
    (decide (tys = us) || op.blind || (op.pure && decide (slim T.types op ty tys = slim T.types op' ty' us)))

theorem alike_act {T : Tables} {op op' : Op} {ty ty' : Option Ty} {tys us : List (Option Ty)}
    (h : alike T op op' ty ty' tys us = true) (F : Fixed) (m : Mem) (fill : Raw) (as : List Val) :
    act F T m fill op ty tys as = act F T m fill op' ty' us as := by
  simp only [alike, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, (h3 | h3) | ⟨h3, h4⟩⟩ := h
  · rw [h1, h2, h3]
  · rw [h1, h2]; exact act_blind (h1 ▸ h3) F T m fill ty' tys us as
  · rw [act_pure h3, act_pure (h1 ▸ h3), ← got_slim F T op, ← got_slim F T op', h4, h1]

structure Pairs where
  x : Cfg
  as : List Tm
  bs : List Tm

def readBoth (fs : List Form) (T : Tables) (x : Cfg) (a b : Inst) : Option Pairs :=
  let r := x.top.reads T x.tab a.args
  let q := x.out.reads T r.1 b.args
  let u := formOf fs T q.1 a r.2.2
  let v := formOf fs T u.1 b q.2.2
  if alike T a.op b.op a.ty b.ty u.2.1 v.2.1 && Tm.sames u.2.2 v.2.2 then
    some ⟨{ x with tab := v.1, top := r.2.1, out := q.2.1 }, r.2.2, q.2.2⟩ else none

theorem Shows.moveTab (s : Shows K x φ f fs g) {tab : Tab} {ψ : Nat → Val} (h1 : Fit K.W.toFixed K.A.tab tab ψ)
    (h2 : Agree x.tab.size φ ψ) (h3 : x.tab.size ≤ tab.size) : Shows K { x with tab := tab } ψ f fs g :=
  s.moveTop (h' := x.top) ⟨h1, h2, h3, s.top.mono h2 h3, rfl, rfl⟩ rfl rfl

theorem readBoth_spec (H : K.Sane) {F : List Form} {a b : Inst} {p : Pairs} (sh : Shows K x φ f fs g)
    (hs : readBoth F K.A.tab x a b = some p) :
    ∃ ψ, Shows K p.x ψ f fs g ∧ Tm.uptos p.x.tab.size p.as = true ∧ Tm.uptos p.x.tab.size p.bs = true ∧
      Tm.evals K.W.toFixed K.A.tab ψ p.as = inputs K.W.toFixed K.A f a ∧
      Tm.evals K.W.toFixed K.A.tab ψ p.bs = inputs K.W.toFixed K.B g b ∧
      (∀ m fill, act K.W.toFixed K.A.tab m fill a.op a.ty a.tys (inputs K.W.toFixed K.A f a) =
        act K.W.toFixed K.B.tab m fill b.op b.ty b.tys (inputs K.W.toFixed K.B g b)) ∧ a.ty = b.ty ∧ a.op = b.op ∧
      p.x.top.code = x.top.code ∧ p.x.out.code = x.out.code := by
  unfold readBoth at hs
  dsimp only at hs
  split at hs
  · rename_i h
    cases hs
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have h2 := Tm.sames_eq h2
    obtain ⟨ψ, r⟩ := reads_spec a.args sh.fit sh.top
    have s1 := sh.moveTop (Moved.of_reads r) rfl rfl
    obtain ⟨χ, q⟩ := reads_spec b.args s1.fit s1.out
    have s2 := s1.moveOut (Moved.of_reads q) rfl
    have ua := uptos_mono q.grown.size _ r.grown.uptos
    obtain ⟨ω, u⟩ := formOf_spec F a s2.fit ua
    have s3 := s2.moveTab u.fit u.agree u.size
    obtain ⟨ξ, v⟩ := formOf_spec F b s3.fit (uptos_mono u.size _ q.grown.uptos)
    have s4 := s3.moveTab v.fit v.agree v.size
    have e1 : Tm.evals K.W.toFixed K.A.tab χ (x.top.reads K.A.tab x.tab a.args).2.2 = inputs K.W.toFixed K.A f a := by
      rw [← Tm.evals_congr q.grown.agree _ r.grown.uptos]; exact r.grown.evals
    have e2 : Tm.evals K.W.toFixed K.A.tab χ (x.out.reads K.A.tab (x.top.reads K.A.tab x.tab a.args).1 b.args).2.2 =
        inputs K.W.toFixed K.B g b := by
      rw [inputs, ← H.tab]; exact q.grown.evals
    have h3 := h1
    simp only [alike, Bool.and_eq_true, decide_eq_true_eq] at h3
    refine ⟨ξ, s4, uptos_mono (Nat.le_trans u.size v.size) _ ua, uptos_mono (Nat.le_trans u.size v.size) _ q.grown.uptos,
      ?_, ?_, fun m fill => ?_, h3.1.2, h3.1.1, ?_, ?_⟩
    · rw [← Tm.evals_congr v.agree _ (uptos_mono u.size _ ua), ← Tm.evals_congr u.agree _ ua]; exact e1
    · rw [← Tm.evals_congr v.agree _ (uptos_mono u.size _ q.grown.uptos), ← Tm.evals_congr u.agree _ q.grown.uptos]; exact e2
    · rw [← e1, ← e2, ← H.tab, u.same m fill, Tm.evals_congr u.agree _ q.grown.uptos, v.same m fill,
        Tm.evals_congr v.agree _ u.uptos, h2]
      exact alike_act h1 _ _ _ _
    · show (x.top.reads K.A.tab x.tab a.args).2.1.code = _
      rw [r.same]; rfl
    · show (x.out.reads K.A.tab (x.top.reads K.A.tab x.tab a.args).1 b.args).2.1.code = _
      rw [q.same]; rfl
  · cases hs

def Op.voiced (op : Op) (ty : Option Ty) : Bool :=
  match op with
  | .load | .threadBlock => true
  | .vecMem o => o.loads
  | .sys _ => ty.isSome
  | _ => false

theorem did_voiced {W : World} {T : Tables} {a : Inst} {as : List Val} {m m' : Mem} {v : Option Val}
    (h : a.op.voiced a.ty = true) (d : Did W T a as m v m') : v.isSome := by
  obtain ⟨r, op, ty, args, tys, site⟩ := a
  dsimp only at h
  cases d with
  | val e =>
    dsimp only at e
    cases op <;> first | (cases h; done) | skip
    · change loadAt _ _ _ _ _ = _ at e
      unfold loadAt at e; split at e <;> cases e; rfl
    · change (if T.selfThread then loadAt _ _ _ _ _ else _) = _ at e
      split at e
      · unfold loadAt at e; split at e <;> cases e; rfl
      · cases e; rfl
    · change vecMem _ _ _ _ _ _ _ = _ at e
      unfold vecMem at e
      split at e
      · cases e
      · change VecMem.loads _ = true at h; rw [ite_eq_left h] at e
        unfold runLoad at e; split at e <;> cases e; rfl
    · cases e
  | ask e =>
    dsimp only at e ⊢
    cases op <;> first | (cases h; done) | skip
    · change loadAt _ _ _ _ _ = _ at e
      unfold loadAt at e; split at e <;> cases e
    · change (if T.selfThread then loadAt _ _ _ _ _ else _) = _ at e
      split at e
      · unfold loadAt at e; split at e <;> cases e
      · cases e
    · change vecMem _ _ _ _ _ _ _ = _ at e
      unfold vecMem at e
      split at e
      · cases e
      · change VecMem.loads _ = true at h; rw [ite_eq_left h] at e
        unfold runLoad at e; split at e <;> cases e
    · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (show ty.isSome = true from h)
      subst ht; rfl

def Op.calls : Op → Bool | .call _ | .callInd | .cpuInit | .callOnStack => true | _ => false

theorem act_calm {op : Op} (h : op.calls = false) (F : Fixed) (T : Tables) (m : Mem) (fill : Raw) (ty : Option Ty)
    (tys : List (Option Ty)) (as : List Val) (q : FnId) (bs : List Val) (st : Bool) : act F T m fill op ty tys as ≠ .call q bs st := by
  intro e
  cases op <;> first | (cases h; done) | skip
  all_goals
    unfold act at e
    dsimp only at e
    split at e
    · unfold Fixed.lanes at e
      dsimp only at e
      split at e <;> cases e
  case load => unfold loadAt at e; split at e <;> cases e
  case threadBlock => split at e <;> first | (unfold loadAt at e; split at e <;> cases e; done) | cases e
  case store => unfold storeAt at e; split at e <;> cases e
  case storeStream => unfold storeAt at e; split at e <;> cases e
  case vecMem o =>
    unfold vecMem at e
    split at e
    · cases e
    · split at e
      · unfold runLoad at e; split at e <;> cases e
      · unfold runStore at e; split at e <;> cases e
  all_goals
    try dsimp only at e
    repeat' split at e
    all_goals cases e

def stepBoth (J : Judge) (x : Cfg) (a b : Inst) : Option Cfg :=
  match readBoth J.forms J.A.tab x a b with
  | some p =>
    if a.site = b.site then
      if a.op.pure then
        (settle J.rules J.depth J.A.tab p.x.tab p.x.top a p.as (p.x.top.typed J.A.tab a.args a.tys)).bind fun u =>
          (settle J.rules J.depth J.A.tab u.1 p.x.out b p.bs (p.x.out.typed J.A.tab b.args b.tys)).map fun w =>
            { p.x with tab := w.1, top := u.2, out := w.2 }
      else if !a.op.calls && a.op != .slot && (a.op.voiced a.ty || (a.res.isNone && b.res.isNone)) then some (p.x.stamp a.res b.res)
      else none
    else none
  | none => none

theorem stepBoth_good (H : Fits J K) {a b : Inst} (ha : x.top.code = some (.inl a)) (hb : x.out.code = some (.inl b))
    (hs : stepBoth J x a b = some x') (next : Good K x' k true true) : Good K x (k + 2) i o := by
  intro φ f fs g n m sh
  refine Goal.on fun s t on => ?_
  unfold stepBoth at hs
  rw [← H.a] at hs
  split at hs
  · rename_i p hp
    obtain ⟨ψ, sp, ps, qs, pe, qe, pa, pt, po, pc, pd⟩ := readBoth_spec H.sane sh hp
    split at hs
    · rename_i site
      split at hs
      · rename_i pu
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
        obtain ⟨u, hu, w, hw, rfl⟩ := hs
        have ty1 : p.x.top.typed K.A.tab a.args a.tys = true → Typed K.A.tab a.tys (inputs K.W.toFixed K.A f a) :=
          fun h => typed_inst sp.top (on.fineIn H.sane) rfl (pc.trans ha) h
        have ty2 : p.x.out.typed K.A.tab b.args b.tys = true → Typed K.A.tab b.tys (inputs K.W.toFixed K.B g b) :=
          fun h => by
            have := typed_inst (F := K.W.toFixed) sp.out (on.fineOut H.sane) H.sane.tab.symm (pd.trans hb) h
            rw [inputs, ← H.sane.tab]; exact this
        refine Goal.both H.sane (sh.top.code.trans ha) (sh.out.code.trans hb) (Op.pure_slot pu) (Op.pure_slot (po ▸ pu)) pa pt.symm
          (.inl site.symm) (fun m fill q as st e => ?_) fun v n' m' d1 d2 _ _ _ => ?_
        · rw [act_pure pu] at e
          cases hg : got K.W.toFixed K.A.tab a.op a.ty a.tys (inputs K.W.toFixed K.A f a) <;> rw [hg] at e <;> cases e
        · have e1 : got K.W.toFixed K.A.tab a.op a.ty a.tys (inputs K.W.toFixed K.A f a) = .val v := by
            cases d1 with
            | val e =>
              rw [act_pure pu] at e
              cases hg : got K.W.toFixed K.A.tab a.op a.ty a.tys (inputs K.W.toFixed K.A f a) <;> rw [hg] at e <;> cases e; rfl
            | ask e =>
              rw [act_pure pu] at e
              cases hg : got K.W.toFixed K.A.tab a.op a.ty a.tys (inputs K.W.toFixed K.A f a) <;> rw [hg] at e <;> cases e
          have e2 : got K.W.toFixed K.A.tab b.op b.ty b.tys (inputs K.W.toFixed K.B g b) = .val v := by
            have := pa ⟨∅, [], 0⟩ (fun _ => 0)
            rw [← H.sane.tab] at this
            rw [← e1]; unfold got; rw [this]
          obtain ⟨χ, m1⟩ := settle_spec sp.fit sp.top pu ps pe ty1 e1 hu
          have s1 := sp.moveTop m1 rfl rfl
          have qe' : Tm.evals K.W.toFixed K.A.tab χ p.bs = inputs K.W.toFixed K.B g b := by
            rw [← Tm.evals_congr m1.agree _ qs]; exact qe
          obtain ⟨ω, m2⟩ := settle_spec s1.fit s1.out (po ▸ pu) (uptos_mono m1.size _ qs) qe' ty2 e2 hw
          exact next ω _ fs _ n' m' (s1.moveOut m2 rfl)
      · split at hs
        · rename_i _ h
          cases hs
          simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at h
          obtain ⟨⟨h1, h2⟩, h3⟩ := h
          refine Goal.both H.sane (sh.top.code.trans ha) (sh.out.code.trans hb) h2 (po ▸ h2) pa pt.symm (.inl site.symm)
            (fun m fill q as st => act_calm h1 _ _ _ _ _ _ _ _ _ _) fun v n' m' d1 d2 _ _ _ => ?_
          obtain ⟨χ, s2⟩ := sp.stamp a.res b.res (v.getD (.int 0))
          have h4 : (a.res = none ∧ b.res = none) ∨ v.isSome := by
            rcases h3 with h3 | h3
            · exact .inr (did_voiced h3 d1)
            · exact .inl ⟨by simpa using h3.1, by simpa using h3.2⟩
          rw [Frame.after_put (h4.imp_left (·.1)), Frame.after_put (h4.imp_left (·.2))]
          exact next χ _ fs _ n' m' s2
        · cases hs
    · cases hs
  · cases hs

structure Holds (J : Judge) (K : Duo) : Prop extends Fits J K where
  link : ∀ p q, J.pairs p q = true → K.Link p q
  dyn : ∀ w q, K.W.fnAt w = some q → K.Link q q
  boot : ∀ q, K.A.tab.init = some q ∨ K.A.tab.main = some q → K.Link q q

def Op.callee : Op → Option FnId | .call q => some q | _ => none

def mates (J : Judge) (a b : Inst) : Bool :=
  match a.op.callee, b.op.callee with
  | some p, some q => J.pairs p q
  | _, _ => false

def callArgs (J : Judge) (x : Cfg) (a b : Inst) : Option Cfg :=
  match a.op.callee with
  | some _ =>
    if mates J a b then
      let r := x.top.reads J.A.tab x.tab a.args
      let q := x.out.reads J.A.tab r.1 b.args
      if Tm.sames r.2.2 q.2.2 then some { x with tab := q.1, top := r.2.1, out := q.2.1 } else none
    else none
  | none => if a.op.calls && (a.op != .cpuInit || (a.res.isNone && b.res.isNone)) && decide (a.site = b.site) then
      (readBoth J.forms J.A.tab x a b).map (·.x) else none

def callBoth (J : Judge) (x : Cfg) (a b : Inst) : Option Cfg :=
  if (a.ty = b.ty ∧ (a.ty.isSome || (a.res.isNone && b.res.isNone)) = true) ∧ a.site = b.site then (callArgs J x a b).map (·.stamp a.res b.res)
  else none

theorem link_same {K : Duo} (H : Holds J K) {op : Op} {q : FnId} {m : Mem} {fill : Raw} {ty : Option Ty}
    {tys : List (Option Ty)} {as bs : List Val} {st : Bool} (hn : op.callee = none)
    (h : act K.W.toFixed K.A.tab m fill op ty tys as = .call q bs st) : K.Link q q := by
  rcases (act_call h).2 with h | ⟨w, h⟩ | h | h
  · rw [h] at hn; cases hn
  · exact H.dyn w q h
  · exact H.boot q (.inl h)
  · exact H.boot q (.inr h)

theorem after_call (H : K.Sane) {a b : Inst} {φ : Nat → Val} (sh : Shows K x φ f fs g)
    (hty : a.ty = b.ty) (hres : (a.ty.isSome || (a.res.isNone && b.res.isNone)) = true)
    (fall : ∀ φ f fs g n m, Shows K (x.stamp a.res b.res) φ f fs g → K.rel (f :: fs) g n m) (st : Bool) :
    (∀ r n' m', K.Goal k true true (f.after a.res (answer K.A.tab.types a.ty r) :: fs)
      (g.after b.res (answer K.B.tab.types b.ty r)) n' m') ∧
    K.Waits (dest a.res st) (dest b.res st) (f.after none none) fs (g.after none none) n m := by
  constructor
  · intro r n' m'
    have h4 : (a.res = none ∧ b.res = none) ∨ (answer K.A.tab.types a.ty r).isSome := by
      rw [Bool.or_eq_true, Bool.and_eq_true] at hres
      rcases hres with h | h
      · exact .inr (by simpa [answer] using h)
      · exact .inl ⟨by simpa using h.1, by simpa using h.2⟩
    rw [← H.tab, ← hty, Frame.after_put (h4.imp_left (·.1)), Frame.after_put (h4.imp_left (·.2))]
    obtain ⟨χ, s⟩ := sh.stamp a.res b.res ((answer K.A.tab.types a.ty r).getD (.int 0))
    exact Goal.cut (fall χ _ _ _ _ _ s)
  · intro v n' m' _ _ _ _ _ _ _
    rw [Frame.gave_put, Frame.gave_put]
    obtain ⟨χ, s⟩ := sh.stamp a.res b.res (gaveVal st v)
    exact fall χ _ _ _ _ _ s

theorem Op.callee_some {op : Op} {q : FnId} (h : op.callee = some q) : op = .call q := by
  cases op <;> cases h; rfl

theorem callBoth_good (H : Holds J K) {a b : Inst} (ha : x.top.code = some (.inl a)) (hb : x.out.code = some (.inl b))
    (hs : callBoth J x a b = some x') (fall : ∀ φ f fs g n m, Shows K x' φ f fs g → K.rel (f :: fs) g n m) :
    Good K x 2 i o := by
  intro φ f fs g n m sh
  unfold callBoth at hs
  split at hs
  · rename_i h
    obtain ⟨⟨hty, hres⟩, _⟩ := h
    simp only [Option.map_eq_some_iff] at hs
    obtain ⟨y, hy, rfl⟩ := hs
    unfold callArgs at hy
    rw [← H.a] at hy
    split at hy
    · rename_i p hp
      have ap := Op.callee_some hp
      split at hy
      · rename_i hm
        have hbq : ∃ q, b.op.callee = some q ∧ J.pairs p q = true := by
          unfold mates at hm
          rw [hp] at hm
          split at hm
          · rename_i e1 e2; cases e1; exact ⟨_, e2, hm⟩
          · cases hm
        obtain ⟨q, hq, pq⟩ := hbq
        have bq := Op.callee_some hq
        dsimp only at hy
        split at hy
        · rename_i se
          cases hy
          have se := Tm.sames_eq se
          obtain ⟨ψ, r⟩ := reads_spec a.args sh.fit sh.top
          have s1 := sh.moveTop (Moved.of_reads r) rfl rfl
          obtain ⟨χ, u⟩ := reads_spec b.args s1.fit s1.out
          have s2 := s1.moveOut (Moved.of_reads u) rfl
          have e2 : inputs K.W.toFixed K.A f a = inputs K.W.toFixed K.B g b := by
            show a.args.map _ = b.args.map _
            rw [← r.grown.evals, Tm.evals_congr u.grown.agree _ r.grown.uptos, se, ← H.sane.tab]; exact u.grown.evals
          have ca : ∀ m fill, act K.W.toFixed K.A.tab m fill a.op a.ty a.tys (inputs K.W.toFixed K.A f a) =
              .call p (inputs K.W.toFixed K.A f a) false := by intro m fill; rw [ap]; rfl
          have cb : ∀ m fill, act K.W.toFixed K.B.tab m fill b.op b.ty b.tys (inputs K.W.toFixed K.B g b) =
              .call q (inputs K.W.toFixed K.A f a) false := by intro m fill; rw [bq, e2]; rfl
          have af := after_call (n := n) (m := m) (k := 0) H.sane s2 hty hres fall false
          exact Goal.call H.sane (sh.top.code.trans ha) (sh.out.code.trans hb) (by rw [ap]; exact fun h => by cases h)
            (by rw [bq]; exact fun h => by cases h) (ca n) (cb m)
            (by simp only [wants, hty]) (H.link p q pq) (fun _ _ _ r' n' m' _ _ _ => af.1 r' n' m')
            fun _ _ _ => af.2
        · cases hy
      · cases hy
    · rename_i hp
      split at hy
      · rename_i hg
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hg
        obtain ⟨⟨h1, h2⟩, h3⟩ := hg
        simp only [Option.map_eq_some_iff] at hy
        obtain ⟨p, hp', rfl⟩ := hy
        obtain ⟨ψ, sp, ps, qs, pe, qe, pa, pt, po, pc, pd⟩ := readBoth_spec H.sane sh hp'
        have na : a.op ≠ .slot := by rintro e; rw [e] at h1; cases h1
        by_cases call : ∃ q as st, act K.W.toFixed K.A.tab n (fun _ => 0) a.op a.ty a.tys (inputs K.W.toFixed K.A f a) = .call q as st
        · obtain ⟨q, as, st, call⟩ := call
          have c1 := (act_call call).1
          have af := after_call (n := n) (m := m) (k := 0) H.sane sp hty hres fall st
          exact Goal.call H.sane (sh.top.code.trans ha) (sh.out.code.trans hb) na (po ▸ na) (c1 n)
            (fun fill => (pa m fill).symm.trans (c1 m fill)) (by simp only [wants, hty]) (link_same H hp call) (fun _ _ _ r' n' m' _ _ _ => af.1 r' n' m')
            fun _ _ _ => af.2
        · refine Goal.both H.sane (sh.top.code.trans ha) (sh.out.code.trans hb) na (po ▸ na) pa pt.symm (.inl h3.symm)
            (fun m fill q as st h => call ⟨q, as, st, (act_call h).1 _ _⟩) fun v n' m' d1 _ _ _ _ => ?_
          have cpu : a.op = .cpuInit := by
            cases d1 with
            | val e =>
              generalize a.op = op at e h1 ⊢
              cases op <;> first | (cases h1; done) | rfl | skip
              · cases e
              · rw [act_callInd] at e; split at e <;> (try split at e) <;> cases e
              · rw [act_callOnStack] at e; split at e <;> split at e <;> cases e
            | ask e =>
              generalize a.op = op at e h1 ⊢
              cases op <;> first | (cases h1; done) | rfl | skip
              · cases e
              · rw [act_callInd] at e; split at e <;> (try split at e) <;> cases e
              · rw [act_callOnStack] at e; split at e <;> split at e <;> cases e
          rcases h2 with h2 | ⟨h2, h4⟩
          · exact absurd cpu h2
          · obtain ⟨χ, s⟩ := sp.stamp a.res b.res (v.getD (.int 0))
            rw [Frame.after_put (.inl (by simpa using h2)), Frame.after_put (.inl (by simpa using h4))]
            exact Goal.cut (fall χ _ _ _ _ _ s)
      · cases hy
  · cases hs

def retBoth (T : Tables) (x : Cfg) (a b : Option Opnd) : Bool :=
  match a, b with
  | none, none => true
  | some a, some b => let r := x.top.read T x.tab a; r.2.2.same (x.out.read T r.1 b).2.2
  | _, _ => false

theorem retBoth_good (H : Fits J K) {a b : Option Opnd} (ha : x.top.code = some (.inr (.ret a)))
    (hb : x.out.code = some (.inr (.ret b))) (hl : x.low = []) (hs : retBoth J.A.tab x a b = true) : Good K x 2 i o := by
  intro φ f fs g n m sh
  have low := sh.low
  rw [hl] at low
  cases low
  refine Goal.ret (k := 0) H.sane (sh.top.code.trans ha) (sh.out.code.trans hb) ?_
  rw [← H.a] at hs
  cases a <;> cases b <;> first | (cases hs; done) | rfl | skip
  rename_i a b
  obtain ⟨ψ, r⟩ := read_spec sh.fit sh.top a
  have s1 := sh.moveTop (Moved.of_read r) rfl rfl
  obtain ⟨χ, u⟩ := read_spec s1.fit s1.out b
  have e := Tm.same_eq hs
  simp only [Option.map_some]
  rw [← r.grown.eval, Tm.eval_congr u.grown.agree _ r.grown.upto, e, ← H.sane.tab]
  exact congrArg some u.grown.eval

theorem dead_good (ha : x.top.code = some (.inr .unreachable)) : Good K x 1 i o :=
  fun _ _ _ _ _ _ sh => Goal.dead (sh.top.code.trans ha)

end Ir
