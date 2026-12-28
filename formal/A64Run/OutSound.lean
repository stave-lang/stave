import A64Run.OutLift

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

theorem go_run {rw : Width} (C : Calls) (p : Prog) : ∀ (n : Nat) (ρ : Env) (m : Mem),
    (∀ r, p.go (rw := rw) C n ρ m = .ok (.ret r) → ∀ F : Blocks rw, p.run C F n ρ m = some r) ∧
    (∀ h as m', p.go (rw := rw) C n ρ m = .ok (.jump h as m') → ∀ F : Blocks rw, p.run C F n ρ m = F h as m') := by
  induction p with
  | ret e =>
    intro n ρ m
    refine ⟨fun r h F => ?_, fun h as m' e => (by cases e)⟩
    simp only [Prog.go, Except.ok.injEq, Exit.ret.injEq] at h
    simp only [Prog.run, h]
  | bind w r k ih => exact fun n ρ m => ih _ _ _
  | ite c t f iht ihf =>
    intro n ρ m
    simp only [Prog.go, Prog.run]
    cases c.ev ρ
    · exact ihf n ρ m
    · exact iht n ρ m
  | jump h as =>
    intro n ρ m
    refine ⟨fun r e => (by cases e), fun h' as' m' e F => ?_⟩
    simp only [Prog.go, Except.ok.injEq, Exit.jump.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    simp only [Prog.run, onTop_eq]
  | callT w g as k ih =>
    intro n ρ m
    simp only [Prog.go, Prog.run, onTop_eq]
    exact ih _ _ _
  | callP w g as k ih =>
    intro n ρ m
    simp only [Prog.go, Prog.run, onTop_eq]
    cases C.p w g (argVals ρ as) with
    | none => exact ⟨fun r e => (by cases e), fun h as m' e => (by cases e)⟩
    | some v => exact ih _ _ _
  | load w off k ih =>
    intro n ρ m
    simp only [Prog.go, Prog.run]
    cases ldW m (off.ev ρ .x) w with
    | none => exact ⟨fun r e => (by cases e), fun h as m' e => (by cases e)⟩
    | some v => exact ih _ _ _
  | store w size off v k ih =>
    intro n ρ m
    simp only [Prog.go, Prog.run]
    cases stW size m (off.ev ρ .x) w (v.ev ρ w) with
    | none => exact ⟨fun r e => (by cases e), fun h as m' e => (by cases e)⟩
    | some v => exact ih _ _ _

theorem go_halt {rw : Width} (C : Calls) (p : Prog) : ∀ (n : Nat) (ρ : Env) (m : Mem) (e : Halt),
    p.go (rw := rw) C n ρ m = .error e → e ≠ .fuel ∧ e ≠ .asked := by
  induction p with
  | ret _ => exact fun n ρ m e h => by cases h
  | bind w r k ih => exact fun n ρ m => ih _ _ _
  | ite c t f iht ihf =>
    intro n ρ m
    simp only [Prog.go]
    cases c.ev ρ
    · exact ihf n ρ m
    · exact iht n ρ m
  | jump h as => exact fun n ρ m e h => by cases h
  | callT w g as k ih => exact fun n ρ m => ih _ _ _
  | callP w g as k ih =>
    intro n ρ m e h
    simp only [Prog.go] at h
    split at h
    · exact ih _ _ _ _ h
    · cases h
      split <;> exact ⟨by simp, by simp⟩
  | load w off k ih =>
    intro n ρ m e h
    simp only [Prog.go] at h
    split at h
    · exact ih _ _ _ _ h
    · cases h
      exact ⟨by simp, by simp⟩
  | store w size off v k ih =>
    intro n ρ m e h
    simp only [Prog.go] at h
    split at h
    · exact ih _ _ _ _ h
    · cases h
      exact ⟨by simp, by simp⟩

theorem same_exit {rw : Width} {h h' : Nat} {as as' : List Val} {m m' : Mem} (hf : ∀ F : Blocks rw, F h as m = F h' as' m') :
    h = h' ∧ as = as' ∧ m = m' := by
  have key := hf fun a b c => @ite _ (a = h ∧ b = as ∧ c = m) (Classical.propDecidable _) (some 0) none
  rw [ite_eq_left ⟨rfl, rfl, rfl⟩] at key
  by_cases hc : h' = h ∧ as' = as ∧ m' = m
  · exact ⟨hc.1.symm, hc.2.1.symm, hc.2.2.symm⟩
  · rw [ite_eq_right hc] at key
    cases key

theorem go_jump_mem {rw : Width} (C : Calls) (p : Prog) : ∀ (n : Nat) (ρ : Env) (m : Mem) (h : Nat) (as : List Val) (m' : Mem),
    p.go (rw := rw) C n ρ m = .ok (.jump h as m') → ∃ ws, (h, ws) ∈ jumps p := by
  induction p with
  | ret _ => intro _ _ _ _ _ _ h; cases h
  | bind w r k ih => intro n ρ m h as m' hg; exact ih _ _ _ _ _ _ hg
  | ite c t f iht ihf =>
    intro n ρ m h as m' hg
    simp only [Prog.go] at hg
    cases hc : c.ev ρ <;> rw [hc] at hg
    · simp only [Bool.false_eq_true, ite_false] at hg
      obtain ⟨ws, hm⟩ := ihf n ρ m h as m' hg
      exact ⟨ws, List.mem_append_right _ hm⟩
    · simp only [ite_true] at hg
      obtain ⟨ws, hm⟩ := iht n ρ m h as m' hg
      exact ⟨ws, List.mem_append_left _ hm⟩
  | jump h' as' =>
    intro _ _ _ h as m' hg
    simp only [Prog.go, Except.ok.injEq, Exit.jump.injEq] at hg
    exact ⟨as'.map Prod.fst, by simp [jumps, hg.1]⟩
  | callT w g as k ih => intro n ρ m h as' m' hg; exact ih _ _ _ _ _ _ hg
  | callP w g as k ih =>
    intro n ρ m h as' m' hg
    simp only [Prog.go] at hg
    split at hg
    · exact ih _ _ _ _ _ _ hg
    · cases hg
  | load w off k ih =>
    intro n ρ m h as' m' hg
    simp only [Prog.go] at hg
    split at hg
    · exact ih _ _ _ _ _ _ hg
    · cases hg
  | store w size off v k ih =>
    intro n ρ m h as' m' hg
    simp only [Prog.go] at hg
    split at hg
    · exact ih _ _ _ _ _ _ hg
    · cases hg

def headAt (o : OFn) (h : Nat) (t : Head) : Head :=
  if h = 0 then { t with st := { t.st with n := t.st.n + o.globs.length } } else t

theorem ocheckG_ok {o : OFn} {bs : List Blk} (h : o.checkG bs = true) :
    o.u.shapeOk = true ∧ o.u.sig.exact = false ∧ o.u.callees.length ≤ outBase ∧
      (∀ k m off, (k, m, off) ∈ o.gmap → m < o.globs.length) ∧
      (∀ (h : Nat) (t : Head), o.u.heads[h]? = some t →
        blockO o.u o.room (jumpToG (if h = 0 then o.u.sig.args.length else 0) o.globs.length o.u.heads) (o.js.getD h 0) (headAt o h t)
          (if h = 0 then o.u.sig.args.length else 0) o.gmap = .ok (blockAt bs h)) ∧
      (∀ h, h < o.u.heads.length → ∀ j ∈ jumpEs (blockAt bs h).body, j.1 ≠ 0 ∧ gArgsOk (if h = 0 then o.u.sig.args.length else 0) o.globs.length j.2 = true) := by
  simp only [OFn.checkG, OFn.gmapOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, hg⟩, h4⟩ := h
  refine ⟨h1, h2, h3, fun k m off hm => hg (k, m, off) hm, fun h t ht => ?_, fun h hlt j hj => (h4 h hlt).2 j hj⟩
  have hlt : h < o.u.heads.length := by
    rcases Nat.lt_or_ge h o.u.heads.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at ht; cases ht
  have h5 := (h4 h hlt).1
  unfold OFn.block at h5
  rw [ht] at h5
  unfold isBlk at h5
  split at h5
  · rename_i q hq
    rw [decide_eq_true_eq] at h5
    rw [← h5]
    unfold headAt
    dsimp only at hq
    by_cases hz : h = 0
    · simp only [hz, ite_true] at hq ⊢; exact hq
    · simp only [hz, ite_false] at hq ⊢; exact hq
  · cases h5

theorem ocheck_ok {o : OFn} {bs : List Blk} (h : o.check bs = true) :
    o.globs = [] ∧ o.gmap = [] ∧ o.checkG bs = true := by
  simp only [OFn.check, Bool.and_eq_true, List.isEmpty_iff] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem entry_onG {img : Mem} {base : BitVec 64} {o : OFn} {s0 : State} {as : List Val} {gs : List (BitVec 64)}
    (hc : o.u.shapeOk = true) (hgl : gs.length = o.globs.length) (hp : Pre img base o.u.sig.depth s0)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s0 as o.u.sig.locs) :
    ∃ t, o.u.heads[0]? = some t ∧ Rel o.u s0 (envOf (as ++ gs.map Val.x)) (headAt o 0 t).st noMem s0 ∧
      s0.pc = pcOf base (headAt o 0 t).pc ∧ (headAt o 0 t).st.n = (as ++ gs.map Val.x).length := by
  obtain ⟨h1, _, _, _, _, _, _, _⟩ := shape_ok hc
  have hlen : as.length = o.u.sig.args.length := by rw [← hw, List.length_map]
  refine ⟨⟨0, o.u.sig.args, entrySt o.u.sig⟩, h1, ⟨fun ρ' hρ => ?_, fun _ _ ho => by cases ho⟩,
    by rw [hp.pc]; unfold pcOf headAt; simp, ?_⟩
  · have val (i : Nat) (w : Width) (h : o.u.sig.args[i]? = some w) :
        ∃ v, ρ' i = v ∧ ArgAt s0 (o.u.sig.locs.getD i i) v ∧ w = v.wd := by
      have hlt : i < o.u.sig.args.length := by
        rcases Nat.lt_or_ge i o.u.sig.args.length with h' | h'
        · exact h'
        · rw [List.getElem?_eq_none h'] at h; cases h
      have hi : as[i]? = some (as[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
      refine ⟨as[i]'(by omega), ?_, ha i _ hi, ?_⟩
      · rw [hρ i (by show i < o.u.sig.args.length + o.globs.length; omega)]
        simp [envOf, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < as.length), show i < as.length by omega]
      · have h9 := congrArg (·[i]?) hw
        simp only [List.getElem?_map, hi, Option.map_some, h, Option.some.injEq] at h9
        exact h9.symm
    refine ⟨fun r hr => ⟨?_, fun _ => rfl, fun b c => absurd c (entry_cap _ _ _)⟩, fun _ _ hk => (by cases hk),
      fun r => ⟨?_, fun _ => rfl, fun _ c => absurd c (entry_cap _ _ _)⟩, ?_, Nat.le_refl _, fun c hc => (by cases hc), fun _ _ => rfl, fun _ h => h⟩
    · show RVok _ _ _ (getR (entryRegs o.u.sig.locs o.u.sig.args 0 ++ heldArgs o.u.sig) r) _
      rw [getR_heldArgs _ _ _ (by omega)]
      rcases getR_entry o.u.sig.locs o.u.sig.args 0 r with h | ⟨i, w, g1, g2, g3⟩
      · rw [h]
        exact (keyReg_lt s0 (show r < 64 by omega)).symm
      · rw [Nat.zero_add] at g2 g3
        obtain ⟨v, g4, g5, g6⟩ := val i w g1
        rw [g2] at g5
        rw [g3, entRV_lt (by omega)]
        cases v with
        | w v =>
          cases g6
          show (gpr s0 r).setWidth 32 = of32 .w (ρ' i).at32
          rw [g4, ← keyReg_lt s0 (show r < 64 by omega)]
          exact g5
        | x v =>
          cases g6
          show gpr s0 r = (ρ' i).at64 ∧ (gpr s0 r).setWidth 32 = (ρ' i).at64.setWidth 32
          rw [g4, ← keyReg_lt s0 (show r < 64 by omega), show keyReg s0 r = v from g5]
          exact ⟨rfl, rfl⟩
    · show VOk _ _ (getR (entryRegs o.u.sig.locs o.u.sig.args 0 ++ heldArgs o.u.sig) (vkey r)) _
      rw [getR_heldArgs _ _ _ (by unfold vkey; omega)]
      rcases getR_entry o.u.sig.locs o.u.sig.args 0 (vkey r) with h | ⟨i, w, g1, g2, g3⟩
      · rw [h]
        exact (low64_key s0 r).symm
      · rw [Nat.zero_add] at g2 g3
        obtain ⟨v, g4, g5, g6⟩ := val i w g1
        rw [g2] at g5
        rw [g3]
        have hk : 64 ≤ vkey r := by unfold vkey; omega
        rw [entRV_ge hk]
        cases v with
        | w v =>
          cases g6
          trivial
        | x v =>
          cases g6
          show (vreg s0 r).setWidth 64 = (ρ' i).at64
          rw [g4, ← low64_key s0 r, ← keyReg_ge s0 hk]
          exact g5
    · show s0.sp = bottom s0.sp o.u.sig.depth + BitVec.ofNat 64 o.u.sig.depth
      unfold bottom
      exact (BitVec.sub_add_cancel _ _).symm
  · show o.u.sig.args.length + o.globs.length = (as ++ gs.map Val.x).length
    rw [List.length_append, List.length_map, hlen, hgl]

section

variable {img : Mem} {base : BitVec 64} {callee : Nat → BitVec 64} {o : OFn} {bs : List Blk} {C : Calls} {free : Bool} {sS : State}

theorem tail_body_out {u : Fn} {mj' : Mem} {t : State} {M1 : Mem} {st : St} {ρ1 : Env} {m : Mem} {a : Answer}
    (hdone : Done u (onMem sS mj') t (of64 u.sig.ret (if u.sig.fret then a.d else a.r))) :
    Out u base (C.on M1) (onMem sS mj') 0 ((ρ1.set st.n (.x a.r)).set (st.n + 1) (.x a.d)) (st.n + 2) m
      (.ret (.var u.sig.ret (if u.sig.fret then st.n + 1 else st.n))) t := by
  refine .inl ⟨0, t, Nat.le_refl _, rfl, .inl ⟨of64 u.sig.ret (if u.sig.fret then a.d else a.r), hdone, fun F => ?_⟩⟩
  have ev_var (w : Width) (idx : Nat) (x : BitVec 64) (ρ : Env) (h : ρ idx = .x x) :
      (E.var w idx).ev ρ w = of64 w x := by
    cases w <;> simp [E.ev, h, Val.at32, Val.at64, of32, of64] <;> rfl
  show some ((E.var u.sig.ret (if u.sig.fret then st.n + 1 else st.n)).ev
    ((ρ1.set st.n (.x a.r)).set (st.n + 1) (.x a.d)) u.sig.ret) =
    some (of64 u.sig.ret (if u.sig.fret then a.d else a.r))
  congr 1
  by_cases hfr : u.sig.fret = true
  · simp only [hfr, ite_true]
    exact ev_var u.sig.ret (st.n + 1) a.d _ (by simp [Env.set])
  · simp only [hfr, Bool.false_eq_true, ite_false]
    have hne : Nat.beq st.n (st.n + 1) = false := Bool.eq_false_iff.2 fun c => by
      have := Nat.eq_of_beq_eq_true c; omega
    exact ev_var u.sig.ret st.n a.r _ (by simp [Env.set, hne])

theorem block_okG (hc : o.checkG bs = true) (hh : Host img base callee o.u C o.room free sS)
    {data : Nat → BitVec 64} (hpl : Placed img base o.u.code callee data) (hval : Holds img o.u.data data)
    {gs : List (BitVec 64)} (hgs : GMapOk o gs data)
    {M mj : Mem} (hl : Lent img sS.sp o.u.sig.depth M mj) (hw : World o.u (onMem sS mj))
    {h : Nat} {t : Head} {as : List Val} {m : Mem} {s : State}
    (ht : o.u.heads[h]? = some t) (hn : (headAt o h t).st.n = as.length)
    (hr : Rel o.u (onMem sS mj) (envOf as) (headAt o h t).st m s) (hpc : s.pc = pcOf base (headAt o h t).pc)
    (hgat : GAt (if h = 0 then o.u.sig.args.length else 0) gs o.gmap as.length (envOf as))
    (hre : ∃ i, runN i sS = some s) :
    ∃ as0 : List Answer, (free = false → as0 = []) ∧ ((∃ n ρ' M' mj' s',
      (∀ t', runs (blockAt bs h).moves ⟨as.length, envOf as, M, as0 ++ t'⟩ = .ok ⟨n, ρ', M', t'⟩) ∧ (∃ i d, 1 ≤ i + d ∧ runN i s = some s' ∧
      Out o.u base (C.on M') (onMem sS mj') d ρ' n m (blockAt bs h).body s') ∧
      Trace o.u base s as0 s' ∧ Lent img sS.sp o.u.sig.depth M' mj' ∧ Same free M mj M' mj') ∨
      (Heard o.u base s as0 ∧ ∀ t', ∃ e, runs (blockAt bs h).moves ⟨as.length, envOf as, M, as0 ++ t'⟩ = .error (.outside e))) := by
  obtain ⟨_, hx, _, _, h4, _⟩ := ocheckG_ok hc
  have h6 := h4 h t ht
  generalize hhd : headAt o h t = th at *
  have hd : GData gs o.gmap data := hgs.2
  unfold blockO at h6
  have handleTail0 {g : Nat} (hcode : o.u.code[th.pc]? = some (.tail g)) (hnone : o.u.callees[g]? = none)
      (htb : tailBlk o.u th.pc th.st g [] = .ok (blockAt bs h)) :
      ∃ as0 : List Answer, (free = false → as0 = []) ∧ ((∃ n ρ' M' mj' s',
        (∀ t', runs (blockAt bs h).moves ⟨as.length, envOf as, M, as0 ++ t'⟩ = .ok ⟨n, ρ', M', t'⟩) ∧ (∃ i d, 1 ≤ i + d ∧ runN i s = some s' ∧
        Out o.u base (C.on M') (onMem sS mj') d ρ' n m (blockAt bs h).body s') ∧
        Trace o.u base s as0 s' ∧ Lent img sS.sp o.u.sig.depth M' mj' ∧ Same free M mj M' mj') ∨
        (Heard o.u base s as0 ∧ ∀ t', ∃ e, runs (blockAt bs h).moves ⟨as.length, envOf as, M, as0 ++ t'⟩ = .error (.outside e))) := by
    unfold tailBlk at htb
    split at htb
    · rename_i htok
      injection htb with htb
      rw [← htb]
      obtain ⟨a, mj', i, t', hfree, hi1, hsaid, hrun, htrace, hdone, hl', hsame⟩ := tailAsk_ok hh hl hw hcode hnone htok hr hpc hre
      subst hfree
      refine ⟨[a], fun h => (by cases h), .inl ⟨th.st.n + 2, ((envOf as).set th.st.n (.x a.r)).set (th.st.n + 1) (.x a.d), a.on M, mj', t',
        fun t' => by simp only [List.nil_append, List.singleton_append, runs, Move.run, hn],
        ⟨i, 0, by omega, hrun, tail_body_out hdone⟩, htrace, hl', hsame⟩⟩
    · cases htb
  split at h6
  · split at h6
    · rename_i g hcode
      split at h6
      · rename_i hnone
        exact handleTail0 hcode hnone h6
      · split at h6
        · rename_i p hp
          injection h6 with h6
          rw [← h6]
          have h7 := liftO_okG hpl hval hl hx (hh.on hl hw.stack) _ _ _ _ _ _ hd _ _ _ _ _ _ _ hp hr (by rwa [hn]) hpc
          refine ⟨[], fun _ => rfl, .inl ⟨as.length, envOf as, M, mj, s, fun _ => rfl, ⟨0, 1, Nat.le_refl _, rfl, ?_⟩, ⟨0, rfl⟩, hl, Same.refl _ _ _⟩⟩
          rw [← hn]
          exact h7
        · cases h6
    · split at h6
      · rename_i p hp
        injection h6 with h6
        rw [← h6]
        have h7 := liftO_okG hpl hval hl hx (hh.on hl hw.stack) _ _ _ _ _ _ hd _ _ _ _ _ _ _ hp hr (by rwa [hn]) hpc
        refine ⟨[], fun _ => rfl, .inl ⟨as.length, envOf as, M, mj, s, fun _ => rfl, ⟨0, 1, Nat.le_refl _, rfl, ?_⟩, ⟨0, rfl⟩, hl, Same.refl _ _ _⟩⟩
        rw [← hn]
        exact h7
      · cases h6
  · rename_i hj
    split at h6
    · cases h6
    · rename_i st l hwalk
      obtain ⟨as0, k0, k1⟩ := walk_okG hh hpl hd _ hl hw hwalk hr (by rwa [hn]) hpc hre
      have handleTail {g : Nat} (hcode : o.u.code[th.pc + o.js.getD h 0]? = some (.tail g)) (hnone : o.u.callees[g]? = none)
          (htb : tailBlk o.u (th.pc + o.js.getD h 0) st g l = .ok (blockAt bs h)) :
          ∃ as0 : List Answer, (free = false → as0 = []) ∧ ((∃ n ρ' M' mj' s',
            (∀ t', runs (blockAt bs h).moves ⟨as.length, envOf as, M, as0 ++ t'⟩ = .ok ⟨n, ρ', M', t'⟩) ∧ (∃ i d, 1 ≤ i + d ∧ runN i s = some s' ∧
            Out o.u base (C.on M') (onMem sS mj') d ρ' n m (blockAt bs h).body s') ∧
            Trace o.u base s as0 s' ∧ Lent img sS.sp o.u.sig.depth M' mj' ∧ Same free M mj M' mj') ∨
            (Heard o.u base s as0 ∧ ∀ t', ∃ e, runs (blockAt bs h).moves ⟨as.length, envOf as, M, as0 ++ t'⟩ = .error (.outside e))) := by
        unfold tailBlk at htb
        split at htb
        · rename_i htok
          injection htb with htb
          rw [← htb]
          rcases k1 with ⟨ρ', M', mj', s', j1, ⟨⟨i, ji, j2⟩, jt⟩, j3, j4, j5, j6⟩ | k1
          · have hre' : ∃ i', runN i' sS = some s' := by
              obtain ⟨i0, hi0⟩ := hre
              exact ⟨i0 + i, by rw [runN_of hi0]; exact j2⟩
            obtain ⟨a, mj2, i2, t', hfree, _, hsaid, hrun2, htrace2, hdone, hl2, hsame2⟩ :=
              tailAsk_ok hh j4 (world_on hw j5) hcode hnone htok j3 j6 hre'
            subst hfree
            refine ⟨as0 ++ [a], fun h => (by cases h), .inl ⟨st.n + 2, (ρ'.set st.n (.x a.r)).set (st.n + 1) (.x a.d), a.on M', mj2, t',
              fun t' => ?_, ⟨i + i2, 0, by omega, by rw [runN_of j2]; exact hrun2, tail_body_out hdone⟩,
              jt.trans htrace2, hl2, j5.trans hsame2⟩⟩
            rw [runs_append, List.append_assoc, ← hn, j1]
            simp only [runs, Move.run, List.singleton_append]
          · refine ⟨as0, k0, .inr ⟨k1.1, fun t' => ?_⟩⟩
            obtain ⟨e, he⟩ := k1.2 t'
            exact ⟨e, by rw [runs_append, ← hn, he]⟩
        · cases htb
      split at h6
      · rename_i g hcode
        split at h6
        · rename_i hnone
          exact handleTail hcode hnone h6
        · split at h6
          · rename_i p hp
            injection h6 with h6
            rw [← h6]
            refine ⟨as0, k0, ?_⟩
            dsimp only
            rw [← hn]
            rcases k1 with ⟨ρ', M', mj', s', j1, ⟨⟨i, ji, j2⟩, jt⟩, j3, j4, j5, j6⟩ | k1
            · obtain ⟨hle, hag⟩ := runs_mono (j1 [])
              have hgat' : GAt (if h = 0 then o.u.sig.args.length else 0) gs o.gmap st.n ρ' :=
                (by rwa [hn] : GAt _ _ _ th.st.n (envOf as)).agree hag hle
              have h7 := liftO_okG hpl hval j4 hx (hh.on j4 (world_on hw j5).stack) _ _ _ _ _ _ hd _ _ _ _ _ _ _ hp j3 hgat' j6
              exact .inl ⟨_, ρ', M', mj', s', j1, ⟨i, 0, by omega, j2, h7⟩, jt, j4, j5⟩
            · exact .inr k1
          · cases h6
      · split at h6
        · rename_i p hp
          injection h6 with h6
          rw [← h6]
          refine ⟨as0, k0, ?_⟩
          dsimp only
          rw [← hn]
          rcases k1 with ⟨ρ', M', mj', s', j1, ⟨⟨i, ji, j2⟩, jt⟩, j3, j4, j5, j6⟩ | k1
          · obtain ⟨hle, hag⟩ := runs_mono (j1 [])
            have hgat' : GAt (if h = 0 then o.u.sig.args.length else 0) gs o.gmap st.n ρ' :=
              (by rwa [hn] : GAt _ _ _ th.st.n (envOf as)).agree hag hle
            have h7 := liftO_okG hpl hval j4 hx (hh.on j4 (world_on hw j5).stack) _ _ _ _ _ _ hd _ _ _ _ _ _ _ hp j3 hgat' j6
            exact .inl ⟨_, ρ', M', mj', s', j1, ⟨i, 0, by omega, j2, h7⟩, jt, j4, j5⟩
          · exact .inr k1
        · cases h6

theorem block_ok (hc : o.check bs = true) (hh : Host img base callee o.u C o.room free sS) {M mj : Mem}
    (hl : Lent img sS.sp o.u.sig.depth M mj) (hw : World o.u (onMem sS mj)) {h : Nat} {as : List Val} {m : Mem} {s : State}
    (ha : At o.u base (onMem sS mj) h as m s) (hre : ∃ i, runN i sS = some s) :
    ∃ as0 : List Answer, (free = false → as0 = []) ∧ ((∃ n ρ' M' mj' s',
      (∀ t, runs (blockAt bs h).moves ⟨as.length, envOf as, M, as0 ++ t⟩ = .ok ⟨n, ρ', M', t⟩) ∧ (∃ i d, 1 ≤ i + d ∧ runN i s = some s' ∧
      Out o.u base (C.on M') (onMem sS mj') d ρ' n m (blockAt bs h).body s') ∧
      Trace o.u base s as0 s' ∧ Lent img sS.sp o.u.sig.depth M' mj' ∧ Same free M mj M' mj') ∨
      (Heard o.u base s as0 ∧ ∀ t, ∃ e, runs (blockAt bs h).moves ⟨as.length, envOf as, M, as0 ++ t⟩ = .error (.outside e))) := by
  obtain ⟨hgl, hgm, hcG⟩ := ocheck_ok hc
  obtain ⟨data, hpl, hval⟩ := hh.su.placed
  obtain ⟨t, ht, hwd, hr, hpc⟩ := ha
  have hhd : headAt o h t = t := by unfold headAt; split <;> simp [hgl]
  have hn : (headAt o h t).st.n = as.length := by
    rw [hhd, (hh.su.heads h t ht).2, ← hwd, List.length_map]
  have hgs : GMapOk o [] data := ⟨by simp [hgl], fun _ _ _ hm => by rw [hgm] at hm; cases hm⟩
  have hgat : GAt (if h = 0 then o.u.sig.args.length else 0) [] o.gmap as.length (envOf as) := by
    rw [hgm]; exact GAt.nil _ _ _ _
  exact block_okG hcG hh hpl hval hgs hl hw ht hn (by rwa [hhd]) (by rwa [hhd]) hgat hre

def after {rw : Width} (C : Calls) (bs : List Blk) (k : Nat) (M : Mem) (t : List Answer) : Except Halt (Exit rw) → Except Halt (BitVec rw.bits × Mem)
  | .error e => .error e
  | .ok (.ret r) => .ok (r, M)
  | .ok (.jump h as m) => outer rw C bs k h as m M t

def Goes1 (o : OFn) (sS : State) (free : Bool) (M mj : Mem) (k : Nat) (s : State) (x : Except Halt (BitVec o.u.sig.ret.bits × Mem)) : Prop :=
  (∀ r M', x = .ok (r, M') →
    ∃ mj' j t, runN j s = some t ∧ Done o.u (onMem sS mj') t r ∧ Lent img sS.sp o.u.sig.depth M' mj' ∧ Same free M mj M' mj') ∧
  x ≠ .error .asked ∧ (x = .error .fuel → (runN k s).isSome = true)

theorem halts {M mj : Mem} {k : Nat} {s : State} {e : Halt} (h : e ≠ .fuel ∧ e ≠ .asked) :
    Goes1 (img := img) o sS free M mj k s (.error e) :=
  ⟨fun _ _ hr => (by cases hr), fun hr => h.2 (by cases hr; rfl), fun hr => absurd (by cases hr; rfl) h.1⟩

theorem go_jump_agree {rw : Width} (C : Calls) (p : Prog) : ∀ {n : Nat} {ρ : Env} {m : Mem} {h : Nat} {as : List Val} {m' : Mem},
    p.go (rw := rw) C n ρ m = .ok (.jump h as m') → ∃ n' ρ' ws, n ≤ n' ∧ Agree n ρ' ρ ∧ (h, ws) ∈ jumpEs p ∧ as = argVals ρ' ws := by
  induction p with
  | ret _ => intro _ _ _ _ _ _ hg; cases hg
  | jump h as =>
    intro n ρ m h' as' m' hg
    cases hg
    exact ⟨n, ρ, as, Nat.le_refl _, Agree.refl _ _, List.mem_cons_self, rfl⟩
  | bind w r k ih =>
    intro n ρ m h' as' m' hg
    obtain ⟨n', ρ', ws, hle, hag, hmem, heq⟩ := ih hg
    refine ⟨n', ρ', ws, by omega, fun i hi => (hag i (by omega)).trans ?_, hmem, heq⟩
    simp [Env.set, Nat.ne_of_lt hi]
  | ite c t f iht ihf =>
    intro n ρ m h' as' m' hg
    simp only [Prog.go] at hg
    split at hg
    · obtain ⟨n', ρ', ws, hle, hag, hmem, heq⟩ := iht hg
      exact ⟨n', ρ', ws, hle, hag, List.mem_append_left _ hmem, heq⟩
    · obtain ⟨n', ρ', ws, hle, hag, hmem, heq⟩ := ihf hg
      exact ⟨n', ρ', ws, hle, hag, List.mem_append_right _ hmem, heq⟩
  | callT w g as k ih =>
    intro n ρ m h' as' m' hg
    obtain ⟨n', ρ', ws, hle, hag, hmem, heq⟩ := ih hg
    refine ⟨n', ρ', ws, by omega, fun i hi => (hag i (by omega)).trans ?_, hmem, heq⟩
    simp [Env.set, Nat.ne_of_lt hi]
  | callP w g as k ih =>
    intro n ρ m h' as' m' hg
    simp only [Prog.go] at hg
    split at hg
    · obtain ⟨n', ρ', ws, hle, hag, hmem, heq⟩ := ih hg
      refine ⟨n', ρ', ws, by omega, fun i hi => (hag i (by omega)).trans ?_, hmem, heq⟩
      simp [Env.set, Nat.ne_of_lt hi]
    · cases hg
  | load w off k ih =>
    intro n ρ m h' as' m' hg
    simp only [Prog.go] at hg
    split at hg
    · obtain ⟨n', ρ', ws, hle, hag, hmem, heq⟩ := ih hg
      refine ⟨n', ρ', ws, by omega, fun i hi => (hag i (by omega)).trans ?_, hmem, heq⟩
      simp [Env.set, Nat.ne_of_lt hi]
    · cases hg
  | store w size off v k ih =>
    intro n ρ m h' as' m' hg
    simp only [Prog.go] at hg
    split at hg
    · exact ih hg
    · cases hg

theorem gAt_of_jump {g0 : Nat} {gs : List (BitVec 64)} {gmap : List (Nat × Nat × Nat)} {n : Nat} {ρ : Env} {ws : List (Width × E)}
    (hgat : GAt g0 gs gmap n ρ) (hgok : gArgsOk g0 gs.length ws = true)
    (hbd : ∀ k m off, (k, m, off) ∈ gmap → m < gs.length) :
    GAt 0 gs gmap (argVals ρ ws).length (envOf (argVals ρ ws)) := by
  intro k m off hm
  have hm_lt : m < gs.length := hbd k m off hm
  obtain ⟨hv, hlt⟩ := hgat k m off hm
  have hw := List.all_eq_true.1 hgok m (List.mem_range.2 hm_lt)
  simp only [beq_iff_eq] at hw
  have hmlen : m < ws.length := by
    rcases Nat.lt_or_ge m ws.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hw; cases hw
  refine ⟨by unfold argVals; rw [List.length_map, Nat.zero_add]; exact hmlen, ?_⟩
  unfold envOf argVals
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, hw, Option.map_some, Option.getD_some, Nat.zero_add, E.ev, hlt]
  rfl

theorem outer_okG (hc : o.checkG bs = true) (hh : Host img base callee o.u C o.room free sS)
    {data : Nat → BitVec 64} (hpl : Placed img base o.u.code callee data) (hval : Holds img o.u.data data)
    {gs : List (BitVec 64)} (hgs : GMapOk o gs data) (k : Nat) : ∀ {M mj : Mem},
    Lent img sS.sp o.u.sig.depth M mj → World o.u (onMem sS mj) → ∀ {h : Nat} {t : Head} {as : List Val} {m : Mem} {s : State},
    o.u.heads[h]? = some t → (headAt o h t).st.n = as.length →
    Rel o.u (onMem sS mj) (envOf as) (headAt o h t).st m s → s.pc = pcOf base (headAt o h t).pc →
    GAt (if h = 0 then o.u.sig.args.length else 0) gs o.gmap as.length (envOf as) → (∃ i, runN i sS = some s) →
    ∃ ans : List Answer, (free = false → ans = []) ∧ Heard o.u base s ans ∧ Goes1 (img := img) o sS free M mj k s (outer o.u.sig.ret C bs k h as m M ans) := by
  induction k with
  | zero =>
    exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨[], fun _ => rfl, heard_nil, fun _ _ h => (by cases h), fun h => (by cases h), fun _ => rfl⟩
  | succ k ih =>
    intro M mj hl hw h t as m s ht hn hr hpc hgat hre
    obtain ⟨_, _, _, hbd, _, hno0⟩ := ocheckG_ok hc
    have hlt : h < o.u.heads.length := by
      rcases Nat.lt_or_ge h o.u.heads.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at ht; cases ht
    obtain ⟨as0, k0, h1⟩ := block_okG hc hh hpl hval hgs hl hw ht hn hr hpc hgat hre
    rcases h1 with ⟨n, ρ', M1, mj1, s1, h2, ⟨i1, d, hd, h3, h6⟩, htr, h4, h5⟩ | ⟨htr, h1⟩
    · have hre1 : ∃ i, runN i sS = some s1 := by
        obtain ⟨i, hi⟩ := hre
        exact ⟨i + i1, by rw [runN_of hi]; exact h3⟩
      have hg := go_run (rw := o.u.sig.ret) (C.on M1) (blockAt bs h).body n ρ' m
      have open_ (t : List Answer) : outer o.u.sig.ret C bs (k + 1) h as m M (as0 ++ t) =
          after C bs k M1 t ((blockAt bs h).body.go (rw := o.u.sig.ret) (C.on M1) n ρ' m) := by
        rw [outer, h2]
        dsimp only
        cases (blockAt bs h).body.go (rw := o.u.sig.ret) (C.on M1) n ρ' m with
        | error e => rfl
        | ok x => cases x <;> rfl
      rcases h6 with ⟨j, t', hj, g1, ⟨r, g2, g3⟩ | ⟨h', as', m', g2, g3⟩⟩ | ⟨g1, _⟩
      · refine ⟨as0 ++ [], fun h => by rw [k0 h]; rfl, ⟨s1, htr.trans ⟨0, rfl⟩⟩, ?_⟩
        rw [open_]
        cases hgo : (blockAt bs h).body.go (rw := o.u.sig.ret) (C.on M1) n ρ' m with
        | error e => exact halts (go_halt _ _ _ _ _ _ hgo)
        | ok x =>
          cases x with
          | ret r'' =>
            have := (hg.1 _ hgo (fun _ _ _ => none)).symm.trans (g3 (fun _ _ _ => none))
            cases this
            refine ⟨fun r' M' hr => ?_, fun hr => (by cases hr), fun hr => (by cases hr)⟩
            cases hr
            exact ⟨mj1, i1 + j, t', by rw [runN_of h3]; exact g1, g2, h4, h5⟩
          | jump h' as' m' =>
            have := (hg.2 _ _ _ hgo (fun _ _ _ => none)).symm.trans (g3 (fun _ _ _ => none))
            cases this
      · obtain ⟨th, ght, gwd, ghr, gpc⟩ := g2
        have hjnz : h' ≠ 0 → (∃ ws, (h', ws) ∈ jumpEs (blockAt bs h).body ∧ ∃ n' ρ'', n ≤ n' ∧ Agree n ρ'' ρ' ∧ as' = argVals ρ'' ws) →
            ∃ ans : List Answer, (free = false → ans = []) ∧ Heard o.u base s ans ∧
              Goes1 (img := img) o sS free M mj (k + 1) s (outer o.u.sig.ret C bs (k + 1) h as m M ans) := by
          intro hnz ⟨ws, hmem, n', ρ'', hle', hag', heq'⟩
          have hhd' : headAt o h' th = th := ite_eq_right hnz
          have hgn : (headAt o h' th).st.n = as'.length := by
            rw [hhd', (hh.su.heads h' th ght).2, ← gwd, List.length_map]
          have ⟨hlem, hagm⟩ := runs_mono (h2 [])
          have hgat1 : GAt (if h = 0 then o.u.sig.args.length else 0) gs o.gmap n ρ' := hgat.agree hagm hlem
          have hgat2 : GAt (if h = 0 then o.u.sig.args.length else 0) gs o.gmap n' ρ'' := hgat1.agree hag' hle'
          have hgat' : GAt (if h' = 0 then o.u.sig.args.length else 0) gs o.gmap as'.length (envOf as') := by
            simp only [hnz, ite_false]
            rw [heq']
            exact gAt_of_jump hgat2 (by rw [hgs.1]; exact (hno0 h hlt (h', ws) hmem).2) (fun k m off hm => hgs.1 ▸ hbd k m off hm)
          obtain ⟨as1, k1, kt, ih⟩ := ih h4 (world_on hw h5) ght hgn (by rwa [hhd']) (by rwa [hhd']) hgat'
            (by obtain ⟨i, hi⟩ := hre1; exact ⟨i + j, by rw [runN_of hi]; exact g1⟩)
          refine ⟨as0 ++ as1, fun h => by rw [k0 h, k1 h]; rfl, by obtain ⟨v, kt⟩ := kt; exact ⟨v, (htr.run g1).trans kt⟩, ?_⟩
          rw [open_]
          cases hgo : (blockAt bs h).body.go (rw := o.u.sig.ret) (C.on M1) n ρ' m with
          | error e => exact halts (go_halt _ _ _ _ _ _ hgo)
          | ok x =>
            cases x with
            | ret r'' =>
              have := (hg.1 _ hgo (fun _ _ _ => none)).symm.trans (g3 (fun _ _ _ => none))
              cases this
            | jump h'' as'' m'' =>
              obtain ⟨rfl, rfl, rfl⟩ := same_exit fun F => (hg.2 _ _ _ hgo F).symm.trans (g3 F)
              obtain ⟨p1, p2, p3⟩ := ih
              refine ⟨fun r' M' hr => ?_, p2, fun hr => ?_⟩
              · obtain ⟨mj2, j2, t2, q1, q2, q3, q4⟩ := p1 r' M' hr
                exact ⟨mj2, i1 + (j + j2), t2, by rw [runN_of h3, runN_of g1]; exact q1, q2, q3, h5.trans q4⟩
              · refine runN_prefix (b := i1 + j - 1) ?_
                rw [show k + 1 + (i1 + j - 1) = i1 + (j + k) by omega, runN_of h3, runN_of g1]
                exact p3 hr
        cases hgo : (blockAt bs h).body.go (rw := o.u.sig.ret) (C.on M1) n ρ' m with
        | error e =>
          refine ⟨as0 ++ [], fun h => by rw [k0 h]; rfl, ⟨s1, htr.trans ⟨0, rfl⟩⟩, ?_⟩
          rw [open_, hgo]
          exact halts (go_halt _ _ _ _ _ _ hgo)
        | ok x =>
          cases x with
          | ret r'' =>
            have := (hg.1 _ hgo (fun _ _ _ => none)).symm.trans (g3 (fun _ _ _ => none))
            cases this
          | jump h'' as'' m'' =>
            obtain ⟨rfl, rfl, rfl⟩ := same_exit fun F => (hg.2 _ _ _ hgo F).symm.trans (g3 F)
            obtain ⟨n', ρ'', ws, hle', hag', hmem, heq'⟩ := go_jump_agree _ _ hgo
            exact hjnz (hno0 h hlt (h'', ws) hmem).1 ⟨ws, hmem, n', ρ'', hle', hag', heq'⟩
      · refine ⟨as0 ++ [], fun h => by rw [k0 h]; rfl, ⟨s1, htr.trans ⟨0, rfl⟩⟩, ?_⟩
        rw [open_]
        cases hgo : (blockAt bs h).body.go (rw := o.u.sig.ret) (C.on M1) n ρ' m with
        | error e => exact halts (go_halt _ _ _ _ _ _ hgo)
        | ok x =>
          cases x with
          | ret r'' =>
            have := (hg.1 _ hgo (fun _ _ _ => none)).symm.trans (g1 (fun _ _ _ => none))
            cases this
          | jump h' as' m' =>
            have := (hg.2 _ _ _ hgo (fun _ _ _ => some 0)).symm.trans (g1 (fun _ _ _ => some 0))
            cases this
    · refine ⟨as0 ++ [], fun h => by rw [k0 h]; rfl, by rw [List.append_nil]; exact htr, ?_⟩
      obtain ⟨e, he⟩ := h1 []
      unfold outer
      rw [he]
      exact halts ⟨by simp, by simp⟩

theorem outer_ok (hc : o.check bs = true) (hh : Host img base callee o.u C o.room free sS) (k : Nat) : ∀ {M mj : Mem},
    Lent img sS.sp o.u.sig.depth M mj → World o.u (onMem sS mj) → ∀ {h : Nat} {as : List Val} {m : Mem} {s : State},
    At o.u base (onMem sS mj) h as m s → (∃ i, runN i sS = some s) →
    ∃ ans : List Answer, (free = false → ans = []) ∧ Heard o.u base s ans ∧ Goes1 (img := img) o sS free M mj k s (outer o.u.sig.ret C bs k h as m M ans) := by
  obtain ⟨hgl, hgm, hcG⟩ := ocheck_ok hc
  obtain ⟨data, hpl, hval⟩ := hh.su.placed
  intro M mj hl hw h as m s ha hre
  obtain ⟨t, ht, hwd, hr, hpc⟩ := ha
  have hhd : headAt o h t = t := by unfold headAt; split <;> simp [hgl]
  have hn : (headAt o h t).st.n = as.length := by
    rw [hhd, (hh.su.heads h t ht).2, ← hwd, List.length_map]
  have hgs : GMapOk o [] data := ⟨by simp [hgl], fun _ _ _ hm => by rw [hgm] at hm; cases hm⟩
  have hgat : GAt (if h = 0 then o.u.sig.args.length else 0) [] o.gmap as.length (envOf as) := by
    rw [hgm]; exact GAt.nil _ _ _ _
  exact outer_okG hcG hh hpl hval hgs k hl hw ht hn (by rwa [hhd]) (by rwa [hhd]) hgat hre

end

structure Lends (img : Mem) (depth : Nat) (s : State) (M : Mem) : Prop where
  mapped : ∀ a b, M a = some b → s.mem a = some b
  frame : ∀ a, (M a).isSome = true → ¬ InStack s.sp depth a
  code : ∀ a, (M a).isSome = true → img a = none

structure OPost (depth : Nat) (keep : List Nat) (free : Bool) (M M' : Mem) (s t : State) : Prop where
  pc : t.pc = gpr s 30
  sp : t.sp = s.sp
  regs : ∀ r, r ∈ keep → gpr t r = gpr s r
  fregs : ∀ r, r ∈ keep → 64 ≤ r → r < 96 → low64 t (r - 64) = low64 s (r - 64)
  buf : ∀ a b, M' a = some b → t.mem a = some b
  same : ∀ a, (M' a).isSome = (M a).isSome
  rest : free = false → ∀ a, ¬ InStack s.sp depth a → M a = none → t.mem a = s.mem a
  mapped : ∀ a, (s.mem a).isSome = true → (t.mem a).isSome = true

def Strange (img : Mem) (callee : Nat → BitVec 64) (o : OFn) (s : State) : Prop :=
  ∀ g, (.call g ∈ o.u.code ∨ .tail g ∈ o.u.code) → o.u.callees[g]? = none → Obeys img (callee g) o.room s

def OFn.free (o : OFn) : Bool := o.u.code.any fun c => match c with
  | .call g | .tail g => (o.u.callees[g]?).isNone
  | _ => false

theorem free_of {o : OFn} {g : Nat} (h : .call g ∈ o.u.code ∨ .tail g ∈ o.u.code) (hn : o.u.callees[g]? = none) : o.free = true := by
  unfold OFn.free
  rw [List.any_eq_true]
  rcases h with h | h
  · exact ⟨_, h, by show (o.u.callees[g]?).isNone = true; rw [hn]; rfl⟩
  · exact ⟨_, h, by show (o.u.callees[g]?).isNone = true; rw [hn]; rfl⟩

theorem calls_out_g {img : Mem} {base : BitVec 64} {callee : Nat → BitVec 64} {o : OFn} {bs : List Blk} {C : Calls}
    {gs : List (BitVec 64)}
    (hc : o.checkG bs = true) (hpl : ∃ data, Placed img base o.u.code callee data ∧ Holds img o.u.data data ∧ GMapOk o gs data)
    (hcal : CalleesOk img callee o.u C) (hf : FloatOk C) {s : State} {as : List Val} {M : Mem} (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hl : Lends img o.u.sig.depth s M)
    (hs : Strange img callee o s) (k : Nat) :
    ∃ ans : List Answer, (o.free = false → ans = []) ∧ Heard o.u base s ans ∧
      outer o.u.sig.ret C bs k 0 (as ++ gs.map Val.x) noMem M ans ≠ .error .asked ∧
      (outer o.u.sig.ret C bs k 0 (as ++ gs.map Val.x) noMem M ans = .error .fuel → (runN k s).isSome = true) ∧
      ∀ r M', outer o.u.sig.ret C bs k 0 (as ++ gs.map Val.x) noMem M ans = .ok (r, M') →
        ∃ j t, runN j s = some t ∧ ResAt t o.u.sig.ret r o.u.sig.fret ∧ OPost o.u.sig.depth o.u.sig.keep o.free M M' s t := by
  obtain ⟨c1, c2, c3, cgb, _, _⟩ := ocheckG_ok hc
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := shape_ok c1
  obtain ⟨data, hpld, hvald, hgs⟩ := hpl
  have hsu : Setup img base callee o.u C s :=
    ⟨⟨data, hpld, hvald⟩, hp.pc, hp.code, hp.apart, hp.pcAligned, h6, h8,
      hcal, ⟨hp.spAligned, hp.stack, h4, h3, h5, h7⟩, hf⟩
  have hh : Host img base callee o.u C o.room o.free s := ⟨hsu, fun g hg hn => ⟨free_of hg hn, hs g hg hn⟩, c3, c2⟩
  have hl' : Lent img s.sp o.u.sig.depth M s.mem := ⟨hl.mapped, hp.code, fun a h => ⟨hl.frame a h, hl.code a h⟩⟩
  obtain ⟨t0, ht0, hr0, hpc0, hn0⟩ := entry_onG c1 hgs.1 hp hw ha
  have hgat : GAt o.u.sig.args.length gs o.gmap (as ++ gs.map Val.x).length (envOf (as ++ gs.map Val.x)) :=
    GAt.entry o.u.sig.args.length as gs o.gmap (by rw [← hw, List.length_map])
      (fun k m off hm => by have := cgb k m off hm; rw [hgs.1]; exact this)
  obtain ⟨ans, g0, gh, g1, g2, g3⟩ := outer_okG hc hh hpld hvald hgs k hl' hsu.world ht0 hn0 hr0 hpc0 hgat ⟨0, rfl⟩
  refine ⟨ans, g0, gh, g2, g3, fun r M' hr => ?_⟩
  obtain ⟨mj', j, t, q1, ⟨q2, q3⟩, q4, q5⟩ := g1 r M' hr
  refine ⟨j, t, q1, q2, q3.pc, q3.sp, q3.regs, q3.fregs, fun a b hb => ?_, q5.dom, fun h a h1 h2 => ?_, fun a ha => q3.mapped a (q5.mapped a ha)⟩
  · have h9 := (q4.off a (by rw [hb]; rfl)).1
    exact (q3.mem a h9).trans (q4.sub a b hb)
  · exact (q3.mem a h1).trans (q5.rest h a h2)

theorem calls_out {img : Mem} {base : BitVec 64} {callee : Nat → BitVec 64} {o : OFn} {bs : List Blk} {C : Calls}
    (hc : o.check bs = true) (hpl : ∃ data, Placed img base o.u.code callee data ∧ Holds img o.u.data data)
    (hcal : CalleesOk img callee o.u C) (hf : FloatOk C) {s : State} {as : List Val} {M : Mem} (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hl : Lends img o.u.sig.depth s M)
    (hs : Strange img callee o s) (k : Nat) :
    ∃ ans : List Answer, (o.free = false → ans = []) ∧ Heard o.u base s ans ∧
      outer o.u.sig.ret C bs k 0 as noMem M ans ≠ .error .asked ∧
      (outer o.u.sig.ret C bs k 0 as noMem M ans = .error .fuel → (runN k s).isSome = true) ∧
      ∀ r M', outer o.u.sig.ret C bs k 0 as noMem M ans = .ok (r, M') →
        ∃ j t, runN j s = some t ∧ ResAt t o.u.sig.ret r o.u.sig.fret ∧ OPost o.u.sig.depth o.u.sig.keep o.free M M' s t := by
  obtain ⟨hgl, hgm, hcG⟩ := ocheck_ok hc
  obtain ⟨data, hpld, hvald⟩ := hpl
  have hgs : GMapOk o [] data := ⟨by simp [hgl], fun _ _ _ hm => by rw [hgm] at hm; cases hm⟩
  simpa using calls_out_g (gs := []) hcG ⟨data, hpld, hvald, hgs⟩ hcal hf hp hw ha hl hs k

theorem calls_plain_g {img : Mem} {base : BitVec 64} {callee : Nat → BitVec 64} {o : OFn} {bs : List Blk} {C : Calls}
    {gs : List (BitVec 64)}
    (hc : o.checkG bs = true) (hn : o.free = false)
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ Holds img o.u.data data ∧ GMapOk o gs data)
    (hcal : CalleesOk img callee o.u C) (hf : FloatOk C) {s : State} {as : List Val} {M : Mem} (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hl : Lends img o.u.sig.depth s M) (k : Nat) :
    outer o.u.sig.ret C bs k 0 (as ++ gs.map Val.x) noMem M [] ≠ .error .asked ∧
      (outer o.u.sig.ret C bs k 0 (as ++ gs.map Val.x) noMem M [] = .error .fuel → (runN k s).isSome = true) ∧
      ∀ r M', outer o.u.sig.ret C bs k 0 (as ++ gs.map Val.x) noMem M [] = .ok (r, M') →
        ∃ j t, runN j s = some t ∧ ResAt t o.u.sig.ret r o.u.sig.fret ∧ OPost o.u.sig.depth o.u.sig.keep false M M' s t := by
  obtain ⟨ans, h0, _, h1⟩ := calls_out_g hc hpl hcal hf hp hw ha hl
    (fun g hg hng => by rw [free_of hg hng] at hn; cases hn) k
  rw [h0 hn, hn] at h1
  exact h1

theorem calls_plain {img : Mem} {base : BitVec 64} {callee : Nat → BitVec 64} {o : OFn} {bs : List Blk} {C : Calls}
    (hc : o.check bs = true) (hn : o.free = false) (hpl : ∃ data, Placed img base o.u.code callee data ∧ Holds img o.u.data data)
    (hcal : CalleesOk img callee o.u C) (hf : FloatOk C) {s : State} {as : List Val} {M : Mem} (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hl : Lends img o.u.sig.depth s M) (k : Nat) :
    outer o.u.sig.ret C bs k 0 as noMem M [] ≠ .error .asked ∧
      (outer o.u.sig.ret C bs k 0 as noMem M [] = .error .fuel → (runN k s).isSome = true) ∧
      ∀ r M', outer o.u.sig.ret C bs k 0 as noMem M [] = .ok (r, M') →
        ∃ j t, runN j s = some t ∧ ResAt t o.u.sig.ret r o.u.sig.fret ∧ OPost o.u.sig.depth o.u.sig.keep false M M' s t := by
  obtain ⟨ans, h0, _, h1⟩ := calls_out hc hpl hcal hf hp hw ha hl
    (fun g hg hng => by rw [free_of hg hng] at hn; cases hn) k
  rw [h0 hn, hn] at h1
  exact h1

end A64Run

#print axioms A64Run.calls_out
#print axioms A64Run.calls_plain
#print axioms A64Run.calls_out_g
#print axioms A64Run.calls_plain_g
