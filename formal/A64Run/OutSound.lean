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
  | loadN hf off k ih =>
    intro n ρ m
    simp only [Prog.go, Prog.run]
    cases ldN m (off.ev ρ .x) hf with
    | none => exact ⟨fun r e => (by cases e), fun h as m' e => (by cases e)⟩
    | some v => exact ih _ _ _
  | storeN hf size off v k ih =>
    intro n ρ m
    simp only [Prog.go, Prog.run]
    cases stN size m (off.ev ρ .x) hf (v.ev ρ .w) with
    | none => exact ⟨fun r e => (by cases e), fun h as m' e => (by cases e)⟩
    | some v => exact ih _ _ _

theorem go_halt {rw : Width} (C : Calls) (p : Prog) : ∀ (n : Nat) (ρ : Env) (m : Mem) (e : Halt),
    p.go (rw := rw) C n ρ m = .error e → (e ≠ .fuel ∧ e ≠ .asked) ∧ ∀ pc, e ≠ .gone pc := by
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
      split <;> exact ⟨⟨by simp, by simp⟩, by simp⟩
  | load w off k ih =>
    intro n ρ m e h
    simp only [Prog.go] at h
    split at h
    · exact ih _ _ _ _ h
    · cases h
      exact ⟨⟨by simp, by simp⟩, by simp⟩
  | store w size off v k ih =>
    intro n ρ m e h
    simp only [Prog.go] at h
    split at h
    · exact ih _ _ _ _ h
    · cases h
      exact ⟨⟨by simp, by simp⟩, by simp⟩
  | loadN hf off k ih =>
    intro n ρ m e h
    simp only [Prog.go] at h
    split at h
    · exact ih _ _ _ _ h
    · cases h
      exact ⟨⟨by simp, by simp⟩, by simp⟩
  | storeN hf size off v k ih =>
    intro n ρ m e h
    simp only [Prog.go] at h
    split at h
    · exact ih _ _ _ _ h
    · cases h
      exact ⟨⟨by simp, by simp⟩, by simp⟩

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
  | loadN hf off k ih =>
    intro n ρ m h as' m' hg
    simp only [Prog.go] at hg
    split at hg
    · exact ih _ _ _ _ _ _ hg
    · cases hg
  | storeN hf size off v k ih =>
    intro n ρ m h as' m' hg
    simp only [Prog.go] at hg
    split at hg
    · exact ih _ _ _ _ _ _ hg
    · cases hg

def headAt (o : OFn) (h : Nat) (t : Head) : Head :=
  if h = 0 then { t with st := { t.st with n := t.st.n + o.globs.length } } else t

theorem ocheckT_ok {o : OFn} {bs : List Blk} (h : o.checkT bs = true) :
    o.u.shapeOk = true ∧ o.u.sig.exact = false ∧ o.u.callees.length ≤ outBase ∧
      (∀ k m off, (k, m, off) ∈ o.gmap → m < o.globs.length) ∧
      (∀ (h : Nat) (t : Head), o.u.heads[h]? = some t →
        blockO o.u o.room (jumpToG (if h = 0 then o.u.sig.args.length else 0) o.globs.length o.u.heads) (o.js.getD h 0) (headAt o h t)
          (if h = 0 then o.u.sig.args.length else 0) o.gmap = .ok (blockAt bs h)) ∧
      (∀ h, h < o.u.heads.length → ∀ j ∈ jumpEs (blockAt bs h).body, j.1 ≠ 0 ∧ gArgsOk (if h = 0 then o.u.sig.args.length else 0) o.globs.length j.2 = true) := by
  simp only [OFn.checkT, OFn.gmapOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at h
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

theorem checkG_split {o : OFn} {bs : List Blk} (h : o.checkG bs = true) : o.checkT bs = true ∧ noTls o.u.code = true :=
  Bool.and_eq_true_iff.1 h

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

variable {img : Mem} {base : BitVec 64} {callee : Nat → BitVec 64} {o : OFn} {bs : List Blk} {C : Calls} {free : Loose} {sS : State} {K : Shelf} {V : State → BitVec 64 → Prop}

theorem tail_body_out {u : Fn} {mj' : Mem} {t : State} {M1 : Mem} {ρ' : Env} {n : Nat} {m : Mem} {e : E} {r : BitVec u.sig.ret.bits}
    (hdone : Done u (onMem sS mj') t r) (he : e.ev ρ' u.sig.ret = r) :
    Out u base (C.on M1) (onMem sS mj') 0 ρ' n m (.ret e) t :=
  .inl ⟨0, t, Nat.le_refl _, rfl, .inl ⟨r, hdone, fun F => by show some (e.ev ρ' u.sig.ret) = some r; rw [he]⟩⟩

theorem tailBlk_form {u : Fn} {pc g : Nat} {st : St} {l : List Move} {b : Blk} (h : tailBlk u pc st g l = .ok b) :
    ∃ mv, b = ⟨l ++ [mv], .ret (.var u.sig.ret (if u.sig.fret then st.n + 1 else st.n))⟩ := by
  unfold tailBlk at h
  split at h
  · split at h
    · cases h; exact ⟨_, rfl⟩
    · cases h
  · split at h
    · split at h
      · split at h
        · cases h
        · cases h; exact ⟨_, rfl⟩
      · cases h
    · cases h

theorem outBlk_form {u : Fn} {pc : Nat} {st : St} {l : List Move} {b : Blk} (h : outBlk u pc st l = .ok b) :
    ∃ w rn e, u.code[pc]? = some (.word w) ∧ decode w = some (.br rn) ∧ rdE st rn .x = some e ∧ tailBlk u pc st (regBase + pc) (l ++ [.live pc e]) = .ok b := by
  unfold outBlk at h
  split at h
  · rename_i w hw
    split at h
    · rename_i rn hd
      split at h
      · rename_i e he
        exact ⟨w, rn, e, hw, hd, he, h⟩
      · cases h
    · cases h
  · cases h

theorem gone_stops : ∀ {l : List Move}, endsGone l = true → ∀ q q' : Now, runs l q ≠ .ok q' := by
  intro l
  induction l with
  | nil => exact fun h => by cases h
  | cons s t ih =>
    intro h q q' hc
    unfold endsGone at h
    rw [List.any_cons, Bool.or_eq_true] at h
    simp only [runs] at hc
    split at hc
    · rename_i q1 h1
      rcases h with h | h
      · cases s
        case deal pc g D up as =>
          have h : D.gone = true := h
          simp only [Move.run, h, ite_true] at h1
          split at h1
          · cases h1
          · split at h1
            · split at h1 <;> cases h1
            · cases h1
        all_goals cases h
      · exact ih h _ _ hc
    · cases hc

def dry (bs : List Blk) : Bool := bs.all fun b => quiet b.moves

def Lone (l : List Move) : Prop := ∀ {F : Prop} (a : Answer), Fits F l [a]

theorem dry_at {bs : List Blk} (h : dry bs = true) (k : Nat) : quiet (blockAt bs k).moves = true := by
  unfold blockAt
  rw [List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_ge k bs.length with hk | hk
  · rw [List.getElem?_eq_getElem hk]
    exact List.all_eq_true.1 h _ (List.getElem_mem hk)
  · rw [List.getElem?_eq_none hk]
    rfl

theorem block_okG (hc : o.checkT bs = true) (hh : Host img base callee o.u C o.room free sS K V)
    {data : Nat → BitVec 64} (hpl : Placed img base o.u.code callee data) (hval : Holds img o.u.data data)
    {gs : List (BitVec 64)} (hgs : GMapOk o gs data) (htl : TlsAt o.u gs o.gmap sS)
    {M mj : Mem} (hl : Lent img sS.sp o.u.sig.depth M mj) (hw : World o.u (onMem sS mj))
    {h : Nat} {t : Head} {as : List Val} {m : Mem} {s : State} {hp0 : HeapB} (hV : View K hp0 sS M mj)
    (ht : o.u.heads[h]? = some t) (hn : (headAt o h t).st.n = as.length)
    (hr : Rel o.u (onMem sS mj) (envOf as) (headAt o h t).st m s) (hpc : s.pc = pcOf base (headAt o h t).pc)
    (hgat : GAt (if h = 0 then o.u.sig.args.length else 0) gs o.gmap as.length (envOf as))
    (hre : ∃ i, runN i sS = some s) :
    ∃ as0 : List Answer, Fits (Ahead s) (blockAt bs h).moves as0 ∧ ((∃ n ρ' M' mj' s' m' hp',
      (∀ t', runs (blockAt bs h).moves ⟨as.length, envOf as, M, as0 ++ t', m, hp0⟩ = .ok ⟨n, ρ', M', t', m', hp'⟩) ∧ (∃ i d, 1 ≤ i + d ∧ runN i s = some s' ∧
      Out o.u base (C.on M') (onMem sS mj') d ρ' n m' (blockAt bs h).body s') ∧
      Trace o.u base s as0 s' ∧ Lent img sS.sp o.u.sig.depth M' mj' ∧ Pace K sS (V s') free M mj hp0 M' mj' hp') ∨
      (Heard o.u base s as0 ∧ ∀ t', ∃ e, runs (blockAt bs h).moves ⟨as.length, envOf as, M, as0 ++ t', m, hp0⟩ = .error e ∧ Stuck o.u base s e)) := by
  obtain ⟨_, hx, _, _, h4, _⟩ := ocheckT_ok hc
  have h6 := h4 h t ht
  generalize hhd : headAt o h t = th at *
  have hd : GData gs o.gmap data := hgs.2
  unfold blockO at h6
  have firstD : (if Nat.beq (o.js.getD h 0) 0 = true then 1 else 0) + o.js.getD h 0 ≥ 1 := by
    split
    · omega
    · rename_i hj
      have : o.js.getD h 0 ≠ 0 := fun c => hj (by rw [c]; rfl)
      omega
  · split at h6
    · cases h6
    · rename_i st l hwalk
      obtain ⟨as0, k0, k1⟩ := walkL_ok hh hpl hval hd htl _ hl hw hV hwalk hr (by rwa [hn]) hpc hre
      have handleTail (hform : ∃ mvs, blockAt bs h = ⟨l ++ mvs, .ret (.var o.u.sig.ret (if o.u.sig.fret then st.n + 1 else st.n))⟩)
          (hgo : ∀ {ρ' : Env} {M' mj' m' : Mem} {hp' : HeapB} {s' : State}, Lent img sS.sp o.u.sig.depth M' mj' → World o.u (onMem sS mj') → View K hp' sS M' mj' →
            Rel o.u (onMem sS mj') ρ' st m' s' → s'.pc = pcOf base (th.pc + o.js.getD h 0) → (∃ i', runN i' sS = some s') →
            ∃ mvs, blockAt bs h = ⟨l ++ mvs, .ret (.var o.u.sig.ret (if o.u.sig.fret then st.n + 1 else st.n))⟩ ∧ Lone mvs ∧
              ((∃ (a : Answer) (n' : Nat) (ρ2 : Env) (M2 mj2 m2 : Mem) (hp2 : HeapB) (i : Nat) (t : State) (r : BitVec o.u.sig.ret.bits), free.f = true ∧
                (∀ l, runs mvs ⟨st.n, ρ', M', a :: l, m', hp'⟩ = .ok ⟨n', ρ2, M2, l, m2, hp2⟩) ∧ 1 ≤ i ∧ runN i s' = some t ∧ Trace o.u base s' [a] t ∧
                Done o.u (onMem sS mj2) t r ∧ (E.var o.u.sig.ret (if o.u.sig.fret then st.n + 1 else st.n)).ev ρ2 o.u.sig.ret = r ∧
                Lent img sS.sp o.u.sig.depth M2 mj2 ∧ Pace K sS (V t) free M' mj' hp' M2 mj2 hp2) ∨
              ∀ l, ∃ e, runs mvs ⟨st.n, ρ', M', l, m', hp'⟩ = .error e ∧ Stuck o.u base s' e)) :
          ∃ as0 : List Answer, Fits (Ahead s) (blockAt bs h).moves as0 ∧ ((∃ n ρ' M' mj' s' m' hp',
            (∀ t', runs (blockAt bs h).moves ⟨as.length, envOf as, M, as0 ++ t', m, hp0⟩ = .ok ⟨n, ρ', M', t', m', hp'⟩) ∧ (∃ i d, 1 ≤ i + d ∧ runN i s = some s' ∧
            Out o.u base (C.on M') (onMem sS mj') d ρ' n m' (blockAt bs h).body s') ∧
            Trace o.u base s as0 s' ∧ Lent img sS.sp o.u.sig.depth M' mj' ∧ Pace K sS (V s') free M mj hp0 M' mj' hp') ∨
            (Heard o.u base s as0 ∧ ∀ t', ∃ e, runs (blockAt bs h).moves ⟨as.length, envOf as, M, as0 ++ t', m, hp0⟩ = .error e ∧ Stuck o.u base s e)) := by
        rcases k1 with ⟨ρ', M', mj', s', m', hp', j1, ⟨⟨i, ji, j2⟩, jt⟩, j3, j4, j5, j6⟩ | k1
        · have hre' : ∃ i', runN i' sS = some s' := by
            obtain ⟨i0, hi0⟩ := hre
            exact ⟨i0 + i, by rw [runN_of hi0]; exact j2⟩
          obtain ⟨mv, hb, hmq, hmv⟩ := hgo j4 (world_on hh hw j5) (j5.next hV) j3 j6 hre'
          rw [hb]
          rcases hmv with ⟨a, n2, ρ2, M2, mj2, m2, hp2, i2, t', r, hfree, hrn, _, hrun2, htrace2, hdone, hev, hl2, hsame2⟩ | hmv
          · refine ⟨as0 ++ [a], fits_join (ahead_late j2) (j1 []) k0 (hmq a), .inl ⟨n2, ρ2, M2, mj2, t', m2, hp2,
              fun t' => ?_, ⟨i + i2, 0, by omega, by rw [runN_of j2]; exact hrun2, tail_body_out hdone hev⟩,
              jt.trans htrace2, hl2, j5.trans hsame2 fun a => hh.mono i2 s' t' a hrun2⟩⟩
            rw [runs_append, List.append_assoc, ← hn, j1]
            exact hrn t'
          · refine ⟨as0, fits_left k0, .inr ⟨⟨_, jt⟩, fun t' => ?_⟩⟩
            obtain ⟨e, he, hst⟩ := hmv t'
            exact ⟨e, by rw [runs_append, ← hn, j1]; exact he, hst.run j2⟩
        · obtain ⟨mv, hb⟩ := hform
          rw [hb]
          refine ⟨as0, fits_left k0, .inr ⟨k1.1, fun t' => ?_⟩⟩
          obtain ⟨e, he⟩ := k1.2 t'
          exact ⟨e, by rw [runs_append, ← hn, he.1], he.2⟩
      split at h6
      · rename_i hgone
        injection h6 with h6
        rw [← h6]
        refine ⟨as0, k0, ?_⟩
        dsimp only
        rw [← hn]
        rcases k1 with ⟨ρ', M', mj', s', m', hp', j1, _⟩ | k1
        · exact absurd (j1 []) (gone_stops hgone _ _)
        · exact .inr k1
      split at h6
      · rename_i hout
        obtain ⟨w, rn, e, hcode, hd, he, htb⟩ := outBlk_form h6
        obtain ⟨mv, hf⟩ := tailBlk_form htb
        refine handleTail ⟨[.live _ e, mv], by rw [hf, List.append_assoc]; rfl⟩ fun {ρ' M' mj' m' hp' s'} a1 a2 a3 a4 a5 a6 => ?_
        obtain ⟨mv', hb, hq, hmv⟩ := outO_ok hh a1 a2 a3 hcode hd hout htb a4 a5 a6
        refine ⟨[.live _ e, mv'], by rw [hb, List.append_assoc]; rfl, fun _ => fits_live (fits_ask hq), ?_⟩
        by_cases h0 : e.ev ρ' .x = 0#64
        · exact .inr fun l => ⟨.outside _, by rw [runs, show (Move.live _ e).run ⟨st.n, ρ', M', l, m', hp'⟩ = .error (.outside _) from ite_eq_left (beq_iff_eq.2 h0)], rfl, fun _ h => by cases h⟩
        · have hlive (as : List Answer) : runs [.live (th.pc + o.js.getD h 0) e, mv'] ⟨st.n, ρ', M', as, m', hp'⟩ = runs [mv'] ⟨st.n, ρ', M', as, m', hp'⟩ := by
            rw [runs, show (Move.live (th.pc + o.js.getD h 0) e).run ⟨st.n, ρ', M', as, m', hp'⟩ = .ok ⟨st.n, ρ', M', as, m', hp'⟩ from ite_eq_right (fun h => h0 (beq_iff_eq.1 h))]
          rcases hmv with ⟨a, n2, ρ2, M2, mj2, m2, hp2, i2, t', r, b1, b2, b3⟩ | hmv
          · exact .inl ⟨a, n2, ρ2, M2, mj2, m2, hp2, i2, t', r, b1, fun l => (hlive _).trans (b2 l), b3⟩
          · exact .inr fun l => (hmv l).imp fun e' he' => ⟨(hlive l).trans he'.1, he'.2⟩
      split at h6
      · rename_i g hcode
        split at h6
        · rename_i hnone
          exact handleTail ((tailBlk_form h6).imp' (fun mv => [mv]) fun _ h => h) fun {ρ' M' mj' m' hp' s'} a1 a2 a3 a4 a5 a6 =>
            (tailO_ok hh a1 a2 a3 hcode hnone h6 a4 a5 a6).imp' (fun mv => [mv]) fun _ h => ⟨h.1, fun _ => fits_ask h.2.1, h.2.2⟩
        · split at h6
          · rename_i p hp
            injection h6 with h6
            rw [← h6]
            refine ⟨as0, k0, ?_⟩
            dsimp only
            rw [← hn]
            rcases k1 with ⟨ρ', M', mj', s', m', hp', j1, ⟨⟨i, ji, j2⟩, jt⟩, j3, j4, j5, j6⟩ | k1
            · obtain ⟨hle, hag⟩ := runs_mono (j1 [])
              have hgat' : GAt (if h = 0 then o.u.sig.args.length else 0) gs o.gmap st.n ρ' :=
                (by rwa [hn] : GAt _ _ _ th.st.n (envOf as)).agree hag hle
              have h7 := liftO_okG hpl hval j4 hx (hh.on j4 (world_on hh hw j5).stack) _ _ _ _ _ _ hd _ _ _ _ _ _ _ hp j3 hgat' j6
              exact .inl ⟨_, ρ', M', mj', s', m', hp', j1, ⟨i, _, by omega, j2, h7⟩, jt, j4, j5⟩
            · exact .inr k1
          · cases h6
      · split at h6
        · rename_i p hp
          injection h6 with h6
          rw [← h6]
          refine ⟨as0, k0, ?_⟩
          dsimp only
          rw [← hn]
          rcases k1 with ⟨ρ', M', mj', s', m', hp', j1, ⟨⟨i, ji, j2⟩, jt⟩, j3, j4, j5, j6⟩ | k1
          · obtain ⟨hle, hag⟩ := runs_mono (j1 [])
            have hgat' : GAt (if h = 0 then o.u.sig.args.length else 0) gs o.gmap st.n ρ' :=
              (by rwa [hn] : GAt _ _ _ th.st.n (envOf as)).agree hag hle
            have h7 := liftO_okG hpl hval j4 hx (hh.on j4 (world_on hh hw j5).stack) _ _ _ _ _ _ hd _ _ _ _ _ _ _ hp j3 hgat' j6
            exact .inl ⟨_, ρ', M', mj', s', m', hp', j1, ⟨i, _, by omega, j2, h7⟩, jt, j4, j5⟩
          · exact .inr k1
        · cases h6

theorem block_ok (hc : o.check bs = true) (hh : Host img base callee o.u C o.room free sS K V) {M mj : Mem}
    (hl : Lent img sS.sp o.u.sig.depth M mj) (hw : World o.u (onMem sS mj)) {h : Nat} {as : List Val} {m : Mem} {s : State} {hp0 : HeapB} (hV : View K hp0 sS M mj)
    (ha : At o.u base (onMem sS mj) h as m s) (hre : ∃ i, runN i sS = some s) :
    ∃ as0 : List Answer, Fits (Ahead s) (blockAt bs h).moves as0 ∧ ((∃ n ρ' M' mj' s' m' hp',
      (∀ t, runs (blockAt bs h).moves ⟨as.length, envOf as, M, as0 ++ t, m, hp0⟩ = .ok ⟨n, ρ', M', t, m', hp'⟩) ∧ (∃ i d, 1 ≤ i + d ∧ runN i s = some s' ∧
      Out o.u base (C.on M') (onMem sS mj') d ρ' n m' (blockAt bs h).body s') ∧
      Trace o.u base s as0 s' ∧ Lent img sS.sp o.u.sig.depth M' mj' ∧ Pace K sS (V s') free M mj hp0 M' mj' hp') ∨
      (Heard o.u base s as0 ∧ ∀ t, ∃ e, runs (blockAt bs h).moves ⟨as.length, envOf as, M, as0 ++ t, m, hp0⟩ = .error e ∧ Stuck o.u base s e)) := by
  obtain ⟨hgl, hgm, hcG⟩ := ocheck_ok hc
  obtain ⟨data, hpl, hval⟩ := hh.su.placed
  obtain ⟨t, ht, hwd, hr, hpc⟩ := ha
  have hhd : headAt o h t = t := by unfold headAt; split <;> simp [hgl]
  have hn : (headAt o h t).st.n = as.length := by
    rw [hhd, (hh.su.heads h t ht).2, ← hwd, List.length_map]
  have hgs : GMapOk o [] data := ⟨by simp [hgl], fun _ _ _ hm => by rw [hgm] at hm; cases hm⟩
  have hgat : GAt (if h = 0 then o.u.sig.args.length else 0) [] o.gmap as.length (envOf as) := by
    rw [hgm]; exact GAt.nil _ _ _ _
  exact block_okG (checkG_split hcG).1 hh hpl hval hgs (.none_ (checkG_split hcG).2 _ _ _) hl hw hV ht hn (by rwa [hhd]) (by rwa [hhd]) hgat hre

def after {rw : Width} (C : Calls) (bs : List Blk) (k : Nat) (M : Mem) (t : List Answer) (hp : HeapB) : Except Halt (Exit rw) → Except Halt (BitVec rw.bits × Mem)
  | .error e => .error e
  | .ok (.ret r) => .ok (r, M)
  | .ok (.jump h as m) => outer rw C bs k h as m M t hp

def Goes1 (base : BitVec 64) (o : OFn) (sS : State) (K : Shelf) (V : State → BitVec 64 → Prop) (free : Loose) (M mj : Mem) (hp0 : HeapB) (k : Nat) (s : State) (x : Except Halt (BitVec o.u.sig.ret.bits × Mem)) : Prop :=
  (∀ r M', x = .ok (r, M') →
    ∃ mj' hp' j t, runN j s = some t ∧ Done o.u (onMem sS mj') t r ∧ Lent img sS.sp o.u.sig.depth M' mj' ∧ Pace K sS (V t) free M mj hp0 M' mj' hp') ∧
  x ≠ .error .asked ∧ (x = .error .fuel → (runN k s).isSome = true) ∧ ∀ pc, x = .error (.gone pc) → Leaves o.u base s pc

theorem halts {M mj : Mem} {hp0 : HeapB} {k : Nat} {s : State} {e : Halt} (h : e ≠ .fuel ∧ e ≠ .asked) (hg : ∀ pc, e = .gone pc → Leaves o.u base s pc) :
    Goes1 (img := img) base o sS K V free M mj hp0 k s (.error e) :=
  ⟨fun _ _ hr => (by cases hr), fun hr => h.2 (by cases hr; rfl), fun hr => absurd (by cases hr; rfl) h.1, fun pc hr => hg pc (by cases hr; rfl)⟩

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
  | loadN hf off k ih =>
    intro n ρ m h' as' m' hg
    simp only [Prog.go] at hg
    split at hg
    · obtain ⟨n', ρ', ws, hle, hag, hmem, heq⟩ := ih hg
      refine ⟨n', ρ', ws, by omega, fun i hi => (hag i (by omega)).trans ?_, hmem, heq⟩
      simp [Env.set, Nat.ne_of_lt hi]
    · cases hg
  | storeN hf size off v k ih =>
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

def Late (rw : Width) (C : Calls) (bs : List Blk) : Nat → Nat → Nat → List Val → Mem → Mem → HeapB → List Answer → Prop
  | 0, _, _, _, _, _, _, _ => True
  | k + 1, n, h, as, m, M, hp, ans => ∀ q, runs (blockAt bs h).moves ⟨as.length, envOf as, M, ans, m, hp⟩ = .ok q →
      (n = 0 → ∀ i, i ∈ triedM (blockAt bs h).moves as.length → q.ρ i = .x 0#64) ∧
        ∀ h' as' m', (blockAt bs h).body.go (rw := rw) (C.on q.M) q.n q.ρ q.z = .ok (.jump h' as' m') → Late rw C bs k (n - 1) h' as' m' q.M q.hp q.ans

theorem late_of {rw : Width} {C : Calls} {bs : List Blk} {k h : Nat} {as : List Val} {m M : Mem} {hp hp1 : HeapB} {as0 as1 : List Answer} {F : Prop} {N : Nat} {ρ' : Env} {M1 m1 : Mem}
    (h0 : Fits F (blockAt bs h).moves as0) (h1 : ∀ t, runs (blockAt bs h).moves ⟨as.length, envOf as, M, as0 ++ t, m, hp⟩ = .ok ⟨N, ρ', M1, t, m1, hp1⟩)
    {n : Nat} (hF : F → 0 < n)
    (h2 : ∀ h' as' m', (blockAt bs h).body.go (rw := rw) (C.on M1) N ρ' m1 = .ok (.jump h' as' m') → Late rw C bs k (n - 1) h' as' m' M1 hp1 as1) :
    Late rw C bs (k + 1) n h as m M hp (as0 ++ as1) := by
  intro q hq
  rw [h1 as1] at hq
  cases hq
  refine ⟨fun hn i hi => ?_, h2⟩
  have h3 := h1 []
  rw [List.append_nil] at h3
  exact fits_zero (fun h => absurd (hF h) (by omega)) h3 rfl h0 i hi

theorem outer_okG (hc : o.checkT bs = true) (hh : Host img base callee o.u C o.room free sS K V)
    {data : Nat → BitVec 64} (hpl : Placed img base o.u.code callee data) (hval : Holds img o.u.data data)
    {gs : List (BitVec 64)} (hgs : GMapOk o gs data) (htl : TlsAt o.u gs o.gmap sS) (k : Nat) : ∀ {M mj : Mem},
    Lent img sS.sp o.u.sig.depth M mj → World o.u (onMem sS mj) → ∀ {h : Nat} {t : Head} {as : List Val} {m : Mem} {s : State} {hp0 : HeapB},
    o.u.heads[h]? = some t → (headAt o h t).st.n = as.length →
    Rel o.u (onMem sS mj) (envOf as) (headAt o h t).st m s → s.pc = pcOf base (headAt o h t).pc →
    GAt (if h = 0 then o.u.sig.args.length else 0) gs o.gmap as.length (envOf as) → (∃ i, runN i sS = some s) → View K hp0 sS M mj →
    ∃ ans : List Answer, (dry bs = true → ans = []) ∧ Heard o.u base s ans ∧ (∀ n, LastBy n s → Late o.u.sig.ret C bs k n h as m M hp0 ans) ∧
      Goes1 (img := img) base o sS K V free M mj hp0 k s (outer o.u.sig.ret C bs k h as m M ans hp0) := by
  induction k with
  | zero =>
    intros; exact ⟨[], fun _ => rfl, heard_nil, fun _ _ => trivial, fun _ _ h => (by cases h), fun h => (by cases h), fun _ => rfl, fun _ h => by cases h⟩
  | succ k ih =>
    intro M mj hl hw h t as m s hp0 ht hn hr hpc hgat hre hV
    obtain ⟨_, _, _, hbd, _, hno0⟩ := ocheckT_ok hc
    have hlt : h < o.u.heads.length := by
      rcases Nat.lt_or_ge h o.u.heads.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at ht; cases ht
    obtain ⟨as0, k0, h1⟩ := block_okG hc hh hpl hval hgs htl hl hw hV ht hn hr hpc hgat hre
    rcases h1 with ⟨n, ρ', M1, mj1, s1, m1, hp1, h2, ⟨i1, d, hd, h3, h6⟩, htr, h4, h5⟩ | ⟨htr, h1⟩
    · have hre1 : ∃ i, runN i sS = some s1 := by
        obtain ⟨i, hi⟩ := hre
        exact ⟨i + i1, by rw [runN_of hi]; exact h3⟩
      have hg := go_run (rw := o.u.sig.ret) (C.on M1) (blockAt bs h).body n ρ' m1
      have open_ (t : List Answer) : outer o.u.sig.ret C bs (k + 1) h as m M (as0 ++ t) hp0 =
          after C bs k M1 t hp1 ((blockAt bs h).body.go (rw := o.u.sig.ret) (C.on M1) n ρ' m1) := by
        rw [outer, h2]
        dsimp only
        cases (blockAt bs h).body.go (rw := o.u.sig.ret) (C.on M1) n ρ' m1 with
        | error e => rfl
        | ok x => cases x <;> rfl
      rcases h6 with ⟨j, t', hj, g1, ⟨r, g2, g3⟩ | ⟨h', as', m', g2, g3⟩⟩ | ⟨g1, _⟩
      · refine ⟨as0 ++ [], fun h => by rw [fits_quiet k0 (dry_at h _)]; rfl, ⟨s1, htr.trans ⟨0, rfl⟩⟩, fun _ hn => late_of k0 h2 (last_ahead hn) fun _ _ _ hgo => ?_, ?_⟩
        · have := (hg.2 _ _ _ hgo (fun _ _ _ => none)).symm.trans (g3 (fun _ _ _ => none))
          cases this
        rw [open_]
        cases hgo : (blockAt bs h).body.go (rw := o.u.sig.ret) (C.on M1) n ρ' m1 with
        | error e => exact halts (go_halt _ _ _ _ _ _ hgo).1 fun pc h => absurd h ((go_halt _ _ _ _ _ _ hgo).2 pc)
        | ok x =>
          cases x with
          | ret r'' =>
            have := (hg.1 _ hgo (fun _ _ _ => none)).symm.trans (g3 (fun _ _ _ => none))
            cases this
            refine ⟨fun r' M' hr => ?_, fun hr => (by cases hr), fun hr => (by cases hr), fun _ hr => by cases hr⟩
            cases hr
            exact ⟨mj1, hp1, i1 + j, t', by rw [runN_of h3]; exact g1, g2, h4, h5.up fun a => hh.mono j s1 t' a g1⟩
          | jump h' as' m' =>
            have := (hg.2 _ _ _ hgo (fun _ _ _ => none)).symm.trans (g3 (fun _ _ _ => none))
            cases this
      · obtain ⟨th, ght, gwd, ghr, gpc⟩ := g2
        have hjnz : h' ≠ 0 → (∃ ws, (h', ws) ∈ jumpEs (blockAt bs h).body ∧ ∃ n' ρ'', n ≤ n' ∧ Agree n ρ'' ρ' ∧ as' = argVals ρ'' ws) →
            ∃ ans : List Answer, (dry bs = true → ans = []) ∧ Heard o.u base s ans ∧ (∀ n, LastBy n s → Late o.u.sig.ret C bs (k + 1) n h as m M hp0 ans) ∧
              Goes1 (img := img) base o sS K V free M mj hp0 (k + 1) s (outer o.u.sig.ret C bs (k + 1) h as m M ans hp0) := by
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
          obtain ⟨as1, k1, kt, kl, ih⟩ := ih (s := t') h4 (world_on hh hw h5) ght hgn (by rwa [hhd']) (by rwa [hhd']) hgat'
            (by obtain ⟨i, hi⟩ := hre1; exact ⟨i + j, by rw [runN_of hi]; exact g1⟩) (h5.next hV)
          refine ⟨as0 ++ as1, fun h => by rw [fits_quiet k0 (dry_at h _), k1 h]; rfl, by obtain ⟨v, kt⟩ := kt; exact ⟨v, (htr.run g1).trans kt⟩,
            fun _ hn => late_of k0 h2 (last_ahead hn) fun _ _ _ hgo => ?_, ?_⟩
          · obtain ⟨rfl, rfl, rfl⟩ := same_exit fun F => (hg.2 _ _ _ hgo F).symm.trans (g3 F)
            exact kl _ (last_late (i := i1 + j) (by rw [runN_of h3]; exact g1) (by omega) hn)
          rw [open_]
          cases hgo : (blockAt bs h).body.go (rw := o.u.sig.ret) (C.on M1) n ρ' m1 with
          | error e => exact halts (go_halt _ _ _ _ _ _ hgo).1 fun pc h => absurd h ((go_halt _ _ _ _ _ _ hgo).2 pc)
          | ok x =>
            cases x with
            | ret r'' =>
              have := (hg.1 _ hgo (fun _ _ _ => none)).symm.trans (g3 (fun _ _ _ => none))
              cases this
            | jump h'' as'' m'' =>
              obtain ⟨rfl, rfl, rfl⟩ := same_exit fun F => (hg.2 _ _ _ hgo F).symm.trans (g3 F)
              obtain ⟨p1, p2, p3, p4⟩ := ih
              refine ⟨fun r' M' hr => ?_, p2, fun hr => ?_, fun pc hr => ((p4 pc hr).run g1).run h3⟩
              · obtain ⟨mj2, hp2, j2, t2, q1, q2, q3, q4⟩ := p1 r' M' hr
                exact ⟨mj2, hp2, i1 + (j + j2), t2, by rw [runN_of h3, runN_of g1]; exact q1, q2, q3, h5.trans q4 fun a h => hh.mono j2 t' t2 a q1 (hh.mono j s1 t' a g1 h)⟩
              · refine runN_prefix (b := i1 + j - 1) ?_
                rw [show k + 1 + (i1 + j - 1) = i1 + (j + k) by omega, runN_of h3, runN_of g1]
                exact p3 hr
        cases hgo : (blockAt bs h).body.go (rw := o.u.sig.ret) (C.on M1) n ρ' m1 with
        | error e =>
          refine ⟨as0 ++ [], fun h => by rw [fits_quiet k0 (dry_at h _)]; rfl, ⟨s1, htr.trans ⟨0, rfl⟩⟩,
            fun _ hn => late_of k0 h2 (last_ahead hn) fun _ _ _ hj => (by rw [hgo] at hj; cases hj), ?_⟩
          rw [open_, hgo]
          exact halts (go_halt _ _ _ _ _ _ hgo).1 fun pc h => absurd h ((go_halt _ _ _ _ _ _ hgo).2 pc)
        | ok x =>
          cases x with
          | ret r'' =>
            have := (hg.1 _ hgo (fun _ _ _ => none)).symm.trans (g3 (fun _ _ _ => none))
            cases this
          | jump h'' as'' m'' =>
            obtain ⟨rfl, rfl, rfl⟩ := same_exit fun F => (hg.2 _ _ _ hgo F).symm.trans (g3 F)
            obtain ⟨n', ρ'', ws, hle', hag', hmem, heq'⟩ := go_jump_agree _ _ hgo
            exact hjnz (hno0 h hlt (h'', ws) hmem).1 ⟨ws, hmem, n', ρ'', hle', hag', heq'⟩
      · refine ⟨as0 ++ [], fun h => by rw [fits_quiet k0 (dry_at h _)]; rfl, ⟨s1, htr.trans ⟨0, rfl⟩⟩, fun _ hn => late_of k0 h2 (last_ahead hn) fun _ _ _ hgo => ?_, ?_⟩
        · have := (hg.2 _ _ _ hgo (fun _ _ _ => some 0)).symm.trans (g1 (fun _ _ _ => some 0))
          cases this
        rw [open_]
        cases hgo : (blockAt bs h).body.go (rw := o.u.sig.ret) (C.on M1) n ρ' m1 with
        | error e => exact halts (go_halt _ _ _ _ _ _ hgo).1 fun pc h => absurd h ((go_halt _ _ _ _ _ _ hgo).2 pc)
        | ok x =>
          cases x with
          | ret r'' =>
            have := (hg.1 _ hgo (fun _ _ _ => none)).symm.trans (g1 (fun _ _ _ => none))
            cases this
          | jump h' as' m' =>
            have := (hg.2 _ _ _ hgo (fun _ _ _ => some 0)).symm.trans (g1 (fun _ _ _ => some 0))
            cases this
    · obtain ⟨e, he⟩ := h1 []
      refine ⟨as0 ++ [], fun h => by rw [fits_quiet k0 (dry_at h _)]; rfl, by rw [List.append_nil]; exact htr, fun _ _ q hq => (by rw [he.1] at hq; cases hq), ?_⟩
      unfold outer
      rw [he.1]
      exact halts ⟨fun h => (by rw [h] at he; cases he.2.1), fun h => (by rw [h] at he; cases he.2.1)⟩ he.2.2

theorem outer_ok (hc : o.check bs = true) (hh : Host img base callee o.u C o.room free sS K V) (k : Nat) : ∀ {M mj : Mem},
    Lent img sS.sp o.u.sig.depth M mj → World o.u (onMem sS mj) → ∀ {h : Nat} {as : List Val} {m : Mem} {s : State},
    ∀ {hp0 : HeapB}, At o.u base (onMem sS mj) h as m s → (∃ i, runN i sS = some s) → View K hp0 sS M mj →
    ∃ ans : List Answer, (dry bs = true → ans = []) ∧ Heard o.u base s ans ∧ Goes1 (img := img) base o sS K V free M mj hp0 k s (outer o.u.sig.ret C bs k h as m M ans hp0) := by
  obtain ⟨hgl, hgm, hcG⟩ := ocheck_ok hc
  obtain ⟨data, hpl, hval⟩ := hh.su.placed
  intro M mj hl hw h as m s hp0 ha hre hV
  obtain ⟨t, ht, hwd, hr, hpc⟩ := ha
  have hhd : headAt o h t = t := by unfold headAt; split <;> simp [hgl]
  have hn : (headAt o h t).st.n = as.length := by
    rw [hhd, (hh.su.heads h t ht).2, ← hwd, List.length_map]
  have hgs : GMapOk o [] data := ⟨by simp [hgl], fun _ _ _ hm => by rw [hgm] at hm; cases hm⟩
  have hgat : GAt (if h = 0 then o.u.sig.args.length else 0) [] o.gmap as.length (envOf as) := by
    rw [hgm]; exact GAt.nil _ _ _ _
  obtain ⟨ans, h1, h2, _, h3⟩ := outer_okG (checkG_split hcG).1 hh hpl hval hgs (.none_ (checkG_split hcG).2 _ _ _) k hl hw ht hn (by rwa [hhd]) (by rwa [hhd]) hgat hre hV
  exact ⟨ans, h1, h2, h3⟩

end

structure Lends (img : Mem) (depth : Nat) (s : State) (M : Mem) : Prop where
  mapped : ∀ a b, M a = some b → s.mem a = some b
  frame : ∀ a, (M a).isSome = true → ¬ InStack s.sp depth a
  code : ∀ a, (M a).isSome = true → img a = none

structure OPost (W : BitVec 64 → Prop) (depth : Nat) (keep : List Nat) (free : Loose) (M M' : Mem) (s t : State) (H : HeapB := []) : Prop where
  pc : t.pc = gpr s 30
  sp : t.sp = s.sp
  regs : ∀ r, r ∈ keep → gpr t r = gpr s r
  fregs : ∀ r, r ∈ keep → 64 ≤ r → r < 96 → low64 t (r - 64) = low64 s (r - 64)
  buf : ∀ a b, M' a = some b → t.mem a = some b
  same : free.h = false → ∀ a, (M' a).isSome = (M a).isSome
  grow : ∀ a, (M' a).isSome = true → (M a).isSome = true ∨ W a
  rest : free.f = false → free.h = false → ∀ a, ¬ InStack s.sp depth a → M a = none → t.mem a = s.mem a
  mapped : ∀ a, (free.h = false ∨ InStack s.sp depth a ∨ (M a).isSome = true ∧ inAny H a = false) → (s.mem a).isSome = true → (t.mem a).isSome = true

def byReg (w : BitVec 32) : Bool := match decode w with
  | some i => (viaReg i).isSome
  | none => false

def OFn.free (o : OFn) : Bool := (!o.u.outs.isEmpty) || o.u.code.any fun c => match c with
  | .call g | .tail g => (o.u.callees[g]?).isNone
  | .word w => byReg w
  | _ => false

def OFn.loose (o : OFn) : Loose := ⟨o.free, o.free && o.u.deals.any (·.2.heapy)⟩

theorem heap_of {o : OFn} {g : Nat} (hf : o.free = true) (h : (o.u.dealOf g).heapy = true) : o.loose.h = true := by
  show (o.free && _) = true
  rw [hf, Bool.true_and, List.any_eq_true]
  unfold Fn.dealOf Fn.deal at h
  cases hd : o.u.deals.find? fun p => p.1 == g with
  | none => rw [hd] at h; cases h
  | some p => rw [hd] at h; exact ⟨p, List.mem_of_find?_eq_some hd, h⟩

theorem free_reg {o : OFn} {pc : Nat} {w : BitVec 32} {i : Instr} {rn : Reg} (h : o.u.code[pc]? = some (.word w)) (hd : decode w = some i)
    (hv : outReg o.u pc i = some rn) : o.free = true := by
  unfold OFn.free
  rw [Bool.or_eq_true]
  unfold outReg at hv
  split at hv
  · exact .inr (List.any_eq_true.2 ⟨_, List.mem_of_getElem? h, by show byReg w = true; unfold byReg; rw [hd]; rfl⟩)
  · split at hv
    · rename_i hc
      refine .inl ?_
      cases ho : o.u.outs with
      | nil => rw [ho] at hc; cases hc
      | cons _ _ => rfl
    · cases hv
  · cases hv

theorem free_of {o : OFn} {g : Nat} (h : .call g ∈ o.u.code ∨ .tail g ∈ o.u.code) (hn : o.u.callees[g]? = none) : o.free = true := by
  unfold OFn.free
  rw [Bool.or_eq_true, List.any_eq_true]
  refine .inr ?_
  rcases h with h | h
  · exact ⟨_, h, by show (o.u.callees[g]?).isNone = true; rw [hn]; rfl⟩
  · exact ⟨_, h, by show (o.u.callees[g]?).isNone = true; rw [hn]; rfl⟩

def shelf (own : Mem → HeapB → Prop) (o : OFn) (s : State) (M : Mem) (H : HeapB) : Shelf where
  own := own
  lasting := fun a => (M a).isSome = true ∧ inAny H a = false
  frame := InStack s.sp o.u.sig.depth
  calm := !o.loose.h

def Strange (img : Mem) (base : BitVec 64) (callee : Nat → BitVec 64) (o : OFn) (M : Mem) (s : State) (H : HeapB := []) : Prop :=
  ∃ own : Mem → HeapB → Prop, (shelf own o s M H).Laws ∧ own s.mem H ∧
    (∀ g, (.call g ∈ o.u.code ∨ .tail g ∈ o.u.code) → o.u.callees[g]? = none → Obeys img (callee g) o.room s (shelf own o s M H) (o.u.dealOf g)) ∧
    ∀ (pc : Nat) w i rn, o.u.code[pc]? = some (.word w) → decode w = some i → outReg o.u pc i = some rn →
      Returns1 img (pcOf base pc) o.room s (shelf own o s M H) (o.u.dealOf (regBase + pc))

def noBlocks : Mem → HeapB → Prop := fun _ hp => hp = []

theorem noBlocks_laws (o : OFn) (s : State) (M : Mem) (H : HeapB) : (shelf noBlocks o s M H).Laws where
  keep := fun _ _ _ h _ _ => h
  mapped := fun _ hp _ h ha => by
    have h : hp = [] := h
    subst h
    cases ha
  starts := fun _ hp h => by
    have h : hp = [] := h
    subst h
    exact List.nodup_nil

theorem Strange.plain {img : Mem} {base : BitVec 64} {callee : Nat → BitVec 64} {o : OFn} {M : Mem} {s : State}
    (h1 : ∀ g, (.call g ∈ o.u.code ∨ .tail g ∈ o.u.code) → o.u.callees[g]? = none → Obeys img (callee g) o.room s (shelf noBlocks o s M []) (o.u.dealOf g))
    (h2 : ∀ (pc : Nat) w i rn, o.u.code[pc]? = some (.word w) → decode w = some i → outReg o.u pc i = some rn →
      Returns1 img (pcOf base pc) o.room s (shelf noBlocks o s M []) (o.u.dealOf (regBase + pc))) : Strange img base callee o M s :=
  ⟨noBlocks, noBlocks_laws o s M [], rfl, h1, h2⟩

theorem shelf_view {own : Mem → HeapB → Prop} {o : OFn} {s : State} {M : Mem} {H : HeapB} (h : own s.mem H) : View (shelf own o s M H) H s M s.mem :=
  ⟨fun a ha => by
    cases hb : inAny H a with
    | true => exact .inr hb
    | false => exact .inl ⟨ha, hb⟩, fun _ _ h => h, h⟩

theorem held_on {u : Fn} {base : BitVec 64} {sS : State} {M : Mem} {i : Nat} {s t : State} {a : BitVec 64} (h : runN i s = some t)
    (hh : Held u base sS M s a) : Held u base sS M t a := by
  rcases hh with hh | ⟨g, s1, t1, j, h1, h2⟩
  · exact .inl hh
  · exact .inr ⟨g, s1, t1, j + i, h1, by rw [runN_of h2]; exact h⟩

theorem calls_late_t {img : Mem} {base : BitVec 64} {callee : Nat → BitVec 64} {o : OFn} {bs : List Blk} {C : Calls}
    {gs : List (BitVec 64)}
    (hc : o.checkT bs = true) (hpl : ∃ data, Placed img base o.u.code callee data ∧ Holds img o.u.data data ∧ GMapOk o gs data)
    (hcal : CalleesOk img callee o.u C) (hf : FloatOk C) {s : State} {as : List Val} {M : Mem} (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hl : Lends img o.u.sig.depth s M)
    {H : HeapB} (hs : Strange img base callee o M s H) (htl : TlsAt o.u gs o.gmap s) (k : Nat) :
    ∃ ans : List Answer, (dry bs = true → ans = []) ∧ Heard o.u base s ans ∧
      (∀ n, LastBy n s → Late o.u.sig.ret C bs k n 0 (as ++ gs.map Val.x) noMem M H ans) ∧
      outer o.u.sig.ret C bs k 0 (as ++ gs.map Val.x) noMem M ans H ≠ .error .asked ∧
      (outer o.u.sig.ret C bs k 0 (as ++ gs.map Val.x) noMem M ans H = .error .fuel → (runN k s).isSome = true) ∧
      (∀ r M', outer o.u.sig.ret C bs k 0 (as ++ gs.map Val.x) noMem M ans H = .ok (r, M') →
        ∃ j t, runN j s = some t ∧ ResAt t o.u.sig.ret r o.u.sig.fret ∧ OPost (Held o.u s.pc s M t) o.u.sig.depth o.u.sig.keep o.loose M M' s t H ∧ ∀ a b, img a = some b → t.mem a = some b) ∧
      ∀ pc, outer o.u.sig.ret C bs k 0 (as ++ gs.map Val.x) noMem M ans H = .error (.gone pc) → Leaves o.u s.pc s pc := by
  obtain ⟨c1, c2, c3, cgb, _, _⟩ := ocheckT_ok hc
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := shape_ok c1
  obtain ⟨data, hpld, hvald, hgs⟩ := hpl
  have hsu : Setup img base callee o.u C s :=
    ⟨⟨data, hpld, hvald⟩, hp.pc, hp.code, hp.apart, hp.pcAligned, h6, h8,
      hcal, ⟨hp.spAligned, hp.stack, h4, h3, h5, h7⟩, hf⟩
  obtain ⟨own, laws, hH, named, held⟩ := hs
  have hh : Host img base callee o.u C o.room o.loose s (shelf own o s M H) (Held o.u base s M) :=
    ⟨hsu, fun g hg hn => ⟨free_of hg hn, heap_of (free_of hg hn), named g hg hn⟩,
      fun pc w i rn h1 h2 h3 => ⟨free_reg h1 h2 h3, heap_of (free_reg h1 h2 h3), held pc w i rn h1 h2 h3⟩, c3, c2, laws, fun _ h => h, fun i s1 t a h => held_on h, fun g s1 t a h => .inr ⟨g, s1, t, 0, h, rfl⟩⟩
  have hl' : Lent img s.sp o.u.sig.depth M s.mem := ⟨hl.mapped, hp.code, fun a h => ⟨hl.frame a h, hl.code a h⟩⟩
  obtain ⟨t0, ht0, hr0, hpc0, hn0⟩ := entry_onG c1 hgs.1 hp hw ha
  have hgat : GAt o.u.sig.args.length gs o.gmap (as ++ gs.map Val.x).length (envOf (as ++ gs.map Val.x)) :=
    GAt.entry o.u.sig.args.length as gs o.gmap (by rw [← hw, List.length_map])
      (fun k m off hm => by have := cgb k m off hm; rw [hgs.1]; exact this)
  obtain ⟨ans, g0, gh, gl, g1, g2, g3, g4⟩ := outer_okG hc hh hpld hvald hgs htl k hl' hsu.world ht0 hn0 hr0 hpc0 hgat ⟨0, rfl⟩ (shelf_view hH)
  refine ⟨ans, g0, gh, gl, g2, g3, fun r M' hr => ?_, fun pc hr => by rw [hp.pc]; exact g4 pc hr⟩
  obtain ⟨mj', hp', j, t, q1, ⟨q2, q3⟩, q4, q5⟩ := g1 r M' hr
  refine ⟨j, t, q1, q2, ⟨q3.pc, q3.sp, q3.regs, q3.fregs, fun a b hb => ?_, q5.dom, by rw [hp.pc]; exact q5.grow, fun h hh a h1 h2 => ?_, fun a p ha => q3.mapped a (q5.mapped a (p.imp (fun h => by show (!o.loose.h) = true; rw [h]; rfl) id) ha)⟩,
    fun a b hb => (q3.mem a (hp.apart a b hb)).trans (q4.code a b hb)⟩
  · have h9 := (q4.off a (by rw [hb]; rfl)).1
    exact (q3.mem a h9).trans (q4.sub a b hb)
  · exact (q3.mem a h1).trans (q5.rest h hh a h2)

theorem calls_full_t {img : Mem} {base : BitVec 64} {callee : Nat → BitVec 64} {o : OFn} {bs : List Blk} {C : Calls}
    {gs : List (BitVec 64)}
    (hc : o.checkT bs = true) (hpl : ∃ data, Placed img base o.u.code callee data ∧ Holds img o.u.data data ∧ GMapOk o gs data)
    (hcal : CalleesOk img callee o.u C) (hf : FloatOk C) {s : State} {as : List Val} {M : Mem} (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hl : Lends img o.u.sig.depth s M)
    {H : HeapB} (hs : Strange img base callee o M s H) (htl : TlsAt o.u gs o.gmap s) (k : Nat) :
    ∃ ans : List Answer, (dry bs = true → ans = []) ∧ Heard o.u base s ans ∧
      outer o.u.sig.ret C bs k 0 (as ++ gs.map Val.x) noMem M ans H ≠ .error .asked ∧
      (outer o.u.sig.ret C bs k 0 (as ++ gs.map Val.x) noMem M ans H = .error .fuel → (runN k s).isSome = true) ∧
      (∀ r M', outer o.u.sig.ret C bs k 0 (as ++ gs.map Val.x) noMem M ans H = .ok (r, M') →
        ∃ j t, runN j s = some t ∧ ResAt t o.u.sig.ret r o.u.sig.fret ∧ OPost (Held o.u s.pc s M t) o.u.sig.depth o.u.sig.keep o.loose M M' s t H ∧ ∀ a b, img a = some b → t.mem a = some b) ∧
      ∀ pc, outer o.u.sig.ret C bs k 0 (as ++ gs.map Val.x) noMem M ans H = .error (.gone pc) → Leaves o.u s.pc s pc := by
  obtain ⟨ans, h1, h2, _, h3⟩ := calls_late_t hc hpl hcal hf hp hw ha hl hs htl k
  exact ⟨ans, h1, h2, h3⟩

theorem calls_full_h {img : Mem} {base : BitVec 64} {callee : Nat → BitVec 64} {o : OFn} {bs : List Blk} {C : Calls}
    {gs : List (BitVec 64)}
    (hc : o.checkG bs = true) (hpl : ∃ data, Placed img base o.u.code callee data ∧ Holds img o.u.data data ∧ GMapOk o gs data)
    (hcal : CalleesOk img callee o.u C) (hf : FloatOk C) {s : State} {as : List Val} {M : Mem} (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hl : Lends img o.u.sig.depth s M)
    {H : HeapB} (hs : Strange img base callee o M s H) (k : Nat) :
    ∃ ans : List Answer, (dry bs = true → ans = []) ∧ Heard o.u base s ans ∧
      outer o.u.sig.ret C bs k 0 (as ++ gs.map Val.x) noMem M ans H ≠ .error .asked ∧
      (outer o.u.sig.ret C bs k 0 (as ++ gs.map Val.x) noMem M ans H = .error .fuel → (runN k s).isSome = true) ∧
      (∀ r M', outer o.u.sig.ret C bs k 0 (as ++ gs.map Val.x) noMem M ans H = .ok (r, M') →
        ∃ j t, runN j s = some t ∧ ResAt t o.u.sig.ret r o.u.sig.fret ∧ OPost (Held o.u s.pc s M t) o.u.sig.depth o.u.sig.keep o.loose M M' s t H ∧ ∀ a b, img a = some b → t.mem a = some b) ∧
      ∀ pc, outer o.u.sig.ret C bs k 0 (as ++ gs.map Val.x) noMem M ans H = .error (.gone pc) → Leaves o.u s.pc s pc :=
  calls_full_t (checkG_split hc).1 hpl hcal hf hp hw ha hl hs (.none_ (checkG_split hc).2 _ _ _) k

theorem calls_kept_h {img : Mem} {base : BitVec 64} {callee : Nat → BitVec 64} {o : OFn} {bs : List Blk} {C : Calls}
    {gs : List (BitVec 64)}
    (hc : o.checkG bs = true) (hpl : ∃ data, Placed img base o.u.code callee data ∧ Holds img o.u.data data ∧ GMapOk o gs data)
    (hcal : CalleesOk img callee o.u C) (hf : FloatOk C) {s : State} {as : List Val} {M : Mem} (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hl : Lends img o.u.sig.depth s M)
    {H : HeapB} (hs : Strange img base callee o M s H) (k : Nat) :
    ∃ ans : List Answer, (dry bs = true → ans = []) ∧ Heard o.u base s ans ∧
      outer o.u.sig.ret C bs k 0 (as ++ gs.map Val.x) noMem M ans H ≠ .error .asked ∧
      (outer o.u.sig.ret C bs k 0 (as ++ gs.map Val.x) noMem M ans H = .error .fuel → (runN k s).isSome = true) ∧
      ∀ r M', outer o.u.sig.ret C bs k 0 (as ++ gs.map Val.x) noMem M ans H = .ok (r, M') →
        ∃ j t, runN j s = some t ∧ ResAt t o.u.sig.ret r o.u.sig.fret ∧ OPost (Held o.u s.pc s M t) o.u.sig.depth o.u.sig.keep o.loose M M' s t H ∧ ∀ a b, img a = some b → t.mem a = some b := by
  obtain ⟨ans, h1, h2, h3, h4, h5, _⟩ := calls_full_h hc hpl hcal hf hp hw ha hl hs k
  exact ⟨ans, h1, h2, h3, h4, h5⟩

theorem calls_kept_g {img : Mem} {base : BitVec 64} {callee : Nat → BitVec 64} {o : OFn} {bs : List Blk} {C : Calls}
    {gs : List (BitVec 64)}
    (hc : o.checkG bs = true) (hpl : ∃ data, Placed img base o.u.code callee data ∧ Holds img o.u.data data ∧ GMapOk o gs data)
    (hcal : CalleesOk img callee o.u C) (hf : FloatOk C) {s : State} {as : List Val} {M : Mem} (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hl : Lends img o.u.sig.depth s M)
    (hs : Strange img base callee o M s) (k : Nat) :
    ∃ ans : List Answer, (dry bs = true → ans = []) ∧ Heard o.u base s ans ∧
      outer o.u.sig.ret C bs k 0 (as ++ gs.map Val.x) noMem M ans ≠ .error .asked ∧
      (outer o.u.sig.ret C bs k 0 (as ++ gs.map Val.x) noMem M ans = .error .fuel → (runN k s).isSome = true) ∧
      ∀ r M', outer o.u.sig.ret C bs k 0 (as ++ gs.map Val.x) noMem M ans = .ok (r, M') →
        ∃ j t, runN j s = some t ∧ ResAt t o.u.sig.ret r o.u.sig.fret ∧ OPost (Held o.u s.pc s M t) o.u.sig.depth o.u.sig.keep o.loose M M' s t ∧ ∀ a b, img a = some b → t.mem a = some b :=
  calls_kept_h hc hpl hcal hf hp hw ha hl hs k

theorem calls_out_h {img : Mem} {base : BitVec 64} {callee : Nat → BitVec 64} {o : OFn} {bs : List Blk} {C : Calls}
    {gs : List (BitVec 64)}
    (hc : o.checkG bs = true) (hpl : ∃ data, Placed img base o.u.code callee data ∧ Holds img o.u.data data ∧ GMapOk o gs data)
    (hcal : CalleesOk img callee o.u C) (hf : FloatOk C) {s : State} {as : List Val} {M : Mem} (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hl : Lends img o.u.sig.depth s M)
    {H : HeapB} (hs : Strange img base callee o M s H) (k : Nat) :
    ∃ ans : List Answer, (dry bs = true → ans = []) ∧ Heard o.u base s ans ∧
      outer o.u.sig.ret C bs k 0 (as ++ gs.map Val.x) noMem M ans H ≠ .error .asked ∧
      (outer o.u.sig.ret C bs k 0 (as ++ gs.map Val.x) noMem M ans H = .error .fuel → (runN k s).isSome = true) ∧
      (∀ r M', outer o.u.sig.ret C bs k 0 (as ++ gs.map Val.x) noMem M ans H = .ok (r, M') →
        ∃ j t, runN j s = some t ∧ ResAt t o.u.sig.ret r o.u.sig.fret ∧ OPost (Held o.u s.pc s M t) o.u.sig.depth o.u.sig.keep o.loose M M' s t H) ∧
      ∀ pc, outer o.u.sig.ret C bs k 0 (as ++ gs.map Val.x) noMem M ans H = .error (.gone pc) → Leaves o.u s.pc s pc := by
  obtain ⟨ans, h1, h2, h3, h4, h5, h9⟩ := calls_full_h hc hpl hcal hf hp hw ha hl hs k
  refine ⟨ans, h1, h2, h3, h4, fun r M' hr => ?_, h9⟩
  obtain ⟨j, t, h6, h7, h8, _⟩ := h5 r M' hr
  exact ⟨j, t, h6, h7, h8⟩

theorem calls_out_g {img : Mem} {base : BitVec 64} {callee : Nat → BitVec 64} {o : OFn} {bs : List Blk} {C : Calls}
    {gs : List (BitVec 64)}
    (hc : o.checkG bs = true) (hpl : ∃ data, Placed img base o.u.code callee data ∧ Holds img o.u.data data ∧ GMapOk o gs data)
    (hcal : CalleesOk img callee o.u C) (hf : FloatOk C) {s : State} {as : List Val} {M : Mem} (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hl : Lends img o.u.sig.depth s M)
    (hs : Strange img base callee o M s) (k : Nat) :
    ∃ ans : List Answer, (dry bs = true → ans = []) ∧ Heard o.u base s ans ∧
      outer o.u.sig.ret C bs k 0 (as ++ gs.map Val.x) noMem M ans ≠ .error .asked ∧
      (outer o.u.sig.ret C bs k 0 (as ++ gs.map Val.x) noMem M ans = .error .fuel → (runN k s).isSome = true) ∧
      (∀ r M', outer o.u.sig.ret C bs k 0 (as ++ gs.map Val.x) noMem M ans = .ok (r, M') →
        ∃ j t, runN j s = some t ∧ ResAt t o.u.sig.ret r o.u.sig.fret ∧ OPost (Held o.u s.pc s M t) o.u.sig.depth o.u.sig.keep o.loose M M' s t) ∧
      ∀ pc, outer o.u.sig.ret C bs k 0 (as ++ gs.map Val.x) noMem M ans = .error (.gone pc) → Leaves o.u s.pc s pc :=
  calls_out_h hc hpl hcal hf hp hw ha hl hs k

theorem calls_out {img : Mem} {base : BitVec 64} {callee : Nat → BitVec 64} {o : OFn} {bs : List Blk} {C : Calls}
    (hc : o.check bs = true) (hpl : ∃ data, Placed img base o.u.code callee data ∧ Holds img o.u.data data)
    (hcal : CalleesOk img callee o.u C) (hf : FloatOk C) {s : State} {as : List Val} {M : Mem} (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hl : Lends img o.u.sig.depth s M)
    (hs : Strange img base callee o M s) (k : Nat) :
    ∃ ans : List Answer, (dry bs = true → ans = []) ∧ Heard o.u base s ans ∧
      outer o.u.sig.ret C bs k 0 as noMem M ans ≠ .error .asked ∧
      (outer o.u.sig.ret C bs k 0 as noMem M ans = .error .fuel → (runN k s).isSome = true) ∧
      (∀ r M', outer o.u.sig.ret C bs k 0 as noMem M ans = .ok (r, M') →
        ∃ j t, runN j s = some t ∧ ResAt t o.u.sig.ret r o.u.sig.fret ∧ OPost (Held o.u s.pc s M t) o.u.sig.depth o.u.sig.keep o.loose M M' s t) ∧
      ∀ pc, outer o.u.sig.ret C bs k 0 as noMem M ans = .error (.gone pc) → Leaves o.u s.pc s pc := by
  obtain ⟨hgl, hgm, hcG⟩ := ocheck_ok hc
  obtain ⟨data, hpld, hvald⟩ := hpl
  have hgs : GMapOk o [] data := ⟨by simp [hgl], fun _ _ _ hm => by rw [hgm] at hm; cases hm⟩
  have h := calls_out_g (gs := []) hcG ⟨data, hpld, hvald, hgs⟩ hcal hf hp hw ha hl hs k
  simp only [List.map_nil, List.append_nil] at h
  exact h

theorem calls_plain_g {img : Mem} {base : BitVec 64} {callee : Nat → BitVec 64} {o : OFn} {bs : List Blk} {C : Calls}
    {gs : List (BitVec 64)}
    (hc : o.checkG bs = true) (hn : o.free = false) (hq : dry bs = true)
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ Holds img o.u.data data ∧ GMapOk o gs data)
    (hcal : CalleesOk img callee o.u C) (hf : FloatOk C) {s : State} {as : List Val} {M : Mem} (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hl : Lends img o.u.sig.depth s M) (k : Nat) :
    outer o.u.sig.ret C bs k 0 (as ++ gs.map Val.x) noMem M [] ≠ .error .asked ∧
      (outer o.u.sig.ret C bs k 0 (as ++ gs.map Val.x) noMem M [] = .error .fuel → (runN k s).isSome = true) ∧
      (∀ r M', outer o.u.sig.ret C bs k 0 (as ++ gs.map Val.x) noMem M [] = .ok (r, M') →
        ∃ j t, runN j s = some t ∧ ResAt t o.u.sig.ret r o.u.sig.fret ∧ OPost (Held o.u s.pc s M t) o.u.sig.depth o.u.sig.keep ⟨false, false⟩ M M' s t) ∧
      ∀ pc, outer o.u.sig.ret C bs k 0 (as ++ gs.map Val.x) noMem M [] = .error (.gone pc) → Leaves o.u s.pc s pc := by
  obtain ⟨ans, h0, _, h1⟩ := calls_out_g hc hpl hcal hf hp hw ha hl
    (.plain (fun g hg hng => (by rw [free_of hg hng] at hn; cases hn)) fun pc w i rn h1 h2 h3 => (by rw [free_reg h1 h2 h3] at hn; cases hn)) k
  have hlo : o.loose = ⟨false, false⟩ := by unfold OFn.loose; rw [hn]; rfl
  rw [h0 hq, hlo] at h1
  exact h1

theorem calls_plain {img : Mem} {base : BitVec 64} {callee : Nat → BitVec 64} {o : OFn} {bs : List Blk} {C : Calls}
    (hc : o.check bs = true) (hn : o.free = false) (hq : dry bs = true) (hpl : ∃ data, Placed img base o.u.code callee data ∧ Holds img o.u.data data)
    (hcal : CalleesOk img callee o.u C) (hf : FloatOk C) {s : State} {as : List Val} {M : Mem} (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hl : Lends img o.u.sig.depth s M) (k : Nat) :
    outer o.u.sig.ret C bs k 0 as noMem M [] ≠ .error .asked ∧
      (outer o.u.sig.ret C bs k 0 as noMem M [] = .error .fuel → (runN k s).isSome = true) ∧
      (∀ r M', outer o.u.sig.ret C bs k 0 as noMem M [] = .ok (r, M') →
        ∃ j t, runN j s = some t ∧ ResAt t o.u.sig.ret r o.u.sig.fret ∧ OPost (Held o.u s.pc s M t) o.u.sig.depth o.u.sig.keep ⟨false, false⟩ M M' s t) ∧
      ∀ pc, outer o.u.sig.ret C bs k 0 as noMem M [] = .error (.gone pc) → Leaves o.u s.pc s pc := by
  obtain ⟨ans, h0, _, h1⟩ := calls_out hc hpl hcal hf hp hw ha hl
    (.plain (fun g hg hng => (by rw [free_of hg hng] at hn; cases hn)) fun pc w i rn h1 h2 h3 => (by rw [free_reg h1 h2 h3] at hn; cases hn)) k
  have hlo : o.loose = ⟨false, false⟩ := by unfold OFn.loose; rw [hn]; rfl
  rw [h0 hq, hlo] at h1
  exact h1

end A64Run

#print axioms A64Run.calls_out
#print axioms A64Run.calls_plain
#print axioms A64Run.calls_out_g
#print axioms A64Run.calls_plain_g
