import A64Safe.PassNest

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Give

open A64 A64Run A64Safe A64Safe.Need A64Safe.Pass

def DealK (D : Deal) (vs : List Got) (v : BitVec 64) (k : Prop) : Prop :=
  match D.strs, D.cells.isEmpty && fitD D vs with
  | [], true => BackP vs [] v k D.back
  | _, _ => k

def AfterP (K : Nat → Env → Prop) : List Move → Nat → Env → Prop
  | [], n, ρ => K n ρ
  | .bind w r :: t, n, ρ => ∀ v : BitVec w.bits, RhsP ρ w v (AfterP K t (n + 1) (ρ.set n (Val.mk w v))) r
  | .load _ l _ :: t, n, ρ => ∀ v : BitVec l.wd.bits, FitsP l v.toNat (AfterP K t (n + 1) (ρ.set n (Val.mk l.wd v)))
  | .store .. :: t, n, ρ | .live .. :: t, n, ρ => AfterP K t n ρ
  | .ask .. :: t, n, ρ => ∀ v d : BitVec 64, AfterP K t (n + 2) ((ρ.set n (.x v)).set (n + 1) (.x d))
  | .deal _ _ D _ as :: t, n, ρ => ∀ v d : BitVec 64, DealK D (as.map (Given.ev ρ)) v (AfterP K t (n + 2) ((ρ.set n (.x v)).set (n + 1) (.x d)))
  | .fop w _ _ :: t, n, ρ => ∀ v : BitVec w.bits, AfterP K t (n + 1) (ρ.set n (Val.mk w v))
  | .free :: t, n, ρ => ∀ v : BitVec 64, AfterP K t (n + 1) (ρ.set n (.x v))

def TellP (rw : Width) (I : Nat → List Val → Prop) (Q : BitVec 64 → Prop) : Prog → Nat → Env → Prop
  | .ret e, _, ρ => Q (zx rw (e.ev ρ rw))
  | .bind w r k, n, ρ => ∀ v : BitVec w.bits, RhsP ρ w v (TellP rw I Q k (n + 1) (ρ.set n (Val.mk w v))) r
  | .ite c t f, n, ρ => (CndP ρ c → TellP rw I Q t n ρ) ∧ (¬ CndP ρ c → TellP rw I Q f n ρ)
  | .jump h as, _, ρ => I h (argVals ρ as)
  | .callT w _ _ k, n, ρ | .load w _ k, n, ρ => ∀ v : BitVec w.bits, TellP rw I Q k (n + 1) (ρ.set n (Val.mk w v))
  | .callP w g _ k, n, ρ => match Nat.blt g outBase with
    | true => ∀ v : BitVec w.bits, TellP rw I Q k (n + 1) (ρ.set n (Val.mk w v))
    | false => ∀ v : BitVec w.bits, FitsP (pullOf w (g - outBase)) v.toNat (TellP rw I Q k (n + 1) (ρ.set n (Val.mk w v)))
  | .store _ _ _ _ k, n, ρ | .storeN _ _ _ _ k, n, ρ => TellP rw I Q k n ρ
  | .loadN h _ k, n, ρ => ∀ v : BitVec 32, v.toNat < 2 ^ (8 * nBytes h) → TellP rw I Q k (n + 1) (ρ.set n (Val.mk .w v))

def BlkT (rw : Width) (I : Nat → List Val → Prop) (Q : BitVec 64 → Prop) (b : Blk) (as : List Val) : Prop :=
  AfterP (TellP rw I Q b.body) b.moves as.length (envOf as)

theorem raw_fits {l : Pull} {s : State} {a v : BitVec 64} (h : l.raw s a = some v) (hs : l.sg = false) : v.toNat < topOf l := by
  obtain ⟨mw, sg, wd⟩ := l
  dsimp only at hs
  subst hs
  simp only [Pull.raw, Bool.false_eq_true, ite_false] at h
  cases mw with
  | x => exact v.isLt
  | b | h | w =>
    unfold readMem at h
    obtain ⟨b, _, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [BitVec.toNat_setWidth]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) b.isLt

theorem map_fits {l : Pull} {s : State} {a : BitVec 64} {w : Width} {v : BitVec w.bits} (h : (l.raw s a).map (of64 w) = some v) (hs : l.sg = false) : v.toNat < topOf l := by
  obtain ⟨u, h1, rfl⟩ := Option.map_eq_some_iff.1 h
  exact Nat.lt_of_le_of_lt (of64_le w u) (raw_fits h1 hs)

theorem deal_said {D : Deal} {pc g up : Nat} {as : List Given} {q q' : Now} (h : (Move.deal pc g D up as).run q = .ok q') {k : BitVec 64 → BitVec 64 → Prop}
    (hk : ∀ v d : BitVec 64, DealK D (as.map (Given.ev q.ρ)) v (k v d)) :
    ∃ v d, q'.n = q.n + 2 ∧ q'.ρ = (q.ρ.set q.n (.x v)).set (q.n + 1) (.x d) ∧ k v d := by
  simp only [Move.run] at h
  split at h
  · cases h
  · rename_i vs hall
    split at h
    · split at h
      · split at h
        · cases h
        · split at h
          · cases h
          · rename_i a t _
            split at h
            · rename_i hs
              cases h
              refine ⟨a.r, a.d, rfl, rfl, ?_⟩
              have h1 := hk a.r a.d
              unfold DealK at h1
              split at h1
              · rename_i hstr hfit
                rw [Bool.and_eq_true] at hfit
                have hc : D.cells = [] := List.isEmpty_iff.1 hfit.1
                have hvs : vs = as.map (Given.ev q.ρ) := by
                  unfold Deal.all at hall
                  rw [hc] at hall
                  have h2 : some (as.map (Given.ev q.ρ) ++ []) = some vs := hall
                  rw [List.append_nil] at h2
                  exact (Option.some.inj h2).symm
                rw [hvs] at hs
                exact back_use (js := []) ⟨fun i hi => (by cases hi), fun r hr => (by rw [hstr] at hr; cases hr), hfit.2⟩ h1 hs
              · exact h1
            · cases h
      · cases h
    · cases h

theorem after_ok {K : Nat → Env → Prop} (l : List Move) : ∀ {q q' : Now}, runs l q = .ok q' → AfterP K l q.n q.ρ → K q'.n q'.ρ := by
  induction l with
  | nil => intro q q' h h0; cases h; exact h0
  | cons s t ih =>
    intro q q' h h0
    unfold runs at h
    cases hs : s.run q with
    | error e => rw [hs] at h; cases h
    | ok q1 =>
      rw [hs] at h
      dsimp only at h
      cases s with
      | bind w r => cases hs; exact ih h (rhs_use (h0 (r.ev q.ρ w)))
      | load pc l a =>
        simp only [Move.run] at hs
        split at hs
        · rename_i v hv
          cases hs
          exact ih h (fits_use (h0 v) (map_fits hv))
        · cases hs
      | store pc mw a w v =>
        simp only [Move.run] at hs
        split at hs
        · cases hs; exact ih h h0
        · cases hs
      | live pc a =>
        simp only [Move.run] at hs
        split at hs
        · cases hs
        · cases hs; exact ih h h0
      | ask pc g =>
        simp only [Move.run] at hs
        split at hs
        · cases hs
        · cases hs; exact ih h (h0 _ _)
      | deal pc g D up as =>
        obtain ⟨v, d, h1, h2, h3⟩ := deal_said hs h0
        exact ih h (by rw [h1, h2]; exact h3)
      | fop w g as => cases hs; exact ih h (h0 _)
      | free =>
        simp only [Move.run] at hs
        split at hs
        · cases hs
        · cases hs; exact ih h (h0 _)

section

variable {rw : Width} {I : Nat → List Val → Prop} {Q : BitVec 64 → Prop} {C : Calls} {M : Mem}

def Told (rw : Width) (I : Nat → List Val → Prop) (Q : BitVec 64 → Prop) : Exit rw → Prop
  | .ret r => Q (zx rw r)
  | .jump h as _ => I h as

theorem tell_ok (p : Prog) : ∀ {n : Nat} {ρ : Env} {m : Mem} {x : Exit rw}, p.go (rw := rw) (C.on M) n ρ m = .ok x → TellP rw I Q p n ρ → Told rw I Q x := by
  induction p with
  | ret e => intro n ρ m x h h0; cases h; exact h0
  | jump h as => intro n ρ m x h h0; cases h; exact h0
  | bind w r k ih => intro n ρ m x h h0; exact ih h (rhs_use (h0 (r.ev ρ w)))
  | ite c t f iht ihf =>
    intro n ρ m x h h0
    unfold Prog.go at h
    cases hc : c.ev ρ with
    | true => rw [hc] at h; exact iht h (h0.1 ((cnd_iff ρ c).2 hc))
    | false => rw [hc] at h; exact ihf h (h0.2 (cnd_not ρ c hc))
  | callT w g as k ih => intro n ρ m x h h0; exact ih h (h0 _)
  | callP w g as k ih =>
    intro n ρ m x h h0
    unfold Prog.go at h
    split at h
    · rename_i v hv
      unfold TellP at h0
      split at h0
      · exact ih h (h0 v)
      · rename_i hg
        have hg : ¬ g < outBase := fun hh => by
          have : Nat.blt g outBase = true := by rw [Nat.blt_eq]; exact hh
          rw [this] at hg
          cases hg
        have hv : (match pullOf w (g - outBase), argVals ρ as with
          | l, .x a :: _ => (l.raw { State.empty with mem := M } a).map (of64 w)
          | _, _ => none) = some v := by
          rw [← hv]
          show _ = (if g < outBase then _ else _)
          rw [ite_eq_right hg]
          rfl
        generalize pullOf w (g - outBase) = l at h0 hv
        refine ih h (fits_use (h0 v) ?_)
        split at hv
        · exact map_fits hv
        · cases hv
    · split at h <;> cases h
  | load w off k ih =>
    intro n ρ m x h h0
    unfold Prog.go at h
    split at h
    · exact ih h (h0 _)
    · cases h
  | store w size off v k ih =>
    intro n ρ m x h h0
    unfold Prog.go at h
    split at h
    · exact ih h h0
    · cases h
  | loadN hf off k ih =>
    intro n ρ m x h h0
    unfold Prog.go at h
    split at h
    · rename_i v hv
      exact ih h (h0 v (ldN_lt hv))
    · cases h
  | storeN hf size off v k ih =>
    intro n ρ m x h h0
    unfold Prog.go at h
    split at h
    · exact ih h h0
    · cases h

theorem tells_ok {bs : List Blk} (hb : ∀ h as, I h as → BlkT rw I Q (blockAt bs h) as) (k : Nat) :
    ∀ {h : Nat} {as : List Val} {m M : Mem} {ans : List Answer} {hp : HeapB} {r : BitVec rw.bits} {M' : Mem}, I h as →
      outer rw C bs k h as m M ans hp = .ok (r, M') → Q (zx rw r) := by
  induction k with
  | zero => intro h as m M ans hp r M' _ h; cases h
  | succ k ih =>
    intro h as m M ans hp r M' h0 h1
    unfold outer at h1
    split at h1
    · cases h1
    · rename_i q hq
      have h2 := after_ok _ hq (hb h as h0)
      split at h1
      · cases h1
      · rename_i r' hg
        cases h1
        exact tell_ok _ hg h2
      · rename_i h' as' m' hg
        exact ih (tell_ok _ hg h2) h1

end

def flatS : Tm → Bool
  | .sub a b => flatS a && flatS b
  | t => Pass.flat t

theorem flatS_val {as : List Val} {gs ps : List (BitVec 64)} {zs : List Nat} {M : Mem} (t : Tm) : flatS t = true → t.val ⟨as, ps, zs, gs, M⟩ = t.val (plainC as gs) := by
  induction t with
  | sub a b iha ihb =>
    intro h
    simp only [flatS, Bool.and_eq_true] at h
    simp only [Tm.val, iha h.1, ihb h.2]
  | _ => exact Pass.flat_val _

def nthL : List Lens → Nat → Lens
  | [], _ => ⟨.arg 0, .lit 0⟩
  | l :: _, 0 => l
  | _ :: t, i + 1 => nthL t i

def RetQ (as : List Val) (gs : List (BitVec 64)) (ls : List Lens) (q : Ret) (r : BitVec 64) : Prop :=
  match q with
  | .any => True
  | .num lo hi => lo.val (plainC as gs) ≤ r.toNat ∧ r.toNat ≤ hi.val (plainC as gs)
  | .signed _ _ => False
  | .into p lo hi true => r = 0#64 ∨ (lo.val (plainC as gs) ≤ (r - (nthL ls p).at_ as gs).toNat ∧ (r - (nthL ls p).at_ as gs).toNat ≤ hi.val (plainC as gs))
  | .into p lo hi false => lo.val (plainC as gs) ≤ (r - (nthL ls p).at_ as gs).toNat ∧ (r - (nthL ls p).at_ as gs).toNat ≤ hi.val (plainC as gs)

def retOk (ls : List Lens) : Ret → Bool
  | .any => true
  | .num lo hi => flatS lo && flatS hi
  | .signed _ _ => false
  | .into p lo hi _ => flatS lo && flatS hi && Nat.blt p ls.length

theorem lens_nth {x : Ctx} {all : List Part} {rd wr : Bool} (ls : List Lens) : ∀ {ps : List (BitVec 64)} {zs : List Nat}, ls.all Lens.ok = true →
    partsHold x all (ls.map (Lens.part rd wr)) ps zs → ∀ p, p < ls.length → nthB ps p = (nthL ls p).at_ x.as x.gs := by
  induction ls with
  | nil => intro ps zs _ _ p hp; exact absurd hp (Nat.not_lt_zero _)
  | cons l t ih =>
    intro ps zs ho h p hp
    rw [List.all_cons, Bool.and_eq_true] at ho
    cases p with
    | zero => exact lens_is ho.1 h.1.1
    | succ p =>
      have h1 := ih ho.2 h.2 p (Nat.lt_of_succ_lt_succ hp)
      cases ps with
      | nil => exact h1
      | cons a u => exact h1

def told (c : Contract) (q : Ret) : Contract := { c with ret := q }

section

variable {name : String} {ws : List Width} {rd wr : Bool} {ls : List Lens} {as : List Val} {gs ps : List (BitVec 64)} {zs : List Nat} {M : Mem}
  {q : Ret} {img : Mem} {o : OFn} {bs : List SBlk} {bs' : List Blk} {t : State} {entry : BitVec 64} {I J : Nat → List Val → Prop}

theorem ret_of (hH : (ofLens name ws rd wr ls).GivenAt ⟨as, ps, zs, gs, M⟩) (ho : ls.all Lens.ok = true) (hq : retOk ls q = true) {r : BitVec 64}
    (h : RetQ as gs ls q r) : q.P ⟨as, ps, zs, gs, M⟩ r := by
  cases q with
  | any => exact True.intro
  | signed w hi => cases hq
  | num lo hi =>
    unfold retOk at hq
    rw [Bool.and_eq_true] at hq
    show lo.val _ ≤ _ ∧ _ ≤ hi.val _
    rw [flatS_val lo hq.1, flatS_val hi hq.2]
    exact h
  | into p lo hi null =>
    unfold retOk at hq
    rw [Bool.and_eq_true, Bool.and_eq_true] at hq
    obtain ⟨⟨h1, h2⟩, h3⟩ := hq
    have h4 : nthB ps p = (nthL ls p).at_ as gs := lens_nth ls ho hH.1 p (Nat.le_of_ble_eq_true h3)
    show (null = true ∧ r = 0#64) ∨ (lo.val _ ≤ (r - nthB ps p).toNat ∧ (r - nthB ps p).toNat ≤ hi.val _)
    rw [h4, flatS_val lo h1, flatS_val hi h2]
    cases null with
    | true =>
      rcases h with h | h
      · exact .inl ⟨rfl, h⟩
      · exact .inr h
    | false => exact .inr h

theorem told_gives (hH : (ofLens name ws rd wr ls).GivenAt ⟨as, ps, zs, gs, M⟩) (ho : ls.all Lens.ok = true) (hq : retOk ls q = true) {r : BitVec 64} {M' : Mem}
    (h : RetQ as gs ls q r) (hg : (ofLens name ws rd wr ls).Gives ⟨as, ps, zs, gs, M⟩ r M') : (told (ofLens name ws rd wr ls) q).Gives ⟨as, ps, zs, gs, M⟩ r M' :=
  ⟨ret_of hH ho hq h, hg.2⟩

theorem gets_told (hH : (ofLens name ws rd wr ls).GivenAt ⟨as, ps, zs, gs, M⟩) (hrw : (rd || wr) = true) (ho : ls.all Lens.ok = true) (hp : Pre img entry o.u.sig.depth t)
    (hM : Lends img o.u.sig.depth t M) (hs : Safe o bs t (as ++ gs.map Val.x) M []) (hb : bs.map SBlk.strip = bs') (hf : o.free = false) (hr : o.u.sig.fret = false)
    (hq : retOk ls q = true) (ht : ∀ h vs, J h vs → BlkT o.u.sig.ret J (RetQ as gs ls q) (blockAt bs' h) vs) (h0 : J 0 (as ++ gs.map Val.x))
    (hk : bs'.all (fun b => b.moves.all noStore) = true ∨ (wr = true ∧ bs'.all (fun b => b.moves.all noAsk) = true ∧
      (∀ h vs, I h vs → BlkP (bufsOf as gs ls) I (blockAt bs' h) vs) ∧ I 0 (as ++ gs.map Val.x))) :
    ∃ j u r M', runN j t = some u ∧ ResAt u o.u.sig.ret r ∧ Came img o.u.sig.keep M M' t u ∧ (told (ofLens name ws rd wr ls) q).Gives ⟨as, ps, zs, gs, M⟩ (zx o.u.sig.ret r) M' := by
  obtain ⟨_, k, r, M', h1, j, u, h2, h3, h4⟩ := hs
  have h5 := outerS_strip k h1
  rw [hb] at h5
  rw [hr] at h3
  rw [loose_plain hf] at h4
  refine ⟨j, u, r, M', h2, h3, came_of h4 rfl (code_of_rest hp hM fun a e1 e2 => h4.rest rfl rfl a e1 e2), told_gives hH ho hq (tells_ok ht k h0 h5) (lens_gives hH hrw ho ?_)⟩
  rcases hk with hk | ⟨hw, ha, hb, hi⟩
  · exact .inl (outer_quiet hk k h5)
  · exact .inr ⟨hw, outer_keep (B := bufsOf as gs ls) hb ha k hi (lens_covers hH hrw ho) h5⟩

theorem nest_told {a : Asm} {c : Cfg} {pre : Ask} {callee data : Nat → BitVec 64} (hH : (ofLens name ws rd wr ls).GivenAt ⟨as, ps, zs, gs, M⟩) (hrw : (rd || wr) = true) (ho : ls.all Lens.ok = true)
    (hp : Pre img entry o.u.sig.depth t) (hM : Lends img o.u.sig.depth t M) (hc : All.certOf o bs a c pre = true) (hb : bs.map SBlk.strip = bs')
    (hw : c.ps[0]? = some ((as ++ gs.map Val.x).map Val.wd)) (hi : meets (as ++ gs.map Val.x) pre = true) (hk : o.checkG bs' = true) (hn : o.u.callees = [])
    (hl : Placed img entry o.u.code callee data) (hd : A64Run.Holds img o.u.data data) (hgm : GMapOk o gs data) (hwd : as.map Val.wd = o.u.sig.args)
    (ha : ArgsAt t as o.u.sig.locs) (hs : Strange img entry callee o M t) (hr : o.u.sig.fret = false)
    (hq : retOk ls q = true) (ht : ∀ h vs, J h vs → BlkT o.u.sig.ret J (RetQ as gs ls q) (blockAt bs' h) vs) (hj0 : J 0 (as ++ gs.map Val.x))
    (hj : ∀ h vs, I h vs → BlkP (bufsOf as gs ls) I (blockAt bs' h) vs) (h0 : I 0 (as ++ gs.map Val.x))
    (hx : bs'.all (fun b => b.moves.all noStore) = true ∨ (wr = true ∧ bs'.all (fun b => b.moves.all noAsk) = true)) (hz : o.loose.h = false) (hg : backs bs = true := by kernel_rfl) :
    ∃ j u r M', runN j t = some u ∧ ResAt u o.u.sig.ret r ∧ Came img o.u.sig.keep M M' t u ∧ (told (ofLens name ws rd wr ls) q).Gives ⟨as, ps, zs, gs, M⟩ (zx o.u.sig.ret r) M' := by
  have hB := lens_covers hH hrw ho
  obtain ⟨ans, k, r, M', h1, j, u, h2, h3, h4, h5⟩ := runs_out (P := fun _ _ => True)
    (Q := fun r M' => ∃ j u, runN j t = some u ∧ ResAt u o.u.sig.ret r o.u.sig.fret ∧ OPost (Held o.u t.pc t M u) o.u.sig.depth o.u.sig.keep o.loose M M' t u ∧
      ∀ a b, img a = some b → u.mem a = some b) hc hb hw hi (hg := hg) fun k => by
    obtain ⟨ans, _, _, e1, _, e2⟩ := calls_kept_g hk ⟨data, hl, hd, hgm⟩ (none_ok hn) noCalls_float hp hwd ha hM hs k
    exact ⟨ans, stays_in hj k h0 hB, e1, e2⟩
  rw [hr] at h3
  refine ⟨j, u, r, M', h2, h3, came_of h4 hz (fun a b hb _ => h5 a b hb), told_gives hH ho hq (tells_ok ht k hj0 h1) (lens_gives hH hrw ho ?_)⟩
  rcases hx with hx | ⟨hx, ha⟩
  · exact .inl (outer_quiet hx k h1)
  · exact .inr ⟨hx, outer_keep (B := bufsOf as gs ls) hj ha k h0 hB h1⟩

end

theorem sel_split {α : Type} {c k : Prop} {v a b : α} (h1 : c → v = a → k) (h2 : ¬ c → v = b → k) : (c → v = a) → (¬ c → v = b) → k :=
  fun h h' => (Classical.em c).elim (fun x => h1 x (h x)) (fun x => h2 x (h' x))

theorem magic {N M K d : Nat} (x : Nat) (hx : x < N) (h : (decide (0 < d) && decide (K ≤ M * d) && decide (0 < K) && decide ((M * d - K) * N ≤ K)) = true) : x * M / K = x / d := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hd, h1⟩, hK⟩, h2⟩ := h
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le h1
  rw [he, Nat.add_sub_cancel_left] at h2
  refine Nat.div_eq_of_lt_le ?_ ?_
  · calc x / d * K ≤ x / d * (M * d) := Nat.mul_le_mul_left _ h1
      _ = x / d * d * M := by rw [Nat.mul_comm M d, Nat.mul_assoc]
      _ ≤ x * M := Nat.mul_le_mul_right _ (Nat.div_mul_le_self x d)
  · refine Nat.lt_of_mul_lt_mul_right (a := d) ?_
    have h3 : x * e < K := by
      rcases Nat.eq_zero_or_pos e with h0 | h0
      · rw [h0]; exact hK
      · exact Nat.lt_of_lt_of_le (by rw [Nat.mul_comm]; exact Nat.mul_lt_mul_of_pos_left hx h0) h2
    have h4 : x + 1 ≤ (x / d + 1) * d := by
      rw [Nat.mul_comm]
      exact Nat.lt_mul_div_succ x hd
    calc x * M * d = x * K + x * e := by rw [Nat.mul_assoc, he, Nat.mul_add]
      _ < x * K + K := Nat.add_lt_add_left h3 _
      _ = (x + 1) * K := (Nat.succ_mul x K).symm
      _ ≤ (x / d + 1) * d * K := Nat.mul_le_mul_right _ h4
      _ = (x / d + 1) * K * d := by rw [Nat.mul_assoc, Nat.mul_comm d K, Nat.mul_assoc]

theorem magicL (x : BitVec 32) (m : BitVec 64) (k d : Nat) (h : (decide (m.toNat < 2 ^ 32) && (decide (0 < d) && decide (2 ^ k ≤ m.toNat * d) && decide (0 < 2 ^ k) && decide ((m.toNat * d - 2 ^ k) * 2 ^ 32 ≤ 2 ^ k))) = true) :
    (x.setWidth 64 * m) >>> k = BitVec.ofNat 64 (x.toNat / d) := by
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  have hx := x.isLt
  have h1 : x.toNat * m.toNat < 2 ^ 64 := by
    have h2 : x.toNat * m.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
    exact Nat.lt_of_le_of_lt h2 (by decide)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hx (by decide)), Nat.mod_eq_of_lt h1, Nat.shiftRight_eq_div_pow,
    magic x.toNat hx h.2, BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.lt_of_lt_of_le hx (by decide)))).symm

theorem magicR (x : BitVec 32) (m : BitVec 64) (k d : Nat) (h : (decide (m.toNat < 2 ^ 32) && (decide (0 < d) && decide (2 ^ k ≤ m.toNat * d) && decide (0 < 2 ^ k) && decide ((m.toNat * d - 2 ^ k) * 2 ^ 32 ≤ 2 ^ k))) = true) :
    (m * x.setWidth 64) >>> k = BitVec.ofNat 64 (x.toNat / d) := by
  rw [BitVec.mul_comm]
  exact magicL x m k d h

section

variable {v a k l : BitVec 64} {s m n : Nat}

theorem near0 (h : (v - a).toNat < s) (hn : s + m ≤ n + 1) : (v - a).toNat + m ≤ n := by omega

theorem near1 (h : (v - a).toNat < s) (hn : s + k.toNat + m ≤ n + 1) : (v + k - a).toNat + m ≤ n := by
  have h1 : v + k - a = (v - a) + k := by
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm k, ← BitVec.add_assoc]
  have h2 : (v + k - a).toNat ≤ (v - a).toNat + k.toNat := by
    rw [h1, BitVec.toNat_add]
    exact Nat.mod_le _ _
  omega

theorem near2 (h : (v - a).toNat < s) (hn : s + k.toNat + l.toNat + m ≤ n + 1) : (v + k + l - a).toNat + m ≤ n := by
  have h1 : (v + k - a).toNat < s + k.toNat := by
    have := near1 (m := 1) (n := s + k.toNat) h (Nat.le_refl _)
    omega
  exact near1 h1 hn

theorem full0 (h : v = 0#64 ∨ (v - a).toNat < s) (h0 : ¬ v = 0#64) (hn : s + m ≤ n + 1) : (v - a).toNat + m ≤ n := near0 (h.resolve_left h0) hn

theorem full1 (h : v = 0#64 ∨ (v - a).toNat < s) (h0 : ¬ v = 0#64) (hn : s + k.toNat + m ≤ n + 1) : (v + k - a).toNat + m ≤ n := near1 (h.resolve_left h0) hn

theorem full2 (h : v = 0#64 ∨ (v - a).toNat < s) (h0 : ¬ v = 0#64) (hn : s + k.toNat + l.toNat + m ≤ n + 1) : (v + k + l - a).toNat + m ≤ n := near2 (h.resolve_left h0) hn

end

end A64Safe.Give

syntax "give_near" : tactic
macro_rules
  | `(tactic| give_near) => `(tactic| first
    | (with_reducible apply Or.inl; with_reducible apply A64Safe.Give.near0; (focus with_reducible assumption); decide)
    | (with_reducible apply Or.inl; with_reducible apply A64Safe.Give.near1; (focus with_reducible assumption); decide)
    | (with_reducible apply Or.inl; with_reducible apply A64Safe.Give.near2; (focus with_reducible assumption); decide)
    | (with_reducible apply Or.inl; with_reducible apply A64Safe.Give.full0; (focus with_reducible assumption); (focus with_reducible assumption); decide)
    | (with_reducible apply Or.inl; with_reducible apply A64Safe.Give.full1; (focus with_reducible assumption); (focus with_reducible assumption); decide)
    | (with_reducible apply Or.inl; with_reducible apply A64Safe.Give.full2; (focus with_reducible assumption); (focus with_reducible assumption); decide)
    | (with_reducible apply Or.inr; give_near))

macro "give_vc" : tactic => `(tactic| (
  repeat' (first | exact True.intro | apply And.intro | (intro h; subst h) | intro _)
  all_goals (first | give_near | out_vc)))

theorem A64Safe.Give.less {w : Nat} {x y : BitVec w} (h : y.toNat ≤ x.toNat) : (x - y).toNat = x.toNat - y.toNat :=
  BitVec.toNat_sub_of_le (BitVec.le_def.2 h)

macro "give_fit" : tactic => `(tactic| (
  (try simp -implicitDefEqProofs (disch := omega) only [bitvec_to_nat, Nat.reducePow, Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, Nat.shiftLeft_eq, Nat.mod_eq_of_lt])
  omega))

macro "give_less" : tactic => `(tactic| (
  (try simp only [*])
  (try simp -implicitDefEqProofs (disch := give_fit) only [↓A64Safe.Give.less, bitvec_to_nat, Nat.reducePow, Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, Nat.shiftLeft_eq])
  give_fit))

macro "give_vo" : tactic => `(tactic| (
  (repeat' (first | exact True.intro | apply And.intro | refine A64Safe.Give.sel_split ?_ ?_ | (intro h; subst h) | intro _))
  all_goals (try simp only [A64Safe.off_back, A64Safe.off_none, A64Safe.off_less, BitVec.add_assoc] at *)
  all_goals (first
    | (with_reducible apply Or.inl; out_core)
    | (with_reducible apply Or.inr; out_or)
    | out_core
    | give_less)))

#print axioms A64Safe.Give.gets_told
#print axioms A64Safe.Give.nest_told
