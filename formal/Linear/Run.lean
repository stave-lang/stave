import Linear.Sound

open Checked Model

namespace Linear

section
variable {m : Level} {P : Prog} {S : Promises} {C : CallRel} {c : Cert}

theorem kept_ne {ix : Index} {b j i v r : Nat} (hv : ix.kept b j v = true) (hr : ix.inst r = some (b, i))
    (hj : j ≤ i) : v ≠ r := by
  intro e; subst e
  simp only [Index.kept, hr, ne_eq, not_true_eq_false, decide_false, Bool.false_or, decide_eq_true_eq] at hv
  omega

theorem RowsHold.frame {σ σ' : Env} {rs : List Row} (h : RowsHold σ rs)
    (hs : ∀ r ∈ rs, ∀ t ∈ r.terms, σ' t.2.a = σ t.2.a) : RowsHold σ' rs := by
  intro r hr
  have := h r hr
  unfold Row.Holds at *
  rw [eval_congr (fun t ht => nodeInt_congr (hs r hr t ht))]
  exact this

theorem After.frame {I : Inst} {σ σ' : Env} (h1 : ∀ v, Opnd.val v ∈ I.args → σ' v = σ v)
    (h2 : ∀ r, I.res = some r → σ' r = σ r) (h : After m P C I σ) : After m P C I σ' := by
  refine ⟨h.fact.frame h1 h2, fun x y t r hop hx ht hr => ?_, fun g args hop hargs hf => ?_, fun hm n x y t r d hop hx ht hr hd => ?_⟩
  · rw [evalArgs_frame h1] at hx
    rw [h2 r hr]; exact h.product x y t r hop hx ht hr
  · obtain ⟨ys, v, hys, hans, hres⟩ := h.answer g args hop hargs hf
    refine ⟨ys, v, ?_, hans, fun r hr => ?_⟩
    · rw [evalArgs_frame (fun v hv => h1 v (by simp [hargs, hv]))]; exact hys
    · rw [h2 r hr]; exact hres r hr
  · rw [evalArgs_frame h1] at hx
    rw [h2 r hr]; exact h.word hm n x y t r d hop hx ht hr hd

theorem Local.frame {d n : Nat} {σ σ' : Env} {B : Block} {k : BlockCert} (hB : P.bs[d]? = some B) (hk : c.blocks[d]? = some k)
    (hc : closedAt P (indexOf P.bs) c d = true) (hs : ∀ v, (indexOf P.bs).inside (c.chain d) v = true → σ' v = σ v)
    (h : Local m P C c d n σ) : Local m P C c d n σ' := by
  obtain ⟨h1, h2, h3⟩ := closed_spec hc hB hk
  refine ⟨fun k' hk' => ?_, fun k' hk' p hp => ?_, fun B' j I hB' hj hI hl => ?_⟩
  · rw [hk] at hk'; cases hk'
    exact (h.inv k hk).frame (fun r hr t ht => hs _ (h1 r hr t ht))
  · rw [hk] at hk'; cases hk'
    have hold := h.products k hk p hp
    obtain ⟨e1, e2, e3⟩ := h2 p hp
    unfold Product.Holds at *
    have same : ∀ {v}, σ' v = σ v → nodeInt σ' (nodeVal v) = nodeInt σ (nodeVal v) := fun e => nodeInt_congr e
    rw [same (hs _ e1), same (hs _ e2), same (hs _ e3)]; exact hold
  · rw [hB] at hB'; cases hB'
    obtain ⟨h4, h5⟩ := h3 j I hI hl
    exact (h.after B j I hB hj hI hl).frame (fun v hv => hs v (h4 v hv)) (fun r hr => hs r (h5 r hr))

theorem closed_get {d : Nat} (h : closedAt P (indexOf P.bs) c d = true) : ∃ B k, P.bs[d]? = some B ∧ c.blocks[d]? = some k := by
  unfold closedAt at h
  split at h
  · rename_i B k hB hk; exact ⟨B, k, hB, hk⟩
  · cases h

theorem jumpArgs_get {M : Module} {fn : Fn} {σ : Env} {ps : List Nat} {os : List Opnd} {xs : List Val}
    (h : jumpArgs M fn σ ps os = some xs) {k p : Nat} (hp : ps[k]? = some p) :
    ∃ o x, os[k]? = some o ∧ xs[k]? = some x ∧ jumpArg M fn σ p o = some x := by
  induction ps generalizing os xs k with
  | nil => simp at hp
  | cons q ps ih =>
    cases os with
    | nil => simp [jumpArgs] at h
    | cons o os =>
      simp only [jumpArgs] at h
      split at h
      · rename_i x ys hx hys
        cases h
        cases k with
        | zero => simp at hp; subst hp; exact ⟨o, x, rfl, rfl, hx⟩
        | succ k =>
          obtain ⟨o', x', h1, h2, h3⟩ := ih hys (k := k) (by simpa using hp)
          exact ⟨o', x', by simpa using h1, by simpa using h2, h3⟩
      · cases h

theorem bindAll_at {ps : List Nat} {xs : List Val} {σ : Env} {k v : Nat} {x : Val} (hp : ps[k]? = some v)
    (hx : xs[k]? = some x) (hu : ∀ (i : Nat), ps[i]? = some v → i = k) : bindAll ps xs σ v = some x := by
  induction ps generalizing xs σ k with
  | nil => simp at hp
  | cons p ps ih =>
    cases xs with
    | nil => simp at hx
    | cons y xs =>
      simp only [bindAll]
      cases k with
      | zero =>
        simp at hp hx; subst hp hx
        rw [bindAll_notin]
        · simp
        · intro hm
          obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
          have := hu (i + 1) (by simpa using hi)
          omega
      | succ k =>
        exact ih (by simpa using hp) (by simpa using hx) (fun i hi => by
          have := hu (i + 1) (by simpa using hi)
          omega)

theorem nodeInt_move {σ σ' : Env} {n : Node} {v : Nat} (h : σ' n.a = σ v) :
    nodeInt σ { n with a := v } = nodeInt σ' n := by
  simp only [nodeInt, h]

theorem not_bool_of_int {v : Nat} (h : (intType P v).isSome = true) : isBoolTy P.M P.fn v = false := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp h
  unfold intType at ht
  obtain ⟨u, hu, ht⟩ := Option.bind_eq_some_iff.mp ht
  unfold tyInt at ht
  unfold isBoolTy
  rw [hu]
  simp only
  split at ht
  · rename_i r hr
    split at ht
    · rename_i htag
      rw [hr]
      simp [htag, TK_INT, TK_BOOL]
    · cases ht
  · cases ht

theorem onEdge_eval {ix : Index} {σ : Env} {t : Nat} {ps : List Nat} {os : List Opnd} {xs : List Val} (hT : Typed P σ)
    (hix : ∀ (k p : Nat), ps[k]? = some p → ix.param p = some (t, k)) (hj : jumpArgs P.M P.fn σ ps os = some xs)
    {n : Node} {a : Affine} (h : onEdge P ix t ps os n = some a) :
    a.eval (nodeInt σ) = nodeInt (bindAll ps xs σ) n := by
  unfold onEdge at h
  split at h
  · rename_i hp
    cases h
    rw [eval_one]
    refine (nodeInt_congr (bindAll_notin ?_)).symm
    intro hm
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hm
    simp [Index.paramOf, hix k _ hk, hk] at hp
  · rename_i k hp
    have hk : ps[k]? = some n.a := by
      unfold Index.paramOf at hp
      split at hp
      · split at hp
        · rename_i hc; cases hp; exact hc.2
        · cases hp
      · cases hp
    obtain ⟨o, x, ho, hx, hjx⟩ := jumpArgs_get hj hk
    have hb : bindAll ps xs σ n.a = some x := bindAll_at hk hx (fun i hi => by
      have h1 := hix i _ hi
      rw [hix k _ hk] at h1; cases h1; rfl)
    rw [ho] at h
    simp only [Option.bind_some] at h
    unfold passed at h
    split at h
    · cases h
      rw [eval_one]
      exact nodeInt_move (by rw [hb]; exact hjx.symm)
    · split at h
      · rename_i hkind
        cases h
        cases hjx
        rw [eval_number]
        simp [nodeInt, hkind, ND_LEN, ND_VAL, hb, lenOf]
      · cases h
    · split at h
      · rename_i cst hc
        simp only [jumpArg, not_bool_of_int hc.2, Bool.false_eq_true, ↓reduceIte] at hjx
        have := intOpnd_val hT h hjx
        subst this
        simp [nodeInt, hc.1, hb]
      · cases h
    · cases h

theorem Good.edge (hC : Promised S C) (ha : Accepted m P S c) {b : Nat} {σ : Env} {B : Block} {e : Edge} (hB : P.bs[b]? = some B)
    (hg : Good m P C c b B.insts.length σ) (he : e ∈ termEdges b B.term) (hsrc : e.src = b)
    (hc : ∀ o h, e.cond = some (o, h) → condVal P.fn σ o = some h) {b' i' : Nat} {σ' : Env}
    (hj : Jump P σ e.target e.args (.run b' i' σ')) : Good m P C c b' i' σ' := by
  obtain ⟨B', xs, hB', hxs, hpar, hst⟩ := hj
  cases hst
  have hlk : ∃ k, c.blocks[e.target]? = some k := by
    have := lt_of_get hB'
    rw [ha.len] at this
    exact ⟨_, List.getElem?_eq_getElem this⟩
  suffices h : ∀ k, c.blocks[e.target]? = some k → (∀ d ∈ (c.chain e.target).tail, d ∈ c.chain b) ∧
      RowsHold (bindAll B'.params xs σ) k.inv ∧ ∀ p ∈ k.products, p.Holds (bindAll B'.params xs σ) by
    refine ⟨hg.typed.bindAll hpar, ⟨fun k hk => (h k hk).2.1, fun k hk => (h k hk).2.2, fun _ j _ _ h => by omega⟩, ?_⟩
    intro d hd n
    obtain ⟨k, hk⟩ := hlk
    have hmem := (h k hk).1 d hd
    have hcl := tail_closed ha hd
    obtain ⟨Bd, kd, hBd, hkd⟩ := closed_get hcl
    refine Local.frame hBd hkd hcl (fun v hv => bindAll_notin (fun hm => ?_)) ?_
    · obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp hm
      have := (inside_spec hv).2 _ _ (ha.param _ B' q v hB' hq)
      have := chain_le this
      have := tail_lt hd
      omega
    · rcases chain_cases hmem with rfl | ht
      · rw [hB] at hBd; cases hBd
        exact ⟨hg.here.inv, hg.here.products, fun B2 j I hB2 _ hI hl => by
          rw [hB] at hB2; cases hB2
          exact hg.here.after B j I hB (get_lt hI) hI hl⟩
      · exact hg.above d ht n
  intro k hk
  obtain ⟨ec, hok⟩ := ha.edges b B e hB he
  simp only [edgeOk, and_val, of_val] at hok
  obtain ⟨-, hok⟩ := hok
  split at hok
  · rename_i V T hV hT
    simp only [and_val, of_val, each_val, decide_eq_true_eq] at hok
    rw [hsrc] at hV hok
    have ⟨h1, h2⟩ := before_all hV hB
    have hfacts := hg.facts hC ha hV (Nat.le_refl _)
    rw [h1] at hfacts
    rw [viewsOf_get hB' hk] at hT
    cases hT
    obtain ⟨hnest, hlen, hprods, hproofs⟩ := hok
    have hchain : V.chain = c.chain b := by
      obtain ⟨_, _, _, _, rfl⟩ := viewsOf_some hV; rfl
    refine ⟨?_, ?_, fun p hp => ?_⟩
    case refine_1 =>
      intro d hd
      rw [chain_tail] at hd
      split at hd
      · rename_i u hu
        have hh : (viewOf m P S c e.target B' k).chain.tail.head? = some u := by
          simp only [viewOf, chain_tail, hu]
          rw [chain_eq]; rfl
        rw [hh] at hnest
        simp only [Option.all_some, List.contains_iff_mem, hchain] at hnest
        exact chain_trans hnest d hd
      · cases hd
    case refine_3 =>
      obtain ⟨ref, _, hz⟩ := zip_left hlen hp
      have hsame := hprods _ hz
      simp only at hsame
      unfold sameProduct at hsame
      split at hsame
      · rename_i q hq
        rw [h2] at hq
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hsame
        have hold := hg.product hV (Nat.le_refl _) hq
        unfold Product.Holds at *
        have move : ∀ {n o : Node}, onEdge P (indexOf P.bs) e.target (viewOf m P S c e.target B' k).block.params e.args n = some (one o) →
            nodeInt (bindAll B'.params xs σ) n = nodeInt σ o := fun hn => by
          rw [← onEdge_eval hg.typed (fun k p hp => ha.param _ B' k p hB' hp) hxs hn, eval_one]
        rw [move hsame.1.1, move hsame.1.2, move hsame.2, hold]
      · cases hsame
    refine proveThrough_sound hproofs ?_ (fun r _ t _ a hn => onEdge_eval hg.typed ?_ hxs hn)
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact hfacts r hr
      · split at hr
        · rename_i o holds hcond
          cases hrows : condRows P (indexOf P.bs) b V o holds with
          | none => rw [hrows] at hr; simp at hr
          | some rows =>
            rw [hrows] at hr
            simp only [Option.getD_some] at hr
            obtain ⟨β, h3, h4⟩ := condRows_iff hg.typed
              (fun j I hI hl => hg.here.after B j I hB (get_lt hI) hI hl) h2 hrows
            rw [hc _ _ hcond] at h3
            cases h3
            exact h4.mp rfl r hr
        · simp at hr
    · exact fun k p hp => ha.param _ B' k p hB' hp
  · cases hok

theorem answer_step {b i : Nat} {σ : Env} {I : Inst} {xs : List Val} {b' i' : Nat} {σ' : Env}
    (h : IStep P C b i σ I xs (.run b' i' σ')) (hx : evalArgs P.fn σ I.args = some xs) {g : Nat} {args : List Opnd}
    (hop : I.op = .call) (hargs : I.args = .func g :: args)
    (hf : (P.M.fns[g]?).any (fun fn => !fn.known.contractFailed) = true) :
    ∃ ys v, evalArgs P.fn σ args = some ys ∧ C g ys v ∧ ∀ r, I.res = some r → ∃ x, v = some x ∧ σ' r = some x := by
  rw [hargs] at hx
  obtain ⟨x, ys, rfl, h1, h2⟩ := evalArgs_cons hx
  cases h1
  have hs : instSem P.M P.fn I (.fn g :: ys) = .call g ys := by
    cases hg : P.M.fns[g]? with
    | none => rw [hg] at hf; cases hf
    | some fn =>
      rw [hg] at hf
      simp only [Option.any_some, Bool.not_eq_true'] at hf
      simp [instSem, hop, hg, hf]
  cases h with
  | val h' => rw [hs] at h'; cases h'
  | unit h' => rw [hs] at h'; cases h'
  | anyVal h' => rw [hs] at h'; cases h'
  | anyUnit h' => rw [hs] at h'; cases h'
  | callVal h' hc hr hb =>
    rw [hs] at h'; cases h'
    refine ⟨ys, _, h2, hc, fun q hq => ?_⟩
    rw [hr] at hq; cases hq
    exact ⟨_, rfl, by simp⟩
  | callUnit h' hc hr =>
    rw [hs] at h'; cases h'
    exact ⟨ys, _, h2, hc, fun q hq => by rw [hr] at hq; cases hq⟩

theorem Good.step (hC : Promised S C) (ha : Accepted m P S c) {b i : Nat} {σ : Env} {b' i' : Nat} {σ' : Env}
    (hg : Good m P C c b i σ) (hs : LStep m P C (.run b i σ) (.run b' i' σ')) : Good m P C c b' i' σ' := by
  obtain ⟨⟨hs, hexact⟩, hword⟩ := hs
  cases hs with
  | @inst b i σ B I xs _ hB hI hx hst =>
    have hpost := hst.post hx
    obtain ⟨e1, e2, hcase⟩ := hst.run_inv
    subst e1 e2
    have hframe : ∀ v, (∀ r, I.res = some r → v ≠ r) → σ' v = σ v := by
      intro v hv
      rcases hcase with ⟨_, e, _⟩ | ⟨r, x, hr, _, e, _⟩
      · rw [e]
      · rw [e, upd_other _ _ (hv r hr)]
    have hargs : I.args.length ≤ WIDTH → ∀ v, Opnd.val v ∈ I.args → σ' v = σ v := fun hl v hv =>
      hframe v (fun r hr => kept_ne (ha.kept _ B i I v hB hI hl hv) (ha.inst _ B i I r hB hI hr) (Nat.le_refl _))
    refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
    case refine_5 =>
      intro d hd n
      have hcl := tail_closed ha hd
      obtain ⟨Bd, kd, hBd, hkd⟩ := closed_get hcl
      refine Local.frame hBd hkd hcl (fun v hv => hframe v (fun r hr e => ?_)) (hg.above d hd n)
      subst e
      have h1 := (inside_spec hv).1 _ _ (ha.inst _ B i I v hB hI hr)
      have h2 := chain_le h1
      have h3 := tail_lt hd
      omega
    · rcases hcase with ⟨_, e, _⟩ | ⟨r, x, _, hx', e, _⟩
      · rw [e]; exact hg.typed
      · rw [e]; exact hg.typed.upd hx'
    · intro k hk
      refine (hg.here.inv k hk).frame (fun r hr t ht => hframe _ (fun q hq => ?_))
      exact kept_ne ((ha.rows _ k hk r hr).2 t ht).2 (ha.inst _ B i I q hB hI hq) (Nat.zero_le _)
    · intro k hk p hp
      have hold := hg.here.products k hk p hp
      obtain ⟨_, h1, h2, h3⟩ := ha.products _ k hk p hp
      have same : ∀ {v}, (indexOf P.bs).kept b' 0 v = true → nodeInt σ' (nodeVal v) = nodeInt σ (nodeVal v) := fun hv =>
        nodeInt_congr (hframe _ (fun q hq => kept_ne hv (ha.inst _ B i I q hB hI hq) (Nat.zero_le _)))
      unfold Product.Holds at *
      rw [same h1, same h2, same h3]; exact hold
    · intro B' j I' hB' hj hI' hl
      rw [hB] at hB'; cases hB'
      by_cases e : j = i
      · subst e
        rw [hI] at hI'; cases hI'
        refine ⟨hpost (hargs hl), fun x y t r hop hxy ht hr => ?_, fun g args hop hargs' hf => ?_,
          fun hm n x y t r d hop hxy ht hr hd => ?_⟩
        · rw [evalArgs_frame (hargs hl)] at hxy
          have := hexact _ _ _ _ _ _ _ _ _ rfl hB hI hop hxy ht hr
          split at this
          · cases this; simp
          · cases this
        · obtain ⟨ys, v, hys, hans, hres⟩ := answer_step hst hx hop hargs' hf
          refine ⟨ys, v, ?_, hans, hres⟩
          rw [evalArgs_frame (fun v hv => hargs hl v (by simp [hargs', hv]))]; exact hys
        · rw [evalArgs_frame (hargs hl)] at hxy
          have := hword hm _ _ _ _ _ _ _ _ _ _ _ rfl hB hI hop hxy ht hr hd
          cases d with
          | ok z => cases this; exact ⟨z, rfl, by simp⟩
          | error k => cases this
      · have hj' : j < i := by omega
        refine (hg.here.after B j I' hB hj' hI' hl).frame (fun v hv => hframe v (fun r hr => ?_))
          (fun v hv => hframe v (fun r hr => ?_))
        · exact kept_ne (ha.kept _ B j I' v hB hI' hl hv) (ha.inst _ B i I r hB hI hr) (by omega)
        · intro e; subst e
          have h1 := ha.inst _ B j I' v hB hI' hv
          rw [ha.inst _ B i I v hB hI hr] at h1
          cases h1; omega
  | @br b σ B t as _ hB hterm hj =>
    exact Good.edge hC ha hB hg (e := ⟨b, t, as, none⟩) (by simp [hterm, termEdges]) rfl (by simp) hj
  | @cbrT b σ B o t ta f fa _ hB hterm hc hj =>
    exact Good.edge hC ha hB hg (e := ⟨b, t, ta, some (o, true)⟩) (by simp [hterm, termEdges]) rfl
      (by intro _ _ h; cases h; exact hc) hj
  | @cbrF b σ B o t ta f fa _ hB hterm hc hj =>
    exact Good.edge hC ha hB hg (e := ⟨b, f, fa, some (o, false)⟩) (by simp [hterm, termEdges]) rfl
      (by intro _ _ h; cases h; exact hc) hj
  | @sw b σ B s ts t as _ hB hterm hmem hj =>
    exact Good.edge hC ha hB hg (e := ⟨b, t, as, none⟩) (by simpa [hterm, termEdges] using hmem) rfl
      (by simp) hj

theorem Good.init (ha : Accepted m P S c) {args : List Val} {σ₀ : Env} (hpre : RowsHold σ₀ c.pre) (h₀ : Init P args σ₀) : Good m P C c 0 0 σ₀ := by
  obtain ⟨B0, hB0, hp, _, hσ⟩ := h₀
  refine ⟨?_, ⟨?_, fun k hk p hp => absurd rfl (ha.products 0 k hk p hp).1, fun _ j _ _ h => by omega⟩,
    fun d hd => absurd (tail_lt hd) (Nat.not_lt_zero d)⟩
  · rw [hσ]; exact Typed.bindAll (fun v x h => by simp at h) hp
  · intro k hk
    have : c.pre = k.inv := by simp [Cert.pre, hk]
    rw [← this]; exact hpre

theorem good_reach (hC : Promised S C) (ha : Accepted m P S c) {args : List Val} {σ₀ : Env} (h₀ : Init P args σ₀)
    (hpre : RowsHold σ₀ c.pre) {b i : Nat} {σ : Env} (hr : LReach m P C σ₀ (.run b i σ)) : Good m P C c b i σ := by
  suffices ∀ s, LReach m P C σ₀ s → ∀ b i σ, s = .run b i σ → Good m P C c b i σ from this _ hr b i σ rfl
  intro s hs
  induction hs with
  | init => intro b i σ e; cases e; exact Good.init ha hpre h₀
  | @step s s' _ hst ih =>
    intro b i σ e; subst e
    obtain ⟨b0, i0, σ1, rfl⟩ := hst.1.1.from_run
    exact (ih b0 i0 σ1 rfl).step hC ha hst

theorem flat_block {bs : List Block} {q b j : Nat} {I : Inst} (h : (flat bs)[q]? = some (b, j, I)) :
    ∃ B, bs[b]? = some B ∧ B.insts[j]? = some I := by
  obtain ⟨hb, hI, _⟩ := flat_get h
  refine ⟨bs[b], List.getElem?_eq_getElem hb, ?_⟩
  rw [blockAt_of (List.getElem?_eq_getElem hb)] at hI
  exact hI

theorem checks_pass (hC : Promised S C) {args : List Val} {σ₀ : Env}
    (h : (acceptAt m P S c).val = true) (h₀ : Init P args σ₀) (hpre : RowsHold σ₀ c.pre) :
    ∀ k ∈ c.checks, QuietAt m P C σ₀ k.inst := by
  intro k hk b j I σ xs hq hr hx
  have ha := accepted h
  have hg := good_reach hC ha h₀ hpre hr
  have hok := ha.checks k hk
  unfold checkOk at hok
  rw [hq] at hok
  split at hok
  · rename_i b' j' x n res ty heq
    cases heq
    split at hok
    · rename_i V i len hV hi hn
      simp only [and_val] at hok
      obtain ⟨u, v, rfl, hu, hv⟩ := evalArgs_two hx
      have eu := intOpnd_val hg.typed hi hu
      have ev := intOpnd_val hg.typed hn hv
      subst eu ev
      have hfacts := hg.facts hC ha hV (Nat.le_refl _)
      obtain ⟨hsteps, hbelow, hnonneg⟩ := hok
      have hall : ∀ r ∈ V.before j ++ k.steps.map (fun s => ((scalingOf P V j s).map (·.upper)).getD TRUE),
          r.Holds (nodeInt σ) := by
        intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · exact hfacts r hr
        · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
          have := each_val.mp hsteps s hs
          split at this
          · rename_i r' hr'
            simp only [and_val] at this
            rw [hr']
            exact scalingOf_sound hg hV (Nat.le_refl _) hr' (prove_sound this.2 hfacts)
          · cases this
      have h1 := (atMost_holds _ _ _ _).mp (prove_sound hbelow hall)
      have h2 : 0 ≤ i.eval (nodeInt σ) := by
        have h2 := hnonneg
        split at h2
        · rename_i hnat
          obtain ⟨i', hi'⟩ := Option.isSome_iff_exists.mp hnat
          have := (natOpnd_val hg.typed hi' hu)
          have e := this.1
          simp only [Val.int.injEq] at e
          rw [e]; exact this.2
        · have := (atMost_holds _ _ _ _).mp (prove_sound h2 hfacts)
          rw [eval_number] at this
          omega
      rw [instSem_checkBounds rfl, iteT ⟨h2, by omega⟩]
    · cases hok
  · cases hok

theorem branch_fixed (hC : Promised S C) {args : List Val} {σ₀ : Env} {holds : Bool}
    {k : Nat × List (List Use)} (h : (acceptAt m P S c).val = true) (h₀ : Init P args σ₀) (hpre : RowsHold σ₀ c.pre)
    (hok : (branchOk P (indexOf P.bs) (viewsOf m P S c) holds k).val = true) {σ : Env} {o : Opnd} {t : Nat}
    {ta : List Opnd} {f : Nat} {fa : List Opnd} (hr : LReach m P C σ₀ (.run k.1 (blockAt P.bs k.1).insts.length σ))
    (ht : (blockAt P.bs k.1).term = .cbr o t ta f fa) : condVal P.fn σ o = some holds := by
  have ha := accepted h
  have hg := good_reach hC ha h₀ hpre hr
  unfold branchOk at hok
  split at hok
  · rename_i V hV
    obtain ⟨B, kc, hB, _, _⟩ := viewsOf_some hV
    have ⟨h1, h2⟩ := before_all hV hB
    rw [blockAt_of hB] at ht hg
    rw [h2, ht] at hok
    simp only at hok
    split at hok
    · rename_i goals hgoals
      simp only [and_val] at hok
      have hfacts := hg.facts hC ha hV (Nat.le_refl _)
      rw [h1] at hfacts
      obtain ⟨β, h3, h4⟩ := condRows_iff hg.typed (fun j I hI hl => hg.here.after B j I hB (get_lt hI) hI hl) h2 hgoals
      rw [h3, h4.mpr (proveAll_sound hok.2 hfacts)]
    · cases hok
  · cases hok

theorem jumps_fixed (hC : Promised S C) {args : List Val} {σ₀ : Env}
    (h : (acceptAt m P S c).val = true) (h₀ : Init P args σ₀) (hpre : RowsHold σ₀ c.pre) :
    TakenAt m P C σ₀ true (c.jumps.map (·.1)) := by
  intro p hp σ o t ta f fa hr ht
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
  exact branch_fixed hC h h₀ hpre ((accepted h).jumps k hk) hr ht

theorem never_fixed (hC : Promised S C) {args : List Val} {σ₀ : Env}
    (h : (acceptAt m P S c).val = true) (h₀ : Init P args σ₀) (hpre : RowsHold σ₀ c.pre) :
    TakenAt m P C σ₀ false (c.never.map (·.1)) := by
  intro p hp σ o t ta f fa hr ht
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
  exact branch_fixed hC h h₀ hpre ((accepted h).never k hk) hr ht

structure Computes (P : Prog) (I : Inst) (xs : List Val) (x y : Int) (t : Bool × Nat) (r : Nat) (z : Int) : Prop where
  args : xs = [.int x, .int y]
  type : resInt P.M P.fn I = some t
  res : I.res = some r
  fits : inR t z
  op : (I.op = .add ∧ z = x + y) ∨ (I.op = .sub ∧ z = x - y) ∨ (I.op = .other MUL ∧ z = x * y)

theorem fits_value (hC : Promised S C) {args : List Val} {σ₀ : Env}
    (h : (acceptAt m P S c).val = true) (h₀ : Init P args σ₀) (hpre : RowsHold σ₀ c.pre) {k : FitCert} (hk : k ∈ c.fits)
    {b j : Nat} {I : Inst} {σ : Env} {xs : List Val} (hq : (flat P.bs)[k.inst]? = some (b, j, I))
    (hr : LReach m P C σ₀ (.run b j σ)) (hx : evalArgs P.fn σ I.args = some xs) :
    ∃ x y t r z, Computes P I xs x y t r z := by
  have ha := accepted h
  have hg := good_reach hC ha h₀ hpre hr
  have hok := ha.fits k hk
  unfold fitOk at hok
  rw [hq] at hok
  simp only at hok
  split at hok
  · rename_i V t e hV ht he
    obtain ⟨r, hres, ht⟩ := Option.bind_eq_some_iff.mp ht
    have hrt := resInt_of (P := P) hres
    rw [ht] at hrt
    simp only [and_val] at hok
    have hfacts := hg.facts hC ha hV (Nat.le_refl _)
    have h1 := (atMost_holds _ _ _ _).mp (prove_sound hok.1 hfacts)
    have h2 := (atMost_holds _ _ _ _).mp (prove_sound hok.2 hfacts)
    rw [eval_number] at h1 h2
    have hin : inR t (e.eval (nodeInt σ)) := ⟨by omega, by omega⟩
    unfold arith at he
    split at he
    · rename_i x y hargs
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
      obtain ⟨a, ha', d, hd, he⟩ := he
      rw [hargs] at hx
      obtain ⟨u, w, rfl, hu, hw⟩ := evalArgs_two hx
      have eu := intOpnd_val hg.typed ha' hu
      have ew := intOpnd_val hg.typed hd hw
      subst eu ew
      refine ⟨_, _, t, r, _, rfl, hrt, hres, hin, ?_⟩
      split at he
      · rename_i hop
        cases he
        exact .inl ⟨hop, eval_plus _ _ _⟩
      · split at he
        · rename_i hop
          cases he
          exact .inr (.inl ⟨hop, eval_minus _ _ _⟩)
        · split at he
          · rename_i hop
            refine .inr (.inr ⟨hop, ?_⟩)
            split at he
            · rename_i hd0
              cases he
              have : d.eval (nodeInt σ) = d.rest := by simp [Affine.eval, hd0, Lin.eval]
              rw [eval_scale, this, Int.mul_comm]
            · split at he
              · rename_i ha0
                cases he
                have : a.eval (nodeInt σ) = a.rest := by simp [Affine.eval, ha0, Lin.eval]
                rw [eval_scale, this]
              · cases he
          · cases he
    · cases he
  · cases hok

theorem istep_val {b i : Nat} {σ : Env} {I : Inst} {xs : List Val} {x : Val} {s : St} (hs : instSem P.M P.fn I xs = .val x)
    (h : IStep P C b i σ I xs s) : ∃ r, I.res = some r ∧ BindOk P r x ∧ s = .run b (i + 1) (upd σ r (some x)) := by
  cases h <;> simp_all

theorem Computes.lands {I : Inst} {b j : Nat} {σ : Env} {B : Block} {xs : List Val} {x y z : Int} {t : Bool × Nat} {r : Nat}
    {s : St} (hc : Computes P I xs x y t r z) (hB : P.bs[b]? = some B) (hI : B.insts[j]? = some I)
    (hx : evalArgs P.fn σ I.args = some xs) (hs : IStep P C b j σ I xs s) (he : Products P (.run b j σ) s) :
    s = .run b (j + 1) (upd σ r (some (.int z))) := by
  obtain ⟨rfl, ht, hr, hin, hop⟩ := hc
  rcases hop with ⟨hop, rfl⟩ | ⟨hop, rfl⟩ | ⟨hop, rfl⟩
  · have hsem := instSem_add (M := P.M) (fn := P.fn) (a := x) (b := y) hop ht
    rw [iteT hin] at hsem
    obtain ⟨q, hq, _, rfl⟩ := istep_val hsem hs
    rw [hr] at hq; cases hq; rfl
  · have hsem := instSem_sub (M := P.M) (fn := P.fn) (a := x) (b := y) hop ht
    rw [iteT hin] at hsem
    obtain ⟨q, hq, _, rfl⟩ := istep_val hsem hs
    rw [hr] at hq; cases hq; rfl
  · have := he _ _ _ _ _ _ _ _ _ rfl hB hI hop hx ht hr
    rw [iteT hin] at this
    exact this

def NoOverflowAt (m : Level) (P : Prog) (C : CallRel) (σ₀ : Env) (q : Nat) : Prop :=
  ∀ b j I σ s, (flat P.bs)[q]? = some (b, j, I) → LReach m P C σ₀ (.run b j σ) → LStep m P C (.run b j σ) s →
    ∀ k, s ≠ .trap k

theorem fits_pass (hC : Promised S C) {args : List Val} {σ₀ : Env}
    (h : (acceptAt m P S c).val = true) (h₀ : Init P args σ₀) (hpre : RowsHold σ₀ c.pre) :
    ∀ k ∈ c.fits, NoOverflowAt m P C σ₀ k.inst := by
  intro k hk b j I σ s hq hr hs tr e
  subst e
  obtain ⟨B, hB, hI⟩ := flat_block hq
  obtain ⟨⟨hs, hexact⟩, _⟩ := hs
  cases hs with
  | @inst _ _ _ B' I' xs _ hB' hI' hx hst =>
    rw [hB] at hB'; cases hB'
    rw [hI] at hI'; cases hI'
    obtain ⟨x, y, t, r, z, hc⟩ := fits_value hC h h₀ hpre hk hq hr hx
    have := hc.lands hB hI hx hst hexact
    cases this
  | br _ _ hj => obtain ⟨_, _, _, _, _, hst⟩ := hj; cases hst
  | cbrT _ _ _ hj => obtain ⟨_, _, _, _, _, hst⟩ := hj; cases hst
  | cbrF _ _ _ hj => obtain ⟨_, _, _, _, _, hst⟩ := hj; cases hst
  | sw _ _ _ hj => obtain ⟨_, _, _, _, _, hst⟩ := hj; cases hst

theorem calls_meet {X : Nat → Pact} {M : Module} (hM : P.M = M) (hC : Promised S (Keeps X))
    (hD : ∀ g ys, Asked S g ys → (X g).pre (ys.map seen)) {args : List Val} {σ₀ : Env}
    (h : (acceptAt m P S c).val = true) (h₀ : Init P args σ₀) (hpre : RowsHold σ₀ c.pre) :
    CallsMeetAt m M X P σ₀ c.calls := by
  intro q hq b j I σ hflat hr
  have ha := accepted h
  have hg := good_reach hC ha h₀ hpre hr
  have hok := ha.calls q hq
  simp only [callOk, of_val, hflat] at hok
  split at hok
  · rename_i g rest V hargs hV
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hok
    obtain ⟨⟨hop, hsome⟩, s, hs, e⟩ := hok
    subst e
    refine ⟨g, rest, hop, hargs, hM ▸ hsome, fun ys hys => hD g ys ?_⟩
    obtain ⟨B, hB, hI⟩ := flat_block hflat
    have hI' : V.block.insts[s.place]? = some I := by rw [(before_all hV hB).2]; exact hI
    exact (stepOk_sound (ha.steps b V hV s hs) hI' hg.typed (hg.facts hC ha hV (Nat.le_refl _))).asked g rest ys hop hargs hys
  · cases hok

end

theorem nothing_promised (C : CallRel) : Promised noPromises C := fun _ _ _ _ _ r hr => by cases hr

def NeverTaken (P : Prog) (C : CallRel) (σ₀ : Env) (J : List Nat) : Prop :=
  ∀ p ∈ J, ∀ σ c t ta f fa, XReach P C σ₀ (.run p (blockAt P.bs p).insts.length σ) →
    (blockAt P.bs p).term = .cbr c t ta f fa → condVal P.fn σ c = some false

def NoOverflow (P : Prog) (C : CallRel) (σ₀ : Env) (q : Nat) : Prop :=
  ∀ b j I σ s, (flat P.bs)[q]? = some (b, j, I) → XReach P C σ₀ (.run b j σ) → XStep P C (.run b j σ) s →
    ∀ k, s ≠ .trap k

section
variable {P : Prog} {c : Cert} {C : CallRel} {args : List Val}

theorem invariants_hold {σ₀ σ : Env} {b : Nat} {B : BlockCert}
    (h : (accept P c).val = true) (h₀ : Init P args σ₀) (hpre : RowsHold σ₀ c.pre)
    (hr : XReach P C σ₀ (.run b 0 σ)) (hB : c.blocks[b]? = some B) : RowsHold σ B.inv :=
  (good_reach (nothing_promised C) (accepted h) h₀ hpre (lreach_of hr)).here.inv B hB

theorem checks_quiet {σ₀ : Env} (h : (accept P c).val = true) (h₀ : Init P args σ₀) (hpre : RowsHold σ₀ c.pre) :
    ∀ k ∈ c.checks, Quiet P C σ₀ k.inst := fun k hk b j I σ xs hq hr hx =>
  checks_pass (nothing_promised C) h h₀ hpre k hk b j I σ xs hq (lreach_of hr) hx

theorem jumps_taken {σ₀ : Env} (h : (accept P c).val = true) (h₀ : Init P args σ₀) (hpre : RowsHold σ₀ c.pre) :
    Taken P C σ₀ (c.jumps.map (·.1)) := fun p hp σ o t ta f fa hr ht =>
  jumps_fixed (nothing_promised C) h h₀ hpre p hp σ o t ta f fa (lreach_of hr) ht

theorem branches_refuted {σ₀ : Env} (h : (accept P c).val = true) (h₀ : Init P args σ₀) (hpre : RowsHold σ₀ c.pre) :
    NeverTaken P C σ₀ (c.never.map (·.1)) := fun p hp σ o t ta f fa hr ht =>
  never_fixed (nothing_promised C) h h₀ hpre p hp σ o t ta f fa (lreach_of hr) ht

theorem fits_quiet {σ₀ : Env} (h : (accept P c).val = true) (h₀ : Init P args σ₀) (hpre : RowsHold σ₀ c.pre) :
    ∀ k ∈ c.fits, NoOverflow P C σ₀ k.inst := fun k hk b j I σ s hq hr hs =>
  fits_pass (nothing_promised C) h h₀ hpre k hk b j I σ s hq (lreach_of hr) (lstep_of hs)

end

end Linear
