import Linear.Compose

open Checked Model

namespace Linear

def Cert.contract (P : Prog) (c : Cert) : Pact :=
  { pre := (c.pact P).pre
    post := fun args v => (∀ r ∈ c.pre, r.Holds (paramNode args (blockAt P.bs 0).params)) →
      ∀ r ∈ c.post, r.Holds (resultNode args (blockAt P.bs 0).params v) }

section
variable {m : Level} {P : Prog} {S : Promises} {c : Cert} {C : CallRel}

theorem run_step {b i : Nat} {σ : Env} {b' i' : Nat} {σ' : Env} (hs : Step P C (.run b i σ) (.run b' i' σ')) :
    (∃ (B : Block) (I : Inst), P.bs[b]? = some B ∧ B.insts[i]? = some I ∧
      ∀ v, (∀ r, I.res = some r → v ≠ r) → σ' v = σ v) ∨
    (∃ (B : Block) (e : Edge), P.bs[b]? = some B ∧ e ∈ termEdges b B.term ∧
      Jump P σ e.target e.args (.run b' i' σ')) := by
  cases hs with
  | @inst b i σ B I xs _ hB hI hx hst =>
    refine .inl ⟨B, I, hB, hI, fun v hv => ?_⟩
    obtain ⟨_, _, ⟨_, e, _⟩ | ⟨r, x, hr, _, e, _⟩⟩ := hst.run_inv
    · rw [e]
    · rw [e, upd_other _ _ (hv r hr)]
  | @br b σ B t as _ hB hterm hj => exact .inr ⟨B, ⟨b, t, as, none⟩, hB, by simp [hterm, termEdges], hj⟩
  | @cbrT b σ B o t ta f fa _ hB hterm _ hj =>
    exact .inr ⟨B, ⟨b, t, ta, some (o, true)⟩, hB, by simp [hterm, termEdges], hj⟩
  | @cbrF b σ B o t ta f fa _ hB hterm _ hj =>
    exact .inr ⟨B, ⟨b, f, fa, some (o, false)⟩, hB, by simp [hterm, termEdges], hj⟩
  | @sw b σ B s ts t as _ hB hterm hmem hj =>
    exact .inr ⟨B, ⟨b, t, as, none⟩, hB, by simpa [hterm, termEdges] using hmem, hj⟩

theorem entry_kept (ha : Accepted m P S c) (hne : ∀ e ∈ edgesOf P.bs, e.target ≠ 0) {σ₀ σ : Env} {b i : Nat}
    (hr : LReach m P C σ₀ (.run b i σ)) {v k : Nat} (hi : (indexOf P.bs).inst v = none)
    (hv : (indexOf P.bs).param v = some (0, k)) : σ v = σ₀ v := by
  suffices ∀ s, LReach m P C σ₀ s → ∀ b i σ, s = .run b i σ → σ v = σ₀ v from this _ hr b i σ rfl
  intro s hs
  induction hs with
  | init => intro b i σ e; cases e; rfl
  | @step s s' _ hst ih =>
    intro b i σ e; subst e
    obtain ⟨b0, i0, σ1, rfl⟩ := hst.1.1.from_run
    rw [← ih b0 i0 σ1 rfl]
    rcases run_step hst.1.1 with ⟨B, I, hB, hI, h⟩ | ⟨B, e, hB, he, hj⟩
    · refine h v (fun r hr e => ?_)
      subst e
      rw [ha.inst b0 B i0 I v hB hI hr] at hi; cases hi
    · obtain ⟨B', xs, hB', _, _, hst⟩ := hj
      cases hst
      refine bindAll_notin (fun hm => ?_)
      obtain ⟨k', hk'⟩ := List.mem_iff_getElem?.mp hm
      rw [ha.param _ B' k' v hB' hk'] at hv
      simp only [Option.some.injEq, Prod.mk.injEq] at hv
      exact hne e (mem_edgesOf hB he) hv.1

theorem ret_step {b i : Nat} {σ : Env} {v : Option Val} (hs : Step P C (.run b i σ) (.ret v)) :
    ∃ B o, P.bs[b]? = some B ∧ i = B.insts.length ∧ B.term = .ret o ∧ evalRet P.fn σ o = some v := by
  cases hs with
  | inst _ _ _ hst => cases hst
  | br _ _ hj => obtain ⟨_, _, _, _, _, hst⟩ := hj; cases hst
  | cbrT _ _ _ hj => obtain ⟨_, _, _, _, _, hst⟩ := hj; cases hst
  | cbrF _ _ _ hj => obtain ⟨_, _, _, _, _, hst⟩ := hj; cases hst
  | sw _ _ _ hj => obtain ⟨_, _, _, _, _, hst⟩ := hj; cases hst
  | ret hB ht hv => exact ⟨_, _, hB, rfl, ht, hv⟩

theorem post_true (hC : Promised S C) {args : List Val} {σ₀ : Env} {v : Option Val} (h : (acceptAt m P S c).val = true)
    (h₀ : Init P args σ₀) (hpre : RowsHold σ₀ c.pre) (hr : LReach m P C σ₀ (.ret v)) :
    ∀ r ∈ c.post, r.Holds (resultNode (args.map seen) (blockAt P.bs 0).params (v.map seen)) := by
  intro r hrow
  have ha := accepted h
  have hpost := ha.post
  unfold postOk at hpost
  simp only at hpost
  split at hpost
  · rename_i he; rw [he] at hrow; cases hrow
  simp only [and_val, of_val, each_val, decide_eq_true_eq, List.all_eq_true] at hpost
  obtain ⟨hrows, hne, hlen, hrets⟩ := hpost
  cases hr with
  | step hs hst =>
    obtain ⟨b, i, σ, rfl⟩ := hst.1.1.from_run
    have hg := good_reach hC ha h₀ hpre hs
    obtain ⟨B, o, hB, rfl, hterm, hv⟩ := ret_step hst.1.1
    obtain ⟨k, _, hz⟩ := zip_left hlen (mem_retsOf hB hterm)
    have hk := hrets _ hz
    simp only at hk
    split at hk
    · rename_i V hV
      simp only [and_val] at hk
      have ⟨h1, _⟩ := before_all hV hB
      have hfacts := hg.facts hC ha hV (Nat.le_refl _)
      rw [h1] at hfacts
      refine proveThrough_sound hk.2 hfacts (fun s hsr t ht a hn => ?_) r hrow
      obtain ⟨hkind, hname⟩ := (rowOk_val (hrows s hsr)).2 t ht
      unfold onReturn at hn
      unfold resultNode
      split at hn
      · rename_i hres
        rw [iteT hres]
        obtain ⟨o', rfl, hn⟩ := Option.bind_eq_some_iff.mp hn
        simp only [evalRet, Option.map_eq_some_iff] at hv
        obtain ⟨x, hx, rfl⟩ := hv
        rw [passed_eval hg.typed hx hkind hn]
        simp only [Option.map_some, seen_len]
        rcases hkind with hkind | hkind
        · simp only [hkind, ↓reduceIte]; cases x <;> rfl
        · simp [hkind, ND_LEN, ND_VAL]
      · rename_i hres
        rw [iteF hres]
        cases hn
        rw [eval_one]
        simp only [fromEntry, Bool.or_eq_true, decide_eq_true_eq, hres, false_or, Bool.and_eq_true,
          Option.isNone_iff_eq_none] at hname
        obtain ⟨hinst, hpar⟩ := hname
        obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hpar
        have hp' : (indexOf P.bs).param t.2.a = some (0, p) := by
          unfold Index.paramOf at hp
          split at hp
          · rename_i d q hq
            split at hp
            · rename_i hc; cases hp; rw [hq, hc.1]
            · cases hp
          · cases hp
        rw [nodeInt_congr (entry_kept ha (fun e he => hne e he) hs hinst hp')]
        refine (paramNode_entry h₀ (fun i j q hi hj => ?_) hkind).symm
        obtain ⟨B0, hB0, _⟩ := h₀
        rw [blockAt_of hB0] at hi hj
        have h1 := ha.param 0 B0 i q hB0 hi
        rw [ha.param 0 B0 j q hB0 hj] at h1
        cases h1; rfl
    · cases hk

theorem post_holds {args : List Val} {σ₀ : Env} {v : Option Val} (h : (accept P c).val = true)
    (h₀ : Init P args σ₀) (hpre : RowsHold σ₀ c.pre) (hr : XReach P C σ₀ (.ret v)) :
    ∀ r ∈ c.post, r.Holds (resultNode (args.map seen) (blockAt P.bs 0).params (v.map seen)) :=
  post_true (nothing_promised C) h h₀ hpre (lreach_of hr)

theorem resultNode_seen (args : List Val) (ps : List Nat) (v : Option Val) :
    resultNode (args.map seen) ps (v.map seen) = resultNode args ps v := by
  funext n
  unfold resultNode paramNode
  split
  · cases v with
    | none => rfl
    | some x => cases x <;> rfl
  · split
    · rfl
    · rename_i i _
      rw [List.getElem?_map]
      cases args[i]? with
      | none => rfl
      | some x => cases x <;> rfl

theorem progAt_module {M : Module} {g : Nat} {P : Prog} (h : progAt M g = some P) : P.M = M := by
  unfold progAt at h
  obtain ⟨fn, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨bs, _, rfl⟩ := Option.map_eq_some_iff.mp h
  rfl

theorem paramNode_seen (args : List Val) (ps : List Nat) : paramNode (args.map seen) ps = paramNode args ps := by
  funext n
  unfold paramNode
  split
  · rfl
  · rename_i i _
    rw [List.getElem?_map]
    cases args[i]? with
    | none => rfl
    | some x => cases x <;> rfl

structure Agreed (S : Promises) (X : Nat → Pact) : Prop where
  keeps : ∀ g ys v, (X g).post ys v → Asked S g ys → ∀ r ∈ (S g).rows, r.Holds (resultNode ys (S g).params v)
  asks : ∀ g ys, Asked S g ys → (X g).pre ys

theorem Agreed.promised {X : Nat → Pact} (h : Agreed S X) : Promised S (Keeps X) := by
  intro g ys v hk ha r hr
  have := h.keeps g _ _ hk (by unfold Asked; rw [paramNode_seen]; exact ha) r hr
  rw [resultNode_seen] at this
  exact this

theorem Agreed.demanded {X : Nat → Pact} (h : Agreed S X) (g : Nat) (ys : List Val) (ha : Asked S g ys) :
    (X g).pre (ys.map seen) := h.asks g _ (by unfold Asked; rw [paramNode_seen]; exact ha)

def promiseOf (P : Prog) (c : Cert) : Promise := ⟨(blockAt P.bs 0).params, c.post, c.pre⟩

def promisesOf (book : Nat → Option (Prog × Cert)) : Promises := fun g =>
  match book g with
  | some e => promiseOf e.1 e.2
  | none => { params := [], rows := [] }

def pactsOf (book : Nat → Option (Prog × Cert)) : Nat → Pact := fun g =>
  match book g with
  | some e => e.2.contract e.1
  | none => {}

theorem book_agreed (book : Nat → Option (Prog × Cert)) : Agreed (promisesOf book) (pactsOf book) := by
  have h1 : ∀ {g e}, book g = some e → promisesOf book g = promiseOf e.1 e.2 := fun h => by unfold promisesOf; rw [h]
  have h2 : ∀ {g e}, book g = some e → pactsOf book g = e.2.contract e.1 := fun h => by unfold pactsOf; rw [h]
  constructor
  · intro g ys v hp ha r hr
    unfold Asked at ha
    cases hb : book g with
    | none => unfold promisesOf at hr; rw [hb] at hr; cases hr
    | some e =>
      rw [h1 hb] at ha hr ⊢
      rw [h2 hb] at hp
      exact hp ha r hr
  · intro g ys ha
    unfold Asked at ha
    cases hb : book g with
    | none => unfold pactsOf; rw [hb]; trivial
    | some e =>
      rw [h1 hb] at ha
      rw [h2 hb]
      exact ha

theorem contract_post {X : Nat → Pact} (h : (acceptAt m P S c).val = true) (hS : Agreed S X) {args : List Val} {σ₀ : Env}
    {v : Option Val} (h₀ : Init P args σ₀) (hr : LReach m P (Keeps X) σ₀ (.ret v)) :
    (c.contract P).post (args.map seen) (v.map seen) := fun hpre =>
  post_true hS.promised h h₀ ((pre_rows (accepted h) h₀).mp hpre) hr

theorem inside_fnOk {M : Module} {X : Nat → Pact} {g : Nat} (h : (acceptAt m P S c).val = true) (hP : progAt M g = some P)
    (hS : Agreed S X) (hX : X g = c.contract P) : FnOkAt m M X c.insideAll g P where
  checks := fun _ _ _ q hq => by simp [Cert.insideAll, Cert.inside] at hq
  jumps := fun _ _ _ p hp => by simp [Cert.insideAll, Cert.inside] at hp
  calls := fun _ _ _ q hq => by simp [Cert.insideAll, Cert.inside] at hq
  entryChecks := fun args σ₀ h₀ hpre q hq => by
    rw [hX] at hpre
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
    exact checks_pass hS.promised h h₀ ((pre_rows (accepted h) h₀).mp hpre) k hk
  entryJumps := fun args σ₀ h₀ hpre => by
    rw [hX] at hpre
    exact jumps_fixed hS.promised h h₀ ((pre_rows (accepted h) h₀).mp hpre)
  entryCalls := fun args σ₀ h₀ hpre => by
    rw [hX] at hpre
    exact calls_meet (progAt_module hP) hS.promised hS.demanded h h₀ ((pre_rows (accepted h) h₀).mp hpre)
  post := fun args σ₀ v h₀ hr => by rw [hX]; exact contract_post h hS h₀ hr

theorem always_fnOk {M : Module} {X : Nat → Pact} {g : Nat} (h : (acceptAt m P S c).val = true) (hn : c.pre = [])
    (hP : progAt M g = some P) (hS : Agreed S X)
    (hpost : ∀ args σ₀ v, Init P args σ₀ → LReach m P (Keeps X) σ₀ (.ret v) → (X g).post (args.map seen) (v.map seen)) :
    FnOkAt m M X c.alwaysAll g P where
  checks := fun args σ₀ h₀ q hq => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
    exact checks_pass hS.promised h h₀ (by rw [hn]; intro r hr; cases hr) k hk
  jumps := fun args σ₀ h₀ => jumps_fixed hS.promised h h₀ (by rw [hn]; intro r hr; cases hr)
  calls := fun args σ₀ h₀ =>
    calls_meet (progAt_module hP) hS.promised hS.demanded h h₀ (by rw [hn]; intro r hr; cases hr)
  entryChecks := fun _ _ _ _ q hq => by simp [Cert.alwaysAll, Cert.always] at hq
  entryJumps := fun _ _ _ _ p hp => by simp [Cert.alwaysAll, Cert.always] at hp
  entryCalls := fun _ _ _ _ q hq => by simp [Cert.alwaysAll, Cert.always] at hq
  post := hpost

theorem own_fnOk {M : Module} {X : Nat → Pact} {g : Nat} (h : (acceptAt m P S c).val = true) (hn : c.pre = [])
    (hP : progAt M g = some P) (hS : Agreed S X) (hX : X g = c.contract P) : FnOkAt m M X c.alwaysAll g P :=
  always_fnOk h hn hP hS (fun _ _ _ h₀ hr => by rw [hX]; exact contract_post h hS h₀ hr)

theorem two_entries_fnOk {M : Module} {X : Nat → Pact} {g : Nat} {c' : Cert} (h' : (acceptAt m P S c').val = true)
    (hn : c'.pre = []) (h : (acceptAt m P S c).val = true) (hP : progAt M g = some P) (hS : Agreed S X)
    (hX : X g = c.contract P) : FnOkAt m M X (both c'.alwaysAll c.insideAll) g P :=
  plans_add (always_fnOk h' hn hP hS (inside_fnOk h hP hS hX).post) (inside_fnOk h hP hS hX)

theorem accept_fnOk_post {M : Module} {X : Nat → Pact} {g : Nat} (h : (accept P c).val = true)
    (hX : X g = c.contract P) : FnOk M X c.inside g P where
  checks := fun _ _ _ q hq => by simp [Cert.inside] at hq
  jumps := fun _ _ _ p hp => by simp [Cert.inside] at hp
  calls := fun _ _ _ q hq => by simp [Cert.inside] at hq
  entryChecks := fun args σ₀ h₀ hpre q hq => by
    rw [hX] at hpre
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
    exact checks_quiet h h₀ ((pre_rows (accepted h) h₀).mp hpre) k hk
  entryJumps := fun args σ₀ h₀ hpre => by
    rw [hX] at hpre
    exact jumps_taken h h₀ ((pre_rows (accepted h) h₀).mp hpre)
  entryCalls := fun _ _ _ _ q hq => by simp [Cert.inside] at hq
  post := fun args σ₀ v h₀ hr => by
    rw [hX]
    exact fun hpre => post_holds h h₀ ((pre_rows (accepted h) h₀).mp hpre) hr

end

end Linear
