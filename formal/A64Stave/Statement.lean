import A64Stave.Sound

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Stave

open A64 (Width)
open A64Run (Prog Env Blocks Calls Sig Least Eqs Meets Ends iter envOf body noMem paramsAt jumps)
open Ir (Val Module Vid Bid FnId World Block)
open Ir.Code (Names Must Back Spec At)

def IrMeets (W : World) (M : Module) (f : FnId) (g : Sig) (den : List A64Run.Val → Option (BitVec g.ret.bits)) : Prop :=
  ∀ as m, as.map A64Run.Val.wd = g.args →
    (∀ r, den as = some r → Spec W M f (as.map encV) m fun v n => v = some (U r) ∧ n = m) ∧
    (g.exact = true → den as = none → Endless W M f (as.map encV) m)

noncomputable abbrev denOf (c : A64Run.Callee) (C : Calls) (g : Nat) (as : List A64Run.Val) : Option (BitVec c.sig.ret.bits) :=
  A64Run.calleeDen C g c.sig.ret c.total as

def IrCallees (W : World) (M : Module) (gs : List FnId) (u : A64Run.Fn) (C : Calls) : Prop :=
  ∀ (g : Nat) (c : A64Run.Callee) (q : FnId), u.callees[g]? = some c → gs[g]? = some q → IrMeets W M q c.sig (denOf c C g)

def Typed (M : Module) (f : FnId) (g : Sig) : Prop :=
  ∃ x b, M.fn? f = some x ∧ M.block? f 0 = some b ∧ x.head.params.map M.tab.types.key = g.args.map (fun w => (un w).key) ∧
    x.head.ret.map M.tab.types.key = some (un g.ret).key ∧ b.params.map (·.2) = x.head.params

def Same (W : World) (M : Module) (f : FnId) (u : A64Run.Fn) (ps : List Prog) (C : Calls) (img : A64Run.Mem) (entry : BitVec 64)
    (den : List A64Run.Val → Option (BitVec u.sig.ret.bits)) : Prop :=
  Typed M f u.sig ∧
  (∀ as r, as.map A64Run.Val.wd = u.sig.args → (den as = some r ↔ Ends u ps C 0 as noMem r)) ∧
  ∀ s as, A64Run.Pre img entry u.sig.depth s → as.map A64Run.Val.wd = u.sig.args → A64Run.ArgsAt s as u.sig.locs →
    (∀ r, den as = some r → A64Run.Returns u.sig.depth u.sig.keep u.sig.ret s r u.sig.fret ∧
      ∀ m, Spec W M f (as.map encV) m fun v n => v = some (U r) ∧ n = m) ∧
    (den as = none → u.sig.exact = true → A64Run.Forever s ∧ ∀ m, Endless W M f (as.map encV) m)

theorem heads_ok {c : Ctx} {fuel : Nat} : ∀ {ps : List Prog} {j : Nat}, headsOk c fuel ps j = .ok () → ∀ h p, ps[h]? = some p →
    headOk c fuel p (j + h) = .ok ()
  | [], _, _, h, p, hp => by cases hp
  | q :: ps, j, hk, h, p, hp => by
    unfold headsOk at hk
    split at hk
    · rename_i x hx
      cases x
      cases h with
      | zero => cases hp; exact hx
      | succ h =>
        have := heads_ok hk h p hp
        rwa [show j + 1 + h = j + (h + 1) by omega] at this
    · cases hk

theorem parsAt_ok : ∀ {ws : List Width} {j i : Nat} {s : Slot}, MEnv.get (parsAt j ws) i = some s →
    j ≤ i ∧ ws[i - j]? = some s.w ∧ s.t = mv s.w i ∧ s.z = 0
  | [], _, _, _, h => by cases h
  | w :: ws, j, i, s, h => by
    unfold parsAt at h
    by_cases hj : j = i
    · subst hj
      rw [MEnv.get_self (parsAt (j + 1) ws) ⟨j, w, mv w j, 0⟩] at h
      cases h
      exact ⟨Nat.le_refl _, by simp, rfl, rfl⟩
    · rw [MEnv.get_ne (parsAt (j + 1) ws) ⟨j, w, mv w j, 0⟩ hj] at h
      obtain ⟨h1, h2, h3⟩ := parsAt_ok h
      exact ⟨by omega, by rw [show i - j = i - (j + 1) + 1 by omega]; exact h2, h3⟩

theorem env_at {as : List A64Run.Val} {j : Nat} {a : A64Run.Val} (h : as[j]? = some a) : envOf as j = a := by
  simp [envOf, List.getD_eq_getElem?_getD, h]

theorem rd_at {as : List A64Run.Val} {j : Nat} {w : Width} (h : (as.map A64Run.Val.wd)[j]? = some w) :
    ∃ a, as[j]? = some a ∧ rd (envOf as) w j = encV a := by
  rw [List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨a, h1, rfl⟩ := h
  exact ⟨a, h1, rd_wd (env_at h1)⟩

theorem IOk.know {V : Env} {e : Names} {I : IEnv} (hI : IOk V e I) {v : Vid} {t : T} (h : e.val v = t.den V) : IOk V e (I.put v (some t)) := by
  intro v' t' hv
  by_cases hb : v = v'
  · subst hb
    rw [IEnv.get_self] at hv
    cases hv
    exact h
  · rw [IEnv.get_ne _ _ hb] at hv
    exact hI v' t' hv

theorem locsT_ok {V : Env} {e : Names} {as : List A64Run.Val} {I₀ : IEnv} (h₀ : IOk V e I₀) (hV : ∀ i, i < as.length → V (i + base) = envOf as i) :
    ∀ {l : List (Vid × Loc)} {I : IEnv}, locsT (as.map A64Run.Val.wd) I₀ l = some I → LocsOk e as l → IOk V e I
  | [], I, h, _ => by cases h; exact h₀
  | (v, x) :: l, I, h, hl => by
    simp only [locsT, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨t, h1, I, h2, rfl⟩ := h
    refine (locsT_ok h₀ hV h2 fun a b hm => hl a b (List.mem_cons_of_mem _ hm)).know ?_
    have h3 := hl v x List.mem_cons_self
    cases x with
    | lit k z => cases h1; exact h3.trans (lit_den k z).symm
    | par j =>
      simp only [locT, Option.map_eq_some_iff] at h1
      obtain ⟨w, h4, rfl⟩ := h1
      obtain ⟨a, h5, h6⟩ := h3
      obtain ⟨b, h7, h8⟩ := rd_at h4
      cases h5.symm.trans h7
      have hj : j < as.length := (List.getElem?_eq_some_iff.1 h5).1
      have h9 : rd V w (j + base) = rd (envOf as) w j := by
        have := hV j hj
        cases w <;> simp only [rd, this]
      exact h6.trans (h8.symm.trans h9.symm)

def cellV (e : Names) (cs : List Cl) (k : Nat) : A64Run.Val :=
  match cs[k]? with
  | some (.at v) => .w (BitVec.ofInt 32 (e.val v).toInt)
  | _ => .w 0#32

theorem cellV_ok {e : Names} {mm : A64Run.Mem} {cs : List Cl} (h : CellsAt e mm cs) {k : Nat} {v : Vid} (hk : cs[k]? = some (.at v)) :
    encV (cellV e cs k) = e.val v := by
  obtain ⟨y, h1, _⟩ := h k _ hk
  unfold cellV
  rw [hk]
  show U (BitVec.ofInt 32 (e.val v).toInt) = e.val v
  rw [h1]
  show U (BitVec.ofInt 32 (y.toNat : Int)) = U y
  rw [ofInt_toNat]

theorem cellsI_ok {V : Env} {e : Names} : ∀ {cs : List Cl} {j : Nat}, (∀ k v, cs[k]? = some (.at v) → e.val v = (T.var .w (j + k)).den V) →
    IOk V e (cellsI j cs)
  | [], _, _ => fun _ _ h => by cases h
  | c :: cs, j, h => by
    have h1 : IOk V e (cellsI (j + 1) cs) := cellsI_ok fun k v hk => by
      rw [show j + 1 + k = j + (k + 1) by omega]
      exact h (k + 1) v hk
    cases c with
    | «at» v => exact h1.know (h 0 v rfl)
    | lit n => exact h1
    | off => exact h1

theorem cellsZ_length (I : IEnv) : ∀ cs : List Cl, (cellsZ I cs).length = cs.length
  | [] => rfl
  | c :: cs => by cases c <;> exact congrArg (· + 1) (cellsZ_length I cs)

theorem cellsZ_ok {V : Env} {e : Names} {I : IEnv} (hI : IOk V e I) {mm : A64Run.Mem} : ∀ {cs : List Cl} {j : Nat},
    (∀ k c, cs[k]? = some c → CellAt e mm (j + k) c) → ∀ k t, Cells.at (cellsZ I cs) k = some t → ∃ y : BitVec 32, t.den V = U y ∧ Holds mm (j + k) y
  | [], _, _, _, _, h => by cases h
  | c :: cs, j, h, k, t, hk => by
    cases hb : Nat.beq k 0 with
    | true =>
      cases Nat.eq_of_beq_eq_true hb
      have h0 := h 0 c rfl
      cases c with
      | «at» v =>
        obtain ⟨y, h1, h2⟩ := h0
        exact ⟨y, (hI v t hk).symm.trans h1, h2⟩
      | lit n =>
        obtain ⟨y, h1, h2⟩ := h0
        cases hk
        exact ⟨y, (lit_den _ _).trans h1, h2⟩
      | off => cases hk
    | false =>
      have hne := Nat.ne_of_beq_eq_false hb
      have h1 : Cells.at (cellsZ I cs) (k - 1) = some t := by
        cases c <;> (unfold cellsZ Cells.at at hk; rw [hb] at hk; exact hk)
      have h2 := cellsZ_ok hI (cs := cs) (j := j + 1) (fun k c hc => by
        rw [show j + 1 + k = j + (k + 1) by omega]
        exact h (k + 1) c hc) (k - 1) t h1
      rwa [show j + 1 + (k - 1) = j + k by omega] at h2

theorem Cells.at_get : ∀ {Z : Cells} {k : Nat} {t : T}, Cells.at Z k = some t → Z[k]? = some (some t)
  | [], _, _, h => by cases h
  | z :: Z, k, t, h => by
    unfold Cells.at at h
    cases hb : Nat.beq k 0 with
    | true =>
      cases Nat.eq_of_beq_eq_true hb
      exact congrArg some h
    | false =>
      rw [hb] at h
      have hne := Nat.ne_of_beq_eq_false hb
      have := Cells.at_get (Z := Z) h
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      exact this

section
variable {W : World} {M : Module} {f : FnId} {u : A64Run.Fn} {ps : List Prog} {C : Calls} {cert : Cert}

theorem step_ok {d : Ir.Dest} {rest : List Ir.Frame} {m : Ir.Mem} {A : Aim W M d rest} {N : Prop} {R : BitVec u.sig.ret.bits → Prop}
    {J J₁ : Nat → List A64Run.Val → A64Run.Mem → Prop}
    (hk : headsOk (ctxOf M f u cert) cert.fuel ps 0 = .ok ()) (hlen : ps.length = u.heads.length) (hz : u.size ≤ 256)
    (hG : CalleesIr A N (u.callees.zip cert.gs) C m) (hQ : ∀ r, R r → A.Q (some (U r)) m) (hF : Arrives A.next (ctxOf M f u cert) d rest m J)
    (hJ : ∀ h as mm, h < ps.length → J₁ h as mm → fate C N R J (body ps h) as.length (envOf as) mm) :
    Arrives A.now (ctxOf M f u cert) d rest m J₁ := by
  intro h as mm s ws x hi hs hw hwd hx hmm e he hce fr hfr
  have hlt : h < ps.length := by
    have h1 : (u.heads.map (·.params))[h]? = some ws := hw
    rw [List.getElem?_map, Option.map_eq_some_iff] at h1
    obtain ⟨t, h1, _⟩ := h1
    rw [hlen]
    exact (List.getElem?_eq_some_iff.1 h1).1
  have hb : ps[h]? = some (body ps h) := by
    unfold body
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    rfl
  replace hi := hJ h as mm hlt hi
  have h1 := heads_ok hk h _ hb
  rw [Nat.zero_add] at h1
  unfold headOk at h1
  rw [hs, hw] at h1
  dsimp only at h1
  rw [hx] at h1
  subst hwd
  split at h1
  · rename_i x' I hx' hI
    cases hx'
    cases hsz : Nat.beq (ctxOf M f u cert).size (4 * s.cells.length) <;> rw [hsz] at h1
    · cases h1
    dsimp only [Bool.cond_true] at h1
    have hsz : u.size = 4 * s.cells.length := Nat.eq_of_beq_eq_true hsz
    obtain ⟨V, hVdef⟩ : ∃ V : Env, V = fun i => if i < 64 then cellV e s.cells i else
        last C (body ps h) (as.map A64Run.Val.wd).length (envOf as) mm (i - 64) := ⟨_, rfl⟩
    have hV : ∀ i, V (i + base) = last C (body ps h) (as.map A64Run.Val.wd).length (envOf as) mm i := by
      intro i
      rw [hVdef]
      dsimp only [base]
      rw [ite_eq_right (by omega), Nat.add_sub_cancel]
    have hVa : ∀ i, i < as.length → V (i + base) = envOf as i :=
      fun i hi => (hV i).trans (last_lt C _ _ _ _ i (by rw [List.length_map]; exact hi))
    have hVc : ∀ k v, s.cells[k]? = some (.at v) → e.val v = (T.var .w (0 + k)).den V := by
      intro k v hk
      have hk64 : k < 64 := by
        have := (List.getElem?_eq_some_iff.1 hk).1
        omega
      rw [Nat.zero_add]
      refine (cellV_ok hce hk).symm.trans ?_
      have h2 : V k = cellV e s.cells k := by rw [hVdef]; exact ite_eq_left hk64
      have h3 : (cellV e s.cells k).wd = .w := by unfold cellV; split <;> rfl
      have := rd_wd h2
      rw [h3] at this
      exact this.symm
    have hIOk := locsT_ok (cellsI_ok hVc) hVa hI he
    refine A.block hx hfr ?_
    refine go_ok (show u.size ≤ 2 ^ 32 by omega) hF hG hQ cert.fuel (body ps h) _ (envOf as) e mm h1
      (by rw [show (as.map A64Run.Val.wd).length = as.length from List.length_map _]; exact hi) ?_ ?_ hV
    · refine ⟨fun i s hs => ?_, fun i s hs => ?_, defs_nil, hIOk⟩
      · obtain ⟨_, h2, h3, h4⟩ := parsAt_ok hs
        have := (List.getElem?_eq_some_iff.1 h2).1
        rw [List.length_map] at this
        rw [h3, h4]
        have h5 := hVa i (by omega)
        refine ⟨?_, low0 _⟩
        show rd V s.w (i + base) = _
        cases s.w <;> simp only [rd, h5]
      · obtain ⟨_, h2, h3⟩ := parsAt_ok hs
        exact (List.getElem?_eq_some_iff.1 h2).1
    · refine ⟨hmm, by rw [cellsZ_length]; exact hsz, fun k t hk => ?_⟩
      have := cellsZ_ok hIOk (mm := mm) (j := 0) (fun k c hc => by rw [Nat.zero_add]; exact hce k c hc) k t hk
      rwa [Nat.zero_add] at this
  · cases h1

theorem ends_ok {d : Ir.Dest} {rest : List Ir.Frame} {m : Ir.Mem} {r : BitVec u.sig.ret.bits}
    (hk : headsOk (ctxOf M f u cert) cert.fuel ps 0 = .ok ()) (hlen : ps.length = u.heads.length) (hz : u.size ≤ 256)
    (hG : CalleesIr (Aim.must W M d rest (Ret r m)) False (u.callees.zip cert.gs) C m) (k : Nat) :
    Arrives (Must W M (Back W M rest d (Ret r m))) (ctxOf M f u cert) d rest m (fun h as mm => iter u ps C k h as mm = some r) := by
  induction k with
  | zero => intro h as mm s ws x hi; cases hi
  | succ k ih =>
    exact step_ok (A := Aim.must W M d rest (Ret r m)) (R := (· = r)) hk hlen hz hG (fun _ e => ⟨congrArg _ (congrArg U e), rfl⟩) ih
      fun h as mm _ hi => fate_some _ _ _ _ hi

theorem keeps_ok {d : Ir.Dest} {rest : List Ir.Frame} {m : Ir.Mem}
    (hk : headsOk (ctxOf M f u cert) cert.fuel ps 0 = .ok ()) (hlen : ps.length = u.heads.length) (hz : u.size ≤ 256)
    (hp : ∀ p, p ∈ ps → p.cellFree = true) (hG : ∀ k, CalleesIr (Aim.keeps W M d rest k) True (u.callees.zip cert.gs) C m) (k : Nat) :
    Arrives (Keeps W M k) (ctxOf M f u cert) d rest m (fun h as mm => ∀ n, iter u ps C n h as mm = none) := by
  induction k with
  | zero => exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  | succ k ih =>
    refine step_ok (A := Aim.keeps W M d rest k) (R := fun _ => False) hk hlen hz (hG k) (fun _ e => e) ih fun h as mm hlt hi => ?_
    refine fate_none _ (hp _ ?_) _ _ _ fun n => hi (n + 1)
    unfold body
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    exact List.getElem_mem hlt

theorem vars_ok (as : List A64Run.Val) (l : List A64Run.Val) (j : Nat) (h : ∀ i, l[i]? = as[j + i]?) :
    (varsAt j (l.map A64Run.Val.wd)).map (fun a => a.2.den (envOf as)) = l.map encV := by
  induction l generalizing j with
  | nil => rfl
  | cons a t ih =>
    have h0 := h 0
    simp only [List.map_cons, varsAt, List.cons.injEq]
    refine ⟨rd_wd (env_at (by rw [← Nat.add_zero j, ← h0]; rfl)), ih (j + 1) fun i => ?_⟩
    have := h (i + 1)
    rwa [List.getElem?_cons_succ, show j + (i + 1) = j + 1 + i by omega] at this

theorem varsAt_wd : ∀ (ws : List Width) (j : Nat), (varsAt j ws).map (·.1) = ws
  | [], _ => rfl
  | w :: ws, j => by rw [varsAt, List.map_cons, varsAt_wd ws]

structure Parts (M : Module) (f : FnId) (u : A64Run.Fn) (ps : List Prog) (cert : Cert) : Prop where
  size : u.size ≤ 256
  typed : sigTyped M f u.sig = true
  len : ps.length = u.heads.length
  sig : sigOk (ctxOf M f u cert) u.sig.args = true
  range : outOfRange u.heads.length ps = none
  heads : headsOk (ctxOf M f u cert) cert.fuel ps 0 = .ok ()
  exact : u.sig.exact = true → (∀ c, c ∈ u.callees → c.sig.exact = true) ∧ ∀ p, p ∈ ps → p.cellFree = true

theorem parts (hc : check M f u ps cert = true) : Parts M f u ps cert := by
  unfold check at hc
  split at hc
  · rename_i y hy
    cases y
    unfold run at hy
    dsimp only at hy
    cases h0 : (Nat.beq (u.size % 4) 0 && Nat.ble u.size 256) <;> rw [h0] at hy
    · cases hy
    rw [Bool.and_eq_true] at h0
    cases h1 : sigTyped M f u.sig <;> rw [h1] at hy
    · cases hy
    cases h2 : (Nat.beq ps.length u.heads.length && sigOk (ctxOf M f u cert) u.sig.args) <;> rw [h2] at hy
    · cases hy
    dsimp only [Bool.cond_true] at hy
    split at hy
    · rename_i h3
      rw [Bool.and_eq_true] at h2
      cases h4 : exactOk u ps <;> rw [h4] at hy
      · cases hy
      refine ⟨Nat.le_of_ble_eq_true h0.2, h1, Nat.eq_of_beq_eq_true h2.1, h2.2, h3, hy, fun hx => ?_⟩
      unfold exactOk at h4
      rw [hx, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h4
      exact h4
    · cases hy
  · cases hc

theorem entry_ok (hc : check M f u ps cert = true) {as : List A64Run.Val} (hw : as.map A64Run.Val.wd = u.sig.args) :
    ∃ b, M.block? f 0 = some b ∧ Ir.slotLays M.tab.types b = [] ∧ b.params.length ≤ as.length ∧
      ∀ (P : Ir.State → Prop) (d : Ir.Dest) (rest : List Ir.Frame) (m : Ir.Mem) (J : Nat → List A64Run.Val → A64Run.Mem → Prop),
        Arrives P (ctxOf M f u cert) d rest m J → J 0 as noMem → ∀ fr, At f 0 d 0 (Names.bind b.params (as.map encV) []) fr → P ⟨fr :: rest, m⟩ := by
  have h2 := (parts hc).sig
  unfold sigOk at h2
  split at h2
  · rename_i b ws s hb hws hs0
    simp only [Bool.and_eq_true] at h2
    obtain ⟨h3, h4, h5, h6, h7, h8⟩ := h2
    have hws' : ws = as.map A64Run.Val.wd := by
      rw [hw, ← widthsAre_ok h4, varsAt_wd]
    subst hws'
    have hvars := vars_ok as as 0 fun i => by rw [Nat.zero_add]
    have hlen : b.params.length = as.length := by rw [Nat.eq_of_beq_eq_true h3, ← hw, List.length_map]
    have hs := Nat.eq_of_beq_eq_true h6
    refine ⟨b, hb, List.isEmpty_iff.1 h5, Nat.le_of_eq hlen, fun P d rest m J hA hJ fr hfr => ?_⟩
    refine hA 0 as noMem s _ b hJ hs0 hws rfl (by rw [hs]; exact hb) (noMem_ok _) _ ?_ ?_ fr (by rw [hs]; exact hfr)
    have hI : IOk (envOf as) (Names.bind b.params (as.map encV) []) (bindT b.params ((varsAt 0 (as.map A64Run.Val.wd)).map (·.2)) .nil) := by
      rw [← hvars, show (varsAt 0 (as.map A64Run.Val.wd)).map (fun a => a.2.den (envOf as)) =
        ((varsAt 0 (as.map A64Run.Val.wd)).map (·.2)).map (T.den (envOf as)) by rw [List.map_map]; rfl]
      exact IOk.bind fun _ _ h => by cases h
    · exact arrive_ok hI hvars h7
    · have h9 := arriveC_ok (V := envOf as) (e := Names.bind b.params (as.map encV) []) (I := .nil) (fun _ _ h => by cases h) (mm := noMem) 0
        (fun k t ht => ?_) h8
      · intro k c hk
        have := h9 k c hk
        rwa [Nat.zero_add] at this
      · have h10 := Cells.at_get ht
        rw [List.getElem?_replicate] at h10
        split at h10
        · cases h10
          exact ⟨0#32, zeroU .w, noMem_holds _ _⟩
        · cases h10
  · cases h2

theorem calleesIr_of {d : Ir.Dest} {rest : List Ir.Frame} {A : Aim W M d rest} {N : Prop} {m : Ir.Mem} (hg : IrCallees W M cert.gs u C)
    (hN : N → (∀ g as, Endless W M g as m → A.Lost g as m) ∧ ∀ c, c ∈ u.callees → c.sig.exact = true) :
    CalleesIr A N (u.callees.zip cert.gs) C m := by
  intro g q hq as hwd
  obtain ⟨c, g'⟩ := q
  rw [List.getElem?_zip_eq_some] at hq
  have h := hg g c g' hq.1 hq.2 as m hwd
  refine ⟨fun v hv => h.1 v ?_, fun hn ht hv => (hN hn).1 _ _ (h.2 ((hN hn).2 c (List.mem_of_getElem? hq.1)) ?_)⟩
  · rw [← hv]
    unfold denOf A64Run.calleeDen
    cases c.total <;> rfl
  · have ht : c.total = false := ht
    unfold denOf A64Run.calleeDen
    rw [ht]
    exact hv

theorem check_ends (hc : check M f u ps cert = true) (hg : IrCallees W M cert.gs u C) {as : List A64Run.Val} {r : BitVec u.sig.ret.bits}
    (m : Ir.Mem) (hw : as.map A64Run.Val.wd = u.sig.args) (he : Ends u ps C 0 as noMem r) :
    Spec W M f (as.map encV) m fun v n => v = some (U r) ∧ n = m := by
  obtain ⟨k, hk⟩ := he
  have hp := parts hc
  obtain ⟨b, hb, hs, hl, h⟩ := entry_ok hc hw
  have he := enter_of (as := as.map encV) (m := m) hb hs (by rw [List.length_map]; exact hl)
  refine ⟨he.1, he.2.1, fun c d fr n rest e => ?_⟩
  obtain ⟨rfl, ha⟩ := he.2.2 c d fr n e
  exact h _ d rest n _ (ends_ok hp.heads hp.len hp.size (calleesIr_of hg False.elim) k) hk fr ha

theorem check_endless (hc : check M f u ps cert = true) (hg : IrCallees W M cert.gs u C) {as : List A64Run.Val}
    (m : Ir.Mem) (hw : as.map A64Run.Val.wd = u.sig.args) (hx : u.sig.exact = true) (he : ∀ k, iter u ps C k 0 as noMem = none) :
    Endless W M f (as.map encV) m := by
  have hp := parts hc
  obtain ⟨b, hb, hs, hl, h⟩ := entry_ok hc hw
  have hn := enter_of (as := as.map encV) (m := m) hb hs (by rw [List.length_map]; exact hl)
  refine ⟨hn.1, hn.2.1, fun c d fr n rest e tr t r => ?_⟩
  obtain ⟨rfl, ha⟩ := hn.2.2 c d fr n e
  have hk : ∀ k, Keeps W M k ⟨fr :: rest, n⟩ := fun k =>
    h _ d rest n _ (keeps_ok hp.heads hp.len hp.size (hp.exact hx).2 (fun _ => calleesIr_of hg fun _ => ⟨fun _ _ h => h, (hp.exact hx).1⟩) k) he fr ha
  have h1 := runs_of_keeps r hk
  exact ⟨h1.1, (h1.2 1).1, (h1.2 1).2.1⟩

theorem check_sig (hc : check M f u ps cert = true) : 0 < u.heads.length ∧ paramsAt u 0 = u.sig.args := by
  have h2 := (parts hc).sig
  unfold sigOk at h2
  split at h2
  · rename_i b ws s hb hws hs0
    simp only [Bool.and_eq_true] at h2
    have h3 := widthsAre_ok h2.2.1
    rw [varsAt_wd] at h3
    have h1 : (u.heads.map (·.params))[0]? = some ws := hws
    rw [List.getElem?_map, Option.map_eq_some_iff] at h1
    obtain ⟨t, h1, h4⟩ := h1
    refine ⟨(List.getElem?_eq_some_iff.1 h1).1, ?_⟩
    unfold paramsAt
    rw [h1]
    exact h4.trans h3
  · cases h2

theorem paramsAre_key {B : Ir.Tables} : ∀ {ts : List Ir.Ty} {ws : List Width} {j : Nat}, paramsAre B ts (varsAt j ws) = true →
    ts.map B.types.key = ws.map fun w => (un w).key
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | t :: ts, w :: ws, j, h => by
    simp only [varsAt, paramsAre, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    split at h1
    · rename_i k hk
      rw [List.map_cons, List.map_cons, paramsAre_key h2, K.of_eq hk, K.id_inj h1]
    · cases h1

theorem typed_of {g : Sig} (h : sigTyped M f g = true) : Typed M f g := by
  unfold sigTyped at h
  split at h
  · rename_i x b hx hb
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨x, b, hx, hb, paramsAre_key h1, ?_, eq_of_beq h3⟩
    unfold tyIs kOf at h2
    cases hr : x.head.ret with
    | none => rw [hr] at h2; cases h2
    | some t =>
      rw [hr, Option.bind_some] at h2
      split at h2
      · rename_i k hk
        rw [Option.map_some, K.of_eq hk, K.id_inj h2]
      · cases h2
  · cases h

theorem outOfRange_ok {n : Nat} : ∀ {ps : List Prog}, outOfRange n ps = none → ∀ p, p ∈ ps → ∀ j, j ∈ jumps p → j.1 < n
  | [], _, _, h => by cases h
  | q :: ps, h, p, hp => by
    unfold outOfRange at h
    split at h
    · cases h
    · rename_i h1
      rcases List.mem_cons.1 hp with rfl | hp
      · intro j hj
        have := List.find?_eq_none.1 h1 j hj
        rwa [Bool.not_eq_true, Bool.not_eq_false', Nat.blt_eq] at this
      · exact outOfRange_ok h p hp

theorem some_of_iter {F : Blocks u.sig.ret} (hc : u.check ps = true) (hi : outOfRange u.heads.length ps = none) (he : Eqs u ps C F) :
    ∀ (k h : Nat) (as : List A64Run.Val) (m : A64Run.Mem) (r : BitVec u.sig.ret.bits), h < u.heads.length →
      as.map A64Run.Val.wd = paramsAt u h → iter u ps C k h as m = some r → F h as m = some r := by
  intro k
  induction k with
  | zero => intro h as m r _ _ hr; cases hr
  | succ k ih =>
    intro h as m r hh hw hr
    rw [he h as m hh hw]
    have hr' : (body ps h).run C (iter u ps C k) as.length (envOf as) m = some r := hr
    rcases A64Run.run_shape C (body ps h) as.length (envOf as) m with ⟨x, hx⟩ | ⟨j, as', m', hj, hx⟩
    · rw [hx] at hr' ⊢
      exact hr'
    · rw [hx] at hr' ⊢
      have hlt : j < u.heads.length := by
        have hm : body ps h ∈ ps ∨ body ps h = .ret (.lit 0) := by
          unfold body
          rw [List.getD_eq_getElem?_getD]
          rcases Nat.lt_or_ge h ps.length with h1 | h1
          · rw [List.getElem?_eq_getElem h1]; exact .inl (List.getElem_mem h1)
          · rw [List.getElem?_eq_none h1]; exact .inr rfl
        rcases hm with hm | hm
        · exact outOfRange_ok hi _ hm _ hj
        · rw [hm] at hj; cases hj
      exact ih j as' m' r hlt (A64Run.jumps_ok hc hh hj) hr'

theorem ir_meets {F : Blocks u.sig.ret} (hu : u.check ps = true) (hc : check M f u ps cert = true) (he : Eqs u ps C F) (hl : Least u ps C F)
    (hg : IrCallees W M cert.gs u C) : IrMeets W M f u.sig fun as => F 0 as noMem := by
  intro as m hw
  have h0 := check_sig hc
  have hw' := hw.trans h0.2.symm
  refine ⟨fun r hr => check_ends hc hg m hw (hl 0 as noMem r h0.1 hw' hr), fun hx hn => check_endless hc hg m hw hx fun k => ?_⟩
  cases hk : iter u ps C k 0 as noMem with
  | none => rfl
  | some r =>
    have := some_of_iter hu (parts hc).range he k 0 as noMem r h0.1 hw' hk
    exact absurd (this.symm.trans hn) nofun

theorem same_of {F : Blocks u.sig.ret} {img : A64Run.Mem} {entry : BitVec 64} (hu : u.check ps = true) (hc : check M f u ps cert = true)
    (he : Eqs u ps C F) (hl : Least u ps C F) (hg : IrCallees W M cert.gs u C) (hm : Meets img entry u.sig fun as => F 0 as noMem) :
    Same W M f u ps C img entry fun as => F 0 as noMem := by
  have hp := parts hc
  have h0 := check_sig hc
  exact ⟨typed_of hp.typed,
    fun as r hw => ⟨hl 0 as noMem r h0.1 (hw.trans h0.2.symm), fun ⟨k, hk⟩ => some_of_iter hu hp.range he k 0 as noMem r h0.1 (hw.trans h0.2.symm) hk⟩,
    fun s as hb hw ha => ⟨fun r hr => ⟨(hm s as hb hw ha).1 r hr, fun m => (ir_meets hu hc he hl hg as m hw).1 r hr⟩,
      fun hn hx => ⟨(hm s as hb hw ha).2 hx hn, fun m => (ir_meets hu hc he hl hg as m hw).2 hx hn⟩⟩⟩

def wdsAre : List A64Run.Val → List Width → Bool
  | [], [] => true
  | a :: as, w :: ws => Nat.beq (wid a.wd) (wid w) && wdsAre as ws
  | _, _ => false

theorem wdsAre_ok : ∀ {as : List A64Run.Val} {ws : List Width}, wdsAre as ws = true → as.map A64Run.Val.wd = ws
  | [], [], _ => rfl
  | a :: as, w :: ws, h => by
    unfold wdsAre at h
    rw [Bool.and_eq_true] at h
    rw [List.map_cons, wid_inj h.1, wdsAre_ok h.2]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

end

section
variable {W : World} {M : Module} {f : FnId} {u : A64Run.Fn} {C : Calls} {gs : List FnId}

theorem IrMeets.congr {g : Sig} {d d' : List A64Run.Val → Option (BitVec g.ret.bits)}
    (h : IrMeets W M f g d) (he : A64Run.AllArgs g.args fun as => d as = d' as) : IrMeets W M f g d' :=
  fun as m hw => (he.use hw) ▸ h as m hw

theorem irCallees_nil (h : u.callees = []) : IrCallees W M gs u C := by
  intro g c q hc
  rw [h] at hc
  cases hc

def AllIr (W : World) (M : Module) (C : Calls) : List A64Run.Callee → List FnId → Nat → Prop
  | c :: cs, q :: qs, j => IrMeets W M q c.sig (denOf c C j) ∧ AllIr W M C cs qs (j + 1)
  | _, _, _ => True

theorem irCallees_of (h : AllIr W M C u.callees gs 0) : IrCallees W M gs u C := by
  have key (l : List A64Run.Callee) (qs : List FnId) (j : Nat) (h : AllIr W M C l qs j) (g : Nat) (c : A64Run.Callee) (q : FnId)
      (hc : l[g]? = some c) (hq : qs[g]? = some q) : IrMeets W M q c.sig (denOf c C (j + g)) := by
    induction l generalizing qs j g with
    | nil => cases hc
    | cons a t ih =>
      cases qs with
      | nil => cases hq
      | cons b qs =>
        cases g with
        | zero => cases hc; cases hq; exact h.1
        | succ g => rw [show j + (g + 1) = j + 1 + g by omega]; exact ih qs (j + 1) h.2 g hc hq
  intro g c q hc hq
  have := key u.callees gs 0 h g c q hc hq
  rwa [Nat.zero_add] at this

end

end A64Stave
