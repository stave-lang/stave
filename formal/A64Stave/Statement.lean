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

def MeetsK (fl : Bool) (W : World) (M : Module) (f : FnId) (g : Sig) (den : List A64Run.Val → Option (BitVec g.ret.bits)) : Prop :=
  ∀ as m, as.map A64Run.Val.wd = g.args →
    (∀ r, den as = some r → Spec W M f (encL (argK fl g) as) m (Ret (resK fl g) r m)) ∧
    (g.exact = true → den as = none → Endless W M f (encL (argK fl g) as) m)

theorem encL_false {g : Sig} {as : List A64Run.Val} (hw : as.map A64Run.Val.wd = g.args) : encL (argK false g) as = as.map encV :=
  encL_bits (by rw [← hw, List.length_map])

theorem meetsK_false {W : World} {M : Module} {f : FnId} {g : Sig} {den : List A64Run.Val → Option (BitVec g.ret.bits)} :
    MeetsK false W M f g den ↔ IrMeets W M f g den := by
  constructor <;> intro h as m hw <;> have h1 := h as m hw
  · rw [encL_false hw] at h1; exact h1
  · rw [encL_false hw]; exact h1

noncomputable abbrev denOf (c : A64Run.Callee) (C : Calls) (g : Nat) (as : List A64Run.Val) : Option (BitVec c.sig.ret.bits) :=
  A64Run.calleeDen C g c.sig.ret c.total as

def IrCallees (W : World) (M : Module) (gs : List FnId) (u : A64Run.Fn) (C : Calls) : Prop :=
  ∀ (g : Nat) (c : A64Run.Callee) (q : FnId), u.callees[g]? = some c → gs[g]? = some q → IrMeets W M q c.sig (denOf c C g)

def CalleesK (fl : Bool) (W : World) (M : Module) (gs : List FnId) (u : A64Run.Fn) (C : Calls) : Prop :=
  ∀ (g : Nat) (c : A64Run.Callee) (q : FnId), u.callees[g]? = some c → gs[g]? = some q → MeetsK fl W M q c.sig (denOf c C g)

def FltOk (fl : Bool) (W : World) (M : Module) (C : Calls) : Prop :=
  fl = true → FloatsOk M.tab.types W.toFixed ∧ ∀ w g as, A64Run.fbase ≤ g → C.t w g as = irFop W.toFixed w g as

def TypedK (fl : Bool) (M : Module) (f : FnId) (g : Sig) : Prop :=
  ∃ x b, M.fn? f = some x ∧ M.block? f 0 = some b ∧ x.head.params.map M.tab.types.key = List.zipWith clsKey (argK fl g) g.args ∧
    x.head.ret.map M.tab.types.key = some (clsKey (resK fl g) g.ret) ∧ b.params.map (·.2) = x.head.params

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

theorem slC_rd (V : VE) (q : Cls) (w : Width) (n : Nat) : (slC q w n).den V = rd V.env w (n + base) := by
  cases q with
  | bits => cases w <;> rfl
  | dbl => cases w with
    | w => rfl
    | x => exact congrArg U (unF_F64 _)

theorem parsAt_ok {q : Nat → Cls} {z : Nat → Nat} : ∀ {ws : List Width} {j i : Nat} {s : Slot}, MEnv.get (parsAt q z j ws) i = some s →
    j ≤ i ∧ ws[i - j]? = some s.w ∧ s.t = slC (q i) s.w i ∧ s.z = z i
  | [], _, _, _, h => by cases h
  | w :: ws, j, i, s, h => by
    unfold parsAt at h
    by_cases hj : j = i
    · subst hj
      rw [MEnv.get_self (parsAt q z (j + 1) ws) ⟨j, w, slC (q j) w j, z j⟩] at h
      cases h
      exact ⟨Nat.le_refl _, by simp, rfl, rfl⟩
    · rw [MEnv.get_ne (parsAt q z (j + 1) ws) ⟨j, w, slC (q j) w j, z j⟩ hj] at h
      obtain ⟨h1, h2, h3⟩ := parsAt_ok h
      exact ⟨by omega, by rw [show i - j = i - (j + 1) + 1 by omega]; exact h2, h3⟩

theorem env_at {as : List A64Run.Val} {j : Nat} {a : A64Run.Val} (h : as[j]? = some a) : envOf as j = a := by
  simp [envOf, List.getD_eq_getElem?_getD, h]

theorem rd_at {as : List A64Run.Val} {j : Nat} {w : Width} (h : (as.map A64Run.Val.wd)[j]? = some w) :
    ∃ a, as[j]? = some a ∧ rd (envOf as) w j = encV a := by
  rw [List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨a, h1, rfl⟩ := h
  exact ⟨a, h1, rd_wd (env_at h1)⟩

theorem IOk.know {V : VE} {e : Names} {I : IEnv} (hI : IOk V e I) {v : Vid} {t : T} (h : e.val v = t.den V) : IOk V e (I.put v (some t)) := by
  intro v' t' hv
  by_cases hb : v = v'
  · subst hb
    rw [IEnv.get_self] at hv
    cases hv
    exact h
  · rw [IEnv.get_ne _ _ hb] at hv
    exact hI v' t' hv

theorem locsT_ok {V : VE} {e : Names} {as : List A64Run.Val} {I₀ : IEnv} (h₀ : IOk V e I₀) (hV : ∀ i, i < as.length → V (i + base) = envOf as i) :
    ∀ {l : List (Vid × Loc)} {I : IEnv}, locsT (as.map A64Run.Val.wd) I₀ l = some I → LocsOk e as l → IOk V e I
  | [], I, h, _ => by cases h; exact h₀
  | (v, x) :: l, I, h, hl => by
    simp only [locsT, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨t, h1, I, h2, rfl⟩ := h
    refine (locsT_ok h₀ hV h2 fun a b hm => hl a b (List.mem_cons_of_mem _ hm)).know ?_
    have h3 := hl v x List.mem_cons_self
    cases x with
    | same u => exact h3.trans (h₀ u t h1)
    | lit k z => cases h1; exact h3.trans (lit_den k z).symm
    | dbl j =>
      simp only [locT, Option.map_eq_some_iff] at h1
      obtain ⟨w, h4, rfl⟩ := h1
      obtain ⟨a, h5, h6⟩ := h3
      refine h6.trans ?_
      show F64 a.at64 = F64 (V (j + base)).at64
      rw [hV j (List.getElem?_eq_some_iff.1 h5).1, env_at h5]
    | par j =>
      simp only [locT, Option.map_eq_some_iff] at h1
      obtain ⟨w, h4, rfl⟩ := h1
      obtain ⟨a, h5, h6⟩ := h3
      obtain ⟨b, h7, h8⟩ := rd_at h4
      cases h5.symm.trans h7
      have hj : j < as.length := (List.getElem?_eq_some_iff.1 h5).1
      have h9 : rd V.env w (j + base) = rd (envOf as) w j := by
        have := hV j hj
        cases w <;> simp only [rd, this]
      exact h6.trans (h8.symm.trans h9.symm)

def cellV (e : Names) (cs : List Cl) (k : Nat) : A64Run.Val :=
  match cs[k]? with
  | some (.at v) => .w (BitVec.ofInt 32 (e.val v).toInt)
  | some (.lo v) => .x (unF (e.val v))
  | _ => .w 0#32

def CellV (V : VE) (e : Names) (k : Nat) : Cl → Prop
  | .at v => e.val v = (T.var .w k).den V
  | .lo v => e.val v = (T.dbl k).den V
  | _ => True

theorem cellV_ok {V : VE} {e : Names} {mm : A64Run.Mem} {cs : List Cl} (h : CellsAt e mm cs) {k : Nat} {c : Cl} (hk : cs[k]? = some c)
    (hV : V k = cellV e cs k) : CellV V e k c := by
  have h1 := h k _ hk
  unfold cellV at hV
  rw [hk] at hV
  cases c with
  | «at» v =>
    obtain ⟨y, h1, _⟩ := h1
    show e.val v = rd V.env .w k
    rw [rd_mk (w := .w) (v := BitVec.ofInt 32 (e.val v).toInt) hV, h1]
    exact congrArg U (ofInt_toNat y).symm
  | lo v =>
    obtain ⟨y, h1, _⟩ := h1
    have hV : V k = .x (unF (e.val v)) := hV
    show e.val v = F64 (V k).at64
    rw [hV]
    show e.val v = F64 (unF (e.val v))
    rw [h1, unF_F64]
  | lit n => trivial
  | off => trivial
  | hi v => trivial

theorem cellsI_ok {V : VE} {e : Names} : ∀ {cs : List Cl} {j : Nat}, (∀ k c, cs[k]? = some c → CellV V e (j + k) c) →
    IOk V e (cellsI j cs)
  | [], _, _ => fun _ _ h => by cases h
  | c :: cs, j, h => by
    have h1 : IOk V e (cellsI (j + 1) cs) := cellsI_ok fun k v hk => by
      rw [show j + 1 + k = j + (k + 1) by omega]
      exact h (k + 1) v hk
    cases c with
    | «at» v => exact h1.know (h 0 _ rfl)
    | lo v => exact h1.know (h 0 _ rfl)
    | hi v => exact h1
    | lit n => exact h1
    | off => exact h1

theorem cellsZ_length (I : IEnv) : ∀ cs : List Cl, (cellsZ I cs).length = cs.length
  | [] => rfl
  | c :: cs => by cases c <;> exact congrArg (· + 1) (cellsZ_length I cs)

theorem cellsZ_ok {V : VE} {e : Names} {I : IEnv} (hI : IOk V e I) {mm : A64Run.Mem} : ∀ {cs : List Cl} {j : Nat},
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
      | lo v =>
        obtain ⟨y, h1, h2⟩ := h0
        obtain ⟨u, h3, rfl⟩ := Option.map_eq_some_iff.1 (show (IEnv.get I v).map loR = some t from hk)
        exact ⟨_, (halfR_ok ((hI v u h3).symm.trans h1)).1, h2⟩
      | hi v =>
        obtain ⟨y, h1, h2⟩ := h0
        obtain ⟨u, h3, rfl⟩ := Option.map_eq_some_iff.1 (show (IEnv.get I v).map hiR = some t from hk)
        exact ⟨_, (halfR_ok ((hI v u h3).symm.trans h1)).2, h2⟩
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
variable {fl : Bool} {W : World} {M : Module} {f : FnId} {u : A64Run.Fn} {ps : List Prog} {C : Calls} {cert : Cert}

theorem step_ok {d : Ir.Dest} {rest : List Ir.Frame} {m : Ir.Mem} {A : Aim W M d rest} {N : Prop} {R : BitVec u.sig.ret.bits → Prop}
    {J J₁ : Nat → List A64Run.Val → A64Run.Mem → Prop}
    (hfl : FltOk fl W M C)
    (hk : headsOk (ctxOf fl M f u cert) cert.fuel ps 0 = .ok ()) (hlen : ps.length = u.heads.length) (hz : u.size ≤ 256)
    (hG : CalleesIr A N fl (u.callees.zip cert.gs) C m) (hQ : ∀ r, R r → A.Q (some (outC (resK fl u.sig) u.sig.ret r)) m) (hF : Arrives A.next (ctxOf fl M f u cert) d rest m J)
    (hJ : ∀ h as mm, h < ps.length → J₁ h as mm → fate C N R J (body ps h) as.length (envOf as) mm) :
    Arrives A.now (ctxOf fl M f u cert) d rest m J₁ := by
  intro h as mm s ws x hi hs hw hwd hx hmm e he hce hzs fr hfr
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
    cases hsz : Nat.beq (ctxOf fl M f u cert).size (4 * s.cells.length) <;> rw [hsz] at h1
    · cases h1
    dsimp only [Bool.cond_true] at h1
    have hsz : u.size = 4 * s.cells.length := Nat.eq_of_beq_eq_true hsz
    obtain ⟨V, hVdef⟩ : ∃ V : VE, V = ⟨fun i => if i < 64 then cellV e s.cells i else
        last C (body ps h) (as.map A64Run.Val.wd).length (envOf as) mm (i - 64), W.toFixed⟩ := ⟨_, rfl⟩
    have hE : V.F = W.toFixed := by rw [hVdef]
    have hV : ∀ i, V (i + base) = last C (body ps h) (as.map A64Run.Val.wd).length (envOf as) mm i := by
      intro i
      rw [hVdef]
      dsimp only [base]
      rw [ite_eq_right (by omega), Nat.add_sub_cancel]
    have hVa : ∀ i, i < as.length → V (i + base) = envOf as i :=
      fun i hi => (hV i).trans (last_lt C _ _ _ _ i (by rw [List.length_map]; exact hi))
    have hVc : ∀ k c, s.cells[k]? = some c → CellV V e (0 + k) c := by
      intro k c hk
      have hk64 : k < 64 := by
        have := (List.getElem?_eq_some_iff.1 hk).1
        omega
      rw [Nat.zero_add]
      exact cellV_ok hce hk (by rw [hVdef]; exact ite_eq_left hk64)
    have hIOk := locsT_ok (cellsI_ok hVc) hVa hI he
    refine A.block hx hfr ?_
    refine go_ok hE (fun h => by rw [hE]; exact (hfl h).1) (fun h => (hfl h).2)
      (fun h => ⟨resK_x h, by
        cases fl with
        | false => exact absurd (show resK false u.sig = .dbl from h) nofun
        | true => rfl⟩) (show u.size ≤ 2 ^ 32 by omega) hF hG hQ cert.fuel (body ps h) _ (envOf as) e mm h1
      (by rw [show (as.map A64Run.Val.wd).length = as.length from List.length_map _]; exact hi) ?_ ?_ hV
    · refine ⟨fun i s hs => ?_, fun i s hs => ?_, defs_nil, hIOk⟩
      · obtain ⟨_, h2, h3, h4⟩ := parsAt_ok hs
        have := (List.getElem?_eq_some_iff.1 h2).1
        rw [List.length_map] at this
        rw [h3, h4]
        have h5 := hVa i (by omega)
        refine ⟨(slC_rd V _ s.w i).trans ?_, hzs i (by omega)⟩
        cases s.w <;> simp only [rd] <;> rw [show V.env (i + base) = _ from h5]
      · obtain ⟨_, h2, h3⟩ := parsAt_ok hs
        exact (List.getElem?_eq_some_iff.1 h2).1
    · refine ⟨hmm, by rw [cellsZ_length]; exact hsz, fun k t hk => ?_⟩
      have := cellsZ_ok hIOk (mm := mm) (j := 0) (fun k c hc => by rw [Nat.zero_add]; exact hce k c hc) k t hk
      rwa [Nat.zero_add] at this
  · cases h1

theorem ends_ok {d : Ir.Dest} {rest : List Ir.Frame} {m : Ir.Mem} {r : BitVec u.sig.ret.bits} (hfl : FltOk fl W M C)
    (hk : headsOk (ctxOf fl M f u cert) cert.fuel ps 0 = .ok ()) (hlen : ps.length = u.heads.length) (hz : u.size ≤ 256)
    (hG : CalleesIr (Aim.must W M d rest (Ret (resK fl u.sig) r m)) False fl (u.callees.zip cert.gs) C m) (k : Nat) :
    Arrives (Must W M (Back W M rest d (Ret (resK fl u.sig) r m))) (ctxOf fl M f u cert) d rest m (fun h as mm => iter u ps C k h as mm = some r) := by
  induction k with
  | zero => intro h as mm s ws x hi; cases hi
  | succ k ih =>
    exact step_ok (A := Aim.must W M d rest (Ret (resK fl u.sig) r m)) (R := (· = r)) hfl hk hlen hz hG (fun _ e => ⟨by rw [e], rfl⟩) ih
      fun h as mm _ hi => fate_some _ _ _ _ hi

theorem keeps_ok {d : Ir.Dest} {rest : List Ir.Frame} {m : Ir.Mem} (hfl : FltOk fl W M C)
    (hk : headsOk (ctxOf fl M f u cert) cert.fuel ps 0 = .ok ()) (hlen : ps.length = u.heads.length) (hz : u.size ≤ 256)
    (hp : ∀ p, p ∈ ps → p.cellFree = true) (hG : ∀ k, CalleesIr (Aim.keeps W M d rest k) True fl (u.callees.zip cert.gs) C m) (k : Nat) :
    Arrives (Keeps W M k) (ctxOf fl M f u cert) d rest m (fun h as mm => ∀ n, iter u ps C n h as mm = none) := by
  induction k with
  | zero => exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  | succ k ih =>
    refine step_ok (A := Aim.keeps W M d rest k) (R := fun _ => False) hfl hk hlen hz (hG k) (fun _ e => e) ih fun h as mm hlt hi => ?_
    refine fate_none _ (hp _ ?_) _ _ _ fun n => hi (n + 1)
    unfold body
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    exact List.getElem_mem hlt

theorem vars_ok {X : Ir.Fixed} {B : Ir.Tables} (as : List A64Run.Val) : ∀ (l : List A64Run.Val) (qs : List Cls) (ts : List Ir.Ty) (j : Nat),
    (∀ i, l[i]? = as[j + i]?) → paramsC B ts qs (l.map A64Run.Val.wd) = true →
    (varsIn j qs (l.map A64Run.Val.wd)).map (fun a => a.2.den ⟨envOf as, X⟩) = l.map encV ∧
      (varsOut j qs (l.map A64Run.Val.wd)).map (T.den ⟨envOf as, X⟩) = encL qs l
  | [], [], [], _, _, _ => ⟨rfl, rfl⟩
  | a :: l, q :: qs, t :: ts, j, h, hp => by
    rw [List.map_cons, paramsC, Bool.and_eq_true] at hp
    have h1 := vars_ok (X := X) (B := B) as l qs ts (j + 1) (fun i => by
      have := h (i + 1)
      rwa [List.getElem?_cons_succ, show j + (i + 1) = j + 1 + i by omega] at this) hp.2
    have h0 : envOf as j = a := env_at (by have := h 0; rw [Nat.add_zero] at this; rw [← this]; rfl)
    have hq := (keyIs_un hp.1).2
    show (inT q a.wd j).den ⟨envOf as, X⟩ :: _ = encV a :: _ ∧ (outT q a.wd j).den ⟨envOf as, X⟩ :: _ = encC q a :: encL qs l
    rw [h1.1, h1.2]
    cases q with
    | bits => exact ⟨congrArg (· :: _) (rd_wd h0), congrArg (· :: _) (rd_wd h0)⟩
    | dbl =>
      rw [hq rfl]
      refine ⟨congrArg (· :: _) ?_, congrArg (· :: _) ?_⟩
      · show U (unF (F64 (envOf as j).at64)) = _
        rw [unF_F64, h0, encV_64]
      · show F64 (envOf as j).at64 = F64 a.at64
        rw [h0]
  | [], _ :: _, _, _, _, hp => by cases ‹List Ir.Ty› <;> cases hp
  | [], [], _ :: _, _, _, hp => by cases hp
  | _ :: _, [], ts, _, _, hp => by cases ts <;> cases hp
  | _ :: _, _ :: _, [], _, _, hp => by cases hp

theorem varsAt_wd : ∀ (ws : List Width) (j : Nat), (varsAt j ws).map (·.1) = ws
  | [], _ => rfl
  | w :: ws, j => by rw [varsAt, List.map_cons, varsAt_wd ws]

structure Parts (fl : Bool) (M : Module) (f : FnId) (u : A64Run.Fn) (ps : List Prog) (cert : Cert) : Prop where
  size : u.size ≤ 256
  typed : sigTyped fl M f u.sig = true
  len : ps.length = u.heads.length
  sig : sigOk (ctxOf fl M f u cert) (argK fl u.sig) u.sig.args = true
  range : outOfRange u.heads.length ps = none
  heads : headsOk (ctxOf fl M f u cert) cert.fuel ps 0 = .ok ()
  exact : u.sig.exact = true → (∀ c, c ∈ u.callees → c.sig.exact = true) ∧ ∀ p, p ∈ ps → p.cellFree = true

def frameOk (fl : Bool) (M : Module) (f : FnId) (u : A64Run.Fn) (ps : List Prog) (cert : Cert) : Bool :=
  (Nat.beq (u.size % 4) 0 && Nat.ble u.size 256) && (sigTyped fl M f u.sig &&
    ((Nat.beq ps.length u.heads.length && sigOk (ctxOf fl M f u cert) (argK fl u.sig) u.sig.args) &&
      ((outOfRange u.heads.length ps).isNone && exactOk u ps)))

def siteOk (c : Ctx) (fuel : Nat) (p : Prog) (h : Nat) : Bool :=
  match headOk c fuel p h with
  | .ok _ => true
  | .error _ => false

def SiteAt (fl : Bool) (M : Module) (f : FnId) (u : A64Run.Fn) (ps : List Prog) (cert : Cert) (h : Nat) : Prop :=
  siteOk (ctxOf fl M f u cert) cert.fuel (body ps h) h = true

theorem headsOk_of {c : Ctx} {fuel : Nat} : ∀ (ps : List Prog) (k : Nat), (∀ i p, ps[i]? = some p → siteOk c fuel p (k + i) = true) →
    headsOk c fuel ps k = .ok ()
  | [], _, _ => rfl
  | p :: ps, k, h => by
    have h1 := h 0 p rfl
    unfold siteOk at h1
    unfold headsOk
    split at h1
    · rename_i e
      rw [Nat.add_zero] at e
      rw [e]
      exact headsOk_of ps (k + 1) fun i q hi => by
        have h2 := h (i + 1) q hi
        rwa [show k + (i + 1) = k + 1 + i by omega] at h2
    · cases h1

theorem accepted_of (h0 : frameOk fl M f u ps cert = true) (h : A64Run.AllIn (SiteAt fl M f u ps cert) (List.range u.heads.length)) :
    checkK fl M f u ps cert = true := by
  unfold frameOk at h0
  obtain ⟨h1, h0⟩ := Bool.and_eq_true_iff.1 h0
  obtain ⟨h2, h0⟩ := Bool.and_eq_true_iff.1 h0
  obtain ⟨h3, h0⟩ := Bool.and_eq_true_iff.1 h0
  obtain ⟨h4, h5⟩ := Bool.and_eq_true_iff.1 h0
  have hn : outOfRange u.heads.length ps = none := Option.isNone_iff_eq_none.1 h4
  have hl : ps.length = u.heads.length := Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.1 h3).1
  have hh : headsOk (ctxOf fl M f u cert) cert.fuel ps 0 = .ok () := headsOk_of ps 0 fun i p hi => by
    have hlt := (List.getElem?_eq_some_iff.1 hi).1
    have h6 : siteOk (ctxOf fl M f u cert) cert.fuel (body ps i) i = true := h.use (List.mem_range.2 (hl ▸ hlt))
    unfold body at h6
    rw [List.getD_eq_getElem?_getD, hi] at h6
    rw [Nat.zero_add]
    exact h6
  unfold checkK runK
  dsimp only
  rw [h1, h2, h3, h5, hn, hh]
  rfl

theorem parts (hc : checkK fl M f u ps cert = true) : Parts fl M f u ps cert := by
  unfold checkK at hc
  split at hc
  · rename_i y hy
    cases y
    unfold runK at hy
    dsimp only at hy
    cases h0 : (Nat.beq (u.size % 4) 0 && Nat.ble u.size 256) <;> rw [h0] at hy
    · cases hy
    rw [Bool.and_eq_true] at h0
    cases h1 : sigTyped fl M f u.sig <;> rw [h1] at hy
    · cases hy
    cases h2 : (Nat.beq ps.length u.heads.length && sigOk (ctxOf fl M f u cert) (argK fl u.sig) u.sig.args) <;> rw [h2] at hy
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

theorem encL_length {qs : List Cls} {as : List A64Run.Val} (h : qs.length = as.length) : (encL qs as).length = as.length := by
  unfold encL
  rw [List.length_zipWith, h, Nat.min_self]

theorem argK_as {as : List A64Run.Val} (hw : as.map A64Run.Val.wd = u.sig.args) : (argK fl u.sig).length = as.length := by
  rw [argK_len, ← hw, List.length_map]

theorem entry_ok (hfl : FltOk fl W M C) (hc : checkK fl M f u ps cert = true) {as : List A64Run.Val} (hw : as.map A64Run.Val.wd = u.sig.args) :
    ∃ b, M.block? f 0 = some b ∧ Ir.slotLays M.tab.types b = [] ∧ b.params.length ≤ as.length ∧
      ∀ (P : Ir.State → Prop) (d : Ir.Dest) (rest : List Ir.Frame) (m : Ir.Mem) (J : Nat → List A64Run.Val → A64Run.Mem → Prop),
        Arrives P (ctxOf fl M f u cert) d rest m J → J 0 as noMem → ∀ fr, At f 0 d 0 (Names.bind b.params (encL (argK fl u.sig) as) []) fr →
          P ⟨fr :: rest, m⟩ := by
  have ht := (parts hc).typed
  have h2 := (parts hc).sig
  unfold sigOk at h2
  split at h2
  · rename_i b ws s hb hws hs0
    simp only [Bool.and_eq_true] at h2
    obtain ⟨h3, h4, h5, h6, h7, h8, h8z⟩ := h2
    have hws' : ws = as.map A64Run.Val.wd := by
      rw [hw, ← widthsAre_ok h4, varsAt_wd]
    subst hws'
    obtain ⟨ts, ht⟩ : ∃ ts, paramsC M.tab ts (argK fl u.sig) (as.map A64Run.Val.wd) = true := by
      unfold sigTyped at ht
      split at ht
      · rw [Bool.and_eq_true] at ht
        rw [hw]
        exact ⟨_, ht.1⟩
      · cases ht
    obtain ⟨hvars, houts⟩ := vars_ok (X := W.toFixed) as as (argK fl u.sig) ts 0 (fun i => by rw [Nat.zero_add]) ht
    have hlen : b.params.length = as.length := by rw [Nat.eq_of_beq_eq_true h3, ← hw, List.length_map]
    have hs := Nat.eq_of_beq_eq_true h6
    refine ⟨b, hb, List.isEmpty_iff.1 h5, Nat.le_of_eq hlen, fun P d rest m J hA hJ fr hfr => ?_⟩
    refine hA 0 as noMem s _ b hJ hs0 hws rfl (by rw [hs]; exact hb) (noMem_ok _) _ ?_ ?_ (by rw [List.isEmpty_iff.1 h8z]; exact fun _ _ => low0 _) fr (by rw [hs]; exact hfr)
    have hI : IOk ⟨envOf as, W.toFixed⟩ (Names.bind b.params (encL (argK fl u.sig) as) [])
        (bindT b.params (varsOut 0 (argK fl u.sig) (as.map A64Run.Val.wd)) .nil) := by
      rw [← houts]
      exact IOk.bind fun _ _ h => by cases h
    · exact arrive_ok (V := ⟨envOf as, W.toFixed⟩) (fun h => (hfl h).1) defs_nil hI hvars h7
    · have h9 := arriveC_ok (V := ⟨envOf as, W.toFixed⟩) (e := Names.bind b.params (encL (argK fl u.sig) as) []) (I := .nil) defs_nil (fun _ _ h => by cases h) (mm := noMem) 0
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

theorem calleesIr_of {d : Ir.Dest} {rest : List Ir.Frame} {A : Aim W M d rest} {N : Prop} {m : Ir.Mem} (hg : CalleesK fl W M cert.gs u C)
    (hN : N → (∀ g as, Endless W M g as m → A.Lost g as m) ∧ ∀ c, c ∈ u.callees → c.sig.exact = true) :
    CalleesIr A N fl (u.callees.zip cert.gs) C m := by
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

theorem check_ends (hfl : FltOk fl W M C) (hc : checkK fl M f u ps cert = true) (hg : CalleesK fl W M cert.gs u C) {as : List A64Run.Val} {r : BitVec u.sig.ret.bits}
    (m : Ir.Mem) (hw : as.map A64Run.Val.wd = u.sig.args) (he : Ends u ps C 0 as noMem r) :
    Spec W M f (encL (argK fl u.sig) as) m (Ret (resK fl u.sig) r m) := by
  obtain ⟨k, hk⟩ := he
  have hp := parts hc
  obtain ⟨b, hb, hs, hl, h⟩ := entry_ok hfl hc hw
  have he := enter_of (as := encL (argK fl u.sig) as) (m := m) hb hs (by rw [encL_length (argK_as hw)]; exact hl)
  refine ⟨he.1, he.2.1, fun c d fr n rest e => ?_⟩
  obtain ⟨rfl, ha⟩ := he.2.2 c d fr n e
  exact h _ d rest n _ (ends_ok hfl hp.heads hp.len hp.size (calleesIr_of hg False.elim) k) hk fr ha

theorem check_endless (hfl : FltOk fl W M C) (hc : checkK fl M f u ps cert = true) (hg : CalleesK fl W M cert.gs u C) {as : List A64Run.Val}
    (m : Ir.Mem) (hw : as.map A64Run.Val.wd = u.sig.args) (hx : u.sig.exact = true) (he : ∀ k, iter u ps C k 0 as noMem = none) :
    Endless W M f (encL (argK fl u.sig) as) m := by
  have hp := parts hc
  obtain ⟨b, hb, hs, hl, h⟩ := entry_ok hfl hc hw
  have hn := enter_of (as := encL (argK fl u.sig) as) (m := m) hb hs (by rw [encL_length (argK_as hw)]; exact hl)
  refine ⟨hn.1, hn.2.1, fun c d fr n rest e tr t r => ?_⟩
  obtain ⟨rfl, ha⟩ := hn.2.2 c d fr n e
  have hk : ∀ k, Keeps W M k ⟨fr :: rest, n⟩ := fun k =>
    h _ d rest n _ (keeps_ok hfl hp.heads hp.len hp.size (hp.exact hx).2 (fun _ => calleesIr_of hg fun _ => ⟨fun _ _ h => h, (hp.exact hx).1⟩) k) he fr ha
  have h1 := runs_of_keeps r hk
  exact ⟨h1.1, (h1.2 1).1, (h1.2 1).2.1⟩

theorem check_sig (hc : checkK fl M f u ps cert = true) : 0 < u.heads.length ∧ paramsAt u 0 = u.sig.args := by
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

theorem paramsC_key {B : Ir.Tables} : ∀ {ts : List Ir.Ty} {qs : List Cls} {ws : List Width}, paramsC B ts qs ws = true →
    ts.map B.types.key = List.zipWith clsKey qs ws
  | [], [], [], _ => rfl
  | t :: ts, q :: qs, w :: ws, h => by
    rw [paramsC, Bool.and_eq_true] at h
    rw [List.map_cons, List.zipWith_cons_cons, paramsC_key h.2, (keyIs_un h.1).1]
  | [], [], _ :: _, h => by cases h
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | _ :: _, _ :: _, [], h => by cases h

theorem typed_false {g : Sig} (h : TypedK false M f g) : Typed M f g := by
  obtain ⟨x, b, h1, h2, h3, h4, h5⟩ := h
  refine ⟨x, b, h1, h2, h3.trans ?_, h4, h5⟩
  show List.zipWith clsKey (g.args.map fun _ => .bits) g.args = _
  induction g.args with
  | nil => rfl
  | cons w ws ih => exact congrArg (_ :: ·) ih

theorem typed_of {g : Sig} (h : sigTyped fl M f g = true) : TypedK fl M f g := by
  unfold sigTyped at h
  split at h
  · rename_i x b hx hb
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨x, b, hx, hb, paramsC_key h1, ?_, eq_of_beq h3⟩
    cases hr : x.head.ret with
    | none => rw [hr] at h2; cases h2
    | some t =>
      rw [hr] at h2
      rw [Option.map_some, (keyIs_un h2).1]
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

theorem meetsK_of {den : List A64Run.Val → Option (BitVec u.sig.ret.bits)} (hfl : FltOk fl W M C) (hc : checkK fl M f u ps cert = true)
    (hg : CalleesK fl W M cert.gs u C) (hd : ∀ as, as.map A64Run.Val.wd = u.sig.args → ∀ r, den as = some r ↔ Ends u ps C 0 as noMem r) :
    MeetsK fl W M f u.sig den := by
  intro as m hw
  refine ⟨fun r hr => check_ends hfl hc hg m hw ((hd as hw r).1 hr), fun hx hn => check_endless hfl hc hg m hw hx fun k => ?_⟩
  cases hk : iter u ps C k 0 as noMem with
  | none => rfl
  | some r => exact absurd (((hd as hw r).2 ⟨k, hk⟩).symm.trans hn) nofun

theorem ends_iff {F : Blocks u.sig.ret} (hu : u.check ps = true) (hc : checkK fl M f u ps cert = true) (he : Eqs u ps C F) (hl : Least u ps C F)
    (as : List A64Run.Val) (hw : as.map A64Run.Val.wd = u.sig.args) (r : BitVec u.sig.ret.bits) : F 0 as noMem = some r ↔ Ends u ps C 0 as noMem r := by
  have h0 := check_sig hc
  have hw' := hw.trans h0.2.symm
  exact ⟨hl 0 as noMem r h0.1 hw', fun ⟨k, hk⟩ => some_of_iter hu (parts hc).range he k 0 as noMem r h0.1 hw' hk⟩

theorem ir_meets {F : Blocks u.sig.ret} (hu : u.check ps = true) (hc : check M f u ps cert = true) (he : Eqs u ps C F) (hl : Least u ps C F)
    (hg : IrCallees W M cert.gs u C) : IrMeets W M f u.sig fun as => F 0 as noMem :=
  meetsK_false.1 (meetsK_of nofun hc (fun g c q h1 h2 => meetsK_false.2 (hg g c q h1 h2)) (ends_iff hu hc he hl))

theorem same_of {F : Blocks u.sig.ret} {img : A64Run.Mem} {entry : BitVec 64} (hu : u.check ps = true) (hc : check M f u ps cert = true)
    (he : Eqs u ps C F) (hl : Least u ps C F) (hg : IrCallees W M cert.gs u C) (hm : Meets img entry u.sig fun as => F 0 as noMem) :
    Same W M f u ps C img entry fun as => F 0 as noMem := by
  have hp := parts hc
  exact ⟨typed_false (typed_of hp.typed), fun as r hw => ends_iff hu hc he hl as hw r,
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
