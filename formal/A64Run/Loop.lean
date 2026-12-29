import A64Run.Sound

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

def iter (u : Fn) (ps : List Prog) (C : Calls) : Nat → Blocks u.sig.ret
  | 0 => fun _ _ _ => none
  | k + 1 => fun h as m => (body ps h).run C (iter u ps C k) as.length (envOf as) m

def Eqs (u : Fn) (ps : List Prog) (C : Calls) (F : Blocks u.sig.ret) : Prop :=
  ∀ h as m, h < u.heads.length → as.map Val.wd = paramsAt u h → F h as m = (body ps h).run C F as.length (envOf as) m

def Ends (u : Fn) (ps : List Prog) (C : Calls) (h : Nat) (as : List Val) (m : Mem) (r : BitVec u.sig.ret.bits) : Prop :=
  ∃ k, iter u ps C k h as m = some r

def Least (u : Fn) (ps : List Prog) (C : Calls) (F : Blocks u.sig.ret) : Prop :=
  ∀ h as m r, h < u.heads.length → as.map Val.wd = paramsAt u h → F h as m = some r → Ends u ps C h as m r

def CalleesOk (img : Mem) (callee : Nat → BitVec 64) (u : Fn) (C : Calls) : Prop :=
  ∀ g c, u.callees[g]? = some c →
    Meets img (callee g) c.sig (if c.total then fun as => some (C.t c.sig.ret g as) else C.p c.sig.ret g)

theorem shape_ok {u : Fn} (h : u.shapeOk = true) :
    u.heads[0]? = some ⟨0, u.sig.args, entrySt u.sig⟩ ∧ u.sig.args.length ≤ 16 ∧ u.sig.depth % 16 = 0 ∧
      u.sig.depth < 2 ^ 32 ∧ u.lo + u.size ≤ u.sig.depth ∧ 4 * u.code.length < 2 ^ 32 ∧
      (u.sig.exact = true → u.size = 0) ∧
      ∀ (h : Nat) (t : Head), u.heads[h]? = some t → t.st.fl = .junk ∧ t.st.n = t.params.length := by
  simp only [Fn.shapeOk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, fun hx => ?_, fun h t ht => h8 t (List.mem_of_getElem? ht)⟩
  rcases h7 with h7 | h7
  · rw [hx] at h7; cases h7
  · exact h7

theorem check_ok {u : Fn} {ps : List Prog} (h : u.check ps = true) :
    u.shapeOk = true ∧ ∀ (h : Nat) (t : Head), u.heads[h]? = some t →
      lift u (jumpTo u.heads) (u.code.length + 1) true t.pc t.st = .ok (body ps h) := by
  simp only [Fn.check, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨h1, _⟩, h3⟩ := h
  refine ⟨h1, fun h t ht => ?_⟩
  have hlt : h < u.heads.length := by
    rcases Nat.lt_or_ge h u.heads.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at ht; cases ht
  have h4 := (h3 h hlt).1
  unfold Fn.block at h4
  rw [ht] at h4
  unfold Res.is at h4
  split at h4
  · rename_i q hq
    rw [decide_eq_true_eq] at h4
    rw [← h4]
    exact hq
  · cases h4

theorem getR_entry (locs : List Nat) (l : List Width) (j k : Nat) :
    getR (entryRegs locs l j) k = .init k ∨ ∃ (i : Nat) (w : Width), l[i]? = some w ∧ locs.getD (j + i) (j + i) = k ∧
      getR (entryRegs locs l j) k = entRV (j + i) k w := by
  induction l generalizing j with
  | nil => exact .inl rfl
  | cons w t ih =>
    have step : getR (entryRegs locs (w :: t) j) k =
        if locs.getD j j = k then entRV j (locs.getD j j) w else getR (entryRegs locs t (j + 1)) k := rfl
    rw [step]
    by_cases hj : locs.getD j j = k
    · rw [ite_eq_left hj]
      exact .inr ⟨0, w, rfl, hj, by rw [hj]; rfl⟩
    · rw [ite_eq_right hj]
      rcases ih (j + 1) with h | ⟨i, w', h1, h2, h3⟩
      · exact .inl h
      · refine .inr ⟨i + 1, w', h1, ?_, ?_⟩
        · rw [show j + (i + 1) = j + 1 + i by omega]; exact h2
        · rw [show j + (i + 1) = j + 1 + i by omega]; exact h3

theorem getR_heldArgs (l : List (Nat × RV)) (g : Sig) (k : Nat) (hk : k < 128) : getR (l ++ heldArgs g) k = getR l k := by
  induction l with
  | nil =>
    show getR (heldArgs g) k = .init k
    unfold heldArgs
    generalize ((List.range g.args.length).map g.key).filter (fun r => g.keep.contains r) = q
    induction q with
    | nil => rfl
    | cons a t ih =>
      rw [List.map_cons]
      unfold getR
      rw [ite_eq_right (by omega)]
      exact ih
  | cons p t ih =>
    rw [List.cons_append]
    unfold getR
    rw [ih]

theorem entry_cap (g : Sig) (k b : Nat) : getR (entryRegs g.locs g.args 0 ++ heldArgs g) k ≠ .low (.lit b) := by
  have h1 (l : List Width) (i : Nat) : ∀ p ∈ entryRegs g.locs l i, p.2 ≠ .low (.lit b) := by
    induction l generalizing i with
    | nil => intro p hp; cases hp
    | cons w t ih =>
      intro p hp
      unfold entryRegs at hp
      rw [List.mem_cons] at hp
      rcases hp with rfl | hp
      · cases w <;> simp only [entRV] <;> split <;> nofun
      · exact ih _ p hp
  intro h
  have h2 := getR_mem h nofun
  rw [List.mem_append] at h2
  rcases h2 with h2 | h2
  · exact h1 _ _ _ h2 rfl
  · unfold heldArgs at h2
    rw [List.mem_map] at h2
    obtain ⟨a, _, e⟩ := h2
    cases e

theorem entRV_lt {i k : Nat} {w : Width} (h : k < 64) : entRV i k w = resRV i w := by
  cases w <;> exact ite_eq_left h

theorem entRV_ge {i k : Nat} {w : Width} (h : 64 ≤ k) : entRV i k w = fresRV i w := by
  cases w <;> exact ite_eq_right (by omega)

theorem entry_on {img : Mem} {base : BitVec 64} {u : Fn} {s0 : State} {as : List Val}
    (hc : u.shapeOk = true) (hp : Pre img base u.sig.depth s0) (hw : as.map Val.wd = u.sig.args) (ha : ArgsAt s0 as u.sig.locs) :
    At u base s0 0 as noMem s0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := shape_ok hc
  refine ⟨_, h1, hw, ⟨fun ρ' hρ => ?_, fun o b ho => by cases ho⟩, ?_⟩
  · have hlen : as.length = u.sig.args.length := by rw [← hw, List.length_map]
    have val (i : Nat) (w : Width) (h : u.sig.args[i]? = some w) :
        ∃ v, ρ' i = v ∧ ArgAt s0 (u.sig.locs.getD i i) v ∧ w = v.wd := by
      have hlt : i < u.sig.args.length := by
        rcases Nat.lt_or_ge i u.sig.args.length with h' | h'
        · exact h'
        · rw [List.getElem?_eq_none h'] at h; cases h
      have hi : as[i]? = some (as[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
      refine ⟨as[i]'(by omega), ?_, ha i _ hi, ?_⟩
      · rw [hρ i hlt]
        simp [envOf, List.getD_eq_getElem?_getD, show i < as.length by omega]
      · have h9 := congrArg (·[i]?) hw
        simp only [List.getElem?_map, hi, Option.map_some, h, Option.some.injEq] at h9
        exact h9.symm
    refine ⟨fun r hr => ⟨?_, fun _ => rfl, fun b c => absurd c (entry_cap _ _ _)⟩, fun _ _ hk => (by cases hk), fun r => ⟨?_, fun _ => rfl, fun _ c => absurd c (entry_cap _ _ _)⟩, ?_, Nat.le_refl _, fun c hc => (by cases hc), fun a _ => rfl, fun a h => h⟩
    · show RVok _ _ _ (getR (entryRegs u.sig.locs u.sig.args 0 ++ heldArgs u.sig) r) _
      rw [getR_heldArgs _ _ _ (by omega)]
      rcases getR_entry u.sig.locs u.sig.args 0 r with h | ⟨i, w, g1, g2, g3⟩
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
    · show VOk _ _ (getR (entryRegs u.sig.locs u.sig.args 0 ++ heldArgs u.sig) (vkey r)) _
      rw [getR_heldArgs _ _ _ (by unfold vkey; omega)]
      rcases getR_entry u.sig.locs u.sig.args 0 (vkey r) with h | ⟨i, w, g1, g2, g3⟩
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
          rw [g4, ← low64_key, ← keyReg_ge s0 hk]
          exact g5
    · show s0.sp = bot u s0 + BitVec.ofNat 64 u.sig.depth
      unfold bot bottom
      rw [BitVec.sub_add_cancel]
  · rw [hp.pc]
    unfold pcOf
    simp

theorem entry_at {img : Mem} {base : BitVec 64} {u : Fn} {ps : List Prog} {s0 : State} {as : List Val}
    (hc : u.check ps = true) (hp : Pre img base u.sig.depth s0) (hw : as.map Val.wd = u.sig.args) (ha : ArgsAt s0 as u.sig.locs) :
    At u base s0 0 as noMem s0 := entry_on (check_ok hc).1 hp hw ha

theorem mk_setup {img : Mem} {base : BitVec 64} {callee : Nat → BitVec 64} {u : Fn} {ps : List Prog} {C : Calls} {s0 : State}
    (hc : u.check ps = true) (hpl : ∃ data, Placed img base u.code callee data ∧ Holds img u.data data) (hcal : CalleesOk img callee u C)
    (hf : FloatOk C) (hp : Pre img base u.sig.depth s0) : Setup img base callee u C s0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := shape_ok (check_ok hc).1
  exact ⟨hpl, hp.pc, hp.code, hp.apart, hp.pcAligned, h6, h8, hcal, ⟨hp.spAligned, hp.stack, h4, h3, h5, h7⟩, hf⟩

theorem head_out {img : Mem} {base : BitVec 64} {callee : Nat → BitVec 64} {u : Fn} {ps : List Prog} {C : Calls} {s0 : State}
    (hu : Setup img base callee u C s0) (hc : u.check ps = true) {h : Nat} {as : List Val} {m : Mem} {s : State}
    (ha : At u base s0 h as m s) : Out u base C s0 1 (envOf as) as.length m (body ps h) s := by
  obtain ⟨t, h1, h2, h3, h4⟩ := ha
  have h5 := lift_ok hu _ _ _ _ _ _ _ _ ((check_ok hc).2 h t h1) h3 h4
  rw [(hu.heads h t h1).2, ← h2, List.length_map] at h5
  exact h5

theorem At.params {u : Fn} {base : BitVec 64} {s0 : State} {h : Nat} {as : List Val} {m : Mem} {s : State}
    (ha : At u base s0 h as m s) : h < u.heads.length ∧ as.map Val.wd = paramsAt u h := by
  obtain ⟨t, h1, h2, _⟩ := ha
  refine ⟨?_, ?_⟩
  · rcases Nat.lt_or_ge h u.heads.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at h1; cases h1
  · unfold paramsAt
    rw [h1]
    exact h2

theorem iter_returns {img : Mem} {base : BitVec 64} {callee : Nat → BitVec 64} {u : Fn} {ps : List Prog} {C : Calls} {s0 : State}
    (hu : Setup img base callee u C s0) (hc : u.check ps = true) (k : Nat) :
    ∀ (h : Nat) (as : List Val) (m : Mem) (s : State) (r : BitVec u.sig.ret.bits), At u base s0 h as m s →
      iter u ps C k h as m = some r → ∃ j t, runN j s = some t ∧ Done u s0 t r := by
  induction k with
  | zero => intro h as m s r _ hi; cases hi
  | succ k ih =>
    intro h as m s r ha hi
    rcases head_out hu hc ha with ⟨j, t, _, h2, h3⟩ | ⟨h1, _⟩
    · rcases h3 with ⟨r', h4, h5⟩ | ⟨h', as', m', h4, h5⟩
      · have h6 := (h5 (iter u ps C k)).symm.trans hi
        cases h6
        exact ⟨j, t, h2, h4⟩
      · obtain ⟨j', t', h7, h8⟩ := ih h' as' m' t r h4 ((h5 (iter u ps C k)).symm.trans hi)
        exact ⟨j + j', t', by rw [runN_of h2]; exact h7, h8⟩
    · have h6 := (h1 (iter u ps C k)).symm.trans hi
      cases h6

theorem none_forever {img : Mem} {base : BitVec 64} {callee : Nat → BitVec 64} {u : Fn} {ps : List Prog} {C : Calls} {s0 : State}
    {F : Blocks u.sig.ret} (hu : Setup img base callee u C s0) (hc : u.check ps = true) (he : Eqs u ps C F)
    (hx : u.sig.exact = true) (n : Nat) : ∀ (h : Nat) (as : List Val) (m : Mem) (s : State), At u base s0 h as m s →
      F h as m = none → (runN n s).isSome = true := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro h as m s ha hf
    obtain ⟨p1, p2⟩ := ha.params
    rw [he h as m p1 p2] at hf
    rcases head_out hu hc ha with ⟨j, t, h1, h2, h3⟩ | ⟨_, h2⟩
    · rcases h3 with ⟨r', h4, h5⟩ | ⟨h', as', m', h4, h5⟩
      · rw [h5 F] at hf; cases hf
      · rw [h5 F] at hf
        by_cases hn : n ≤ j
        · have h6 : (runN (n + (j - n)) s).isSome = true := by
            rw [show n + (j - n) = j by omega, h2]; rfl
          exact runN_prefix h6
        · have h6 := ih (n - j) (by omega) h' as' m' t h4 hf
          rw [← runN_of h2, show j + (n - j) = n by omega] at h6
          exact h6
    · exact h2 hx n

theorem meets_ok {img : Mem} {base : BitVec 64} {callee : Nat → BitVec 64} {u : Fn} {ps : List Prog} {C : Calls}
    {F : Blocks u.sig.ret} (hc : u.check ps = true) (he : Eqs u ps C F) (hl : Least u ps C F)
    (hpl : ∃ data, Placed img base u.code callee data ∧ Holds img u.data data) (hcal : CalleesOk img callee u C)
    (hf : FloatOk C) :
    Meets img base u.sig fun as => F 0 as noMem := by
  intro s as hp hw ha
  have hu := mk_setup hc hpl hcal hf hp
  have hat := entry_at hc hp hw ha
  obtain ⟨p1, p2⟩ := hat.params
  refine ⟨fun r hr => ?_, fun hx hn n => none_forever hu hc he hx n 0 as noMem s hat hn⟩
  obtain ⟨k, hk⟩ := hl 0 as noMem r p1 p2 hr
  obtain ⟨j, t, h1, h2⟩ := iter_returns hu hc k 0 as noMem s r hat hk
  exact ⟨j, t, h1, h2.1, h2.2⟩

theorem jumps_ok {u : Fn} {ps : List Prog} (hc : u.check ps = true) {h : Nat} (hh : h < u.heads.length) {j : Nat} {ws : List Width}
    (hj : (j, ws) ∈ jumps (body ps h)) : ws = paramsAt u j := by
  simp only [Fn.check, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  have h1 := (hc.2 h hh).2 _ hj
  exact of_decide_eq_true h1

theorem run_shape {rw : Width} (C : Calls) (p : Prog) : ∀ (n : Nat) (ρ : Env) (m : Mem),
    (∃ x, ∀ F : Blocks rw, p.run C F n ρ m = x) ∨
    ∃ h as m', (h, as.map Val.wd) ∈ jumps p ∧ ∀ F : Blocks rw, p.run C F n ρ m = F h as m' := by
  induction p with
  | ret e => exact fun n ρ m => .inl ⟨_, fun _ => rfl⟩
  | bind w r k ih => exact fun n ρ m => ih _ _ _
  | ite c t f iht ihf =>
    intro n ρ m
    cases hc : c.ev ρ
    · simp only [Prog.run, hc, Bool.false_eq_true, ite_false]
      rcases ihf n ρ m with h | ⟨h, as, m', h1, h2⟩
      · exact .inl h
      · exact .inr ⟨h, as, m', List.mem_append_right _ h1, h2⟩
    · simp only [Prog.run, hc, ite_true]
      rcases iht n ρ m with h | ⟨h, as, m', h1, h2⟩
      · exact .inl h
      · exact .inr ⟨h, as, m', List.mem_append_left _ h1, h2⟩
  | jump h as => exact fun n ρ m => .inr ⟨h, argVals ρ as, m, List.mem_singleton.2 (by rw [argVals_wd]), fun _ => rfl⟩
  | callT w g as k ih => exact fun n ρ m => ih _ _ _
  | callP w g as k ih =>
    intro n ρ m
    simp only [Prog.run]
    cases onTop (C.p w g (argVals ρ as)) with
    | none => exact .inl ⟨none, fun _ => rfl⟩
    | some v => exact ih _ _ _
  | load w off k ih =>
    intro n ρ m
    simp only [Prog.run]
    cases ldW m (off.ev ρ .x) w with
    | none => exact .inl ⟨none, fun _ => rfl⟩
    | some v => exact ih _ _ _
  | store w size off v k ih =>
    intro n ρ m
    simp only [Prog.run]
    cases stW size m (off.ev ρ .x) w (v.ev ρ w) with
    | none => exact .inl ⟨none, fun _ => rfl⟩
    | some v => exact ih _ _ _
  | loadN h off k ih =>
    intro n ρ m
    simp only [Prog.run]
    cases ldN m (off.ev ρ .x) h with
    | none => exact .inl ⟨none, fun _ => rfl⟩
    | some v => exact ih _ _ _
  | storeN h size off v k ih =>
    intro n ρ m
    simp only [Prog.run]
    cases stN size m (off.ev ρ .x) h (v.ev ρ .w) with
    | none => exact .inl ⟨none, fun _ => rfl⟩
    | some v => exact ih _ _ _

def AllArgs : List Width → (List Val → Prop) → Prop
  | [], P => P []
  | .w :: ws, P => ∀ v : BitVec 32, AllArgs ws fun as => P (.w v :: as)
  | .x :: ws, P => ∀ v : BitVec 64, AllArgs ws fun as => P (.x v :: as)

theorem AllArgs.use {ws : List Width} {P : List Val → Prop} (h : AllArgs ws P) {as : List Val} (hw : as.map Val.wd = ws) : P as := by
  induction ws generalizing as P with
  | nil =>
    cases as with
    | nil => exact h
    | cons a t => cases hw
  | cons w ws ih =>
    cases as with
    | nil => cases hw
    | cons a t =>
      simp only [List.map_cons, List.cons.injEq] at hw
      obtain ⟨h1, h2⟩ := hw
      cases a with
      | w v =>
        subst h1
        exact ih (h v) h2
      | x v =>
        subst h1
        exact ih (h v) h2

def AllIn (P : Nat → Prop) : List Nat → Prop
  | [] => True
  | a :: l => P a ∧ AllIn P l

theorem AllIn.use {P : Nat → Prop} {l : List Nat} (h : AllIn P l) {a : Nat} (ha : a ∈ l) : P a := by
  induction l with
  | nil => cases ha
  | cons b t ih =>
    rw [List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact h.1
    · exact ih h.2 ha

def EndsAt (u : Fn) (ps : List Prog) (C : Calls) (F : Blocks u.sig.ret) (h : Nat) : Prop :=
  AllArgs (paramsAt u h) fun as => ∀ m r, F h as m = some r → Ends u ps C h as m r

def EqAt (u : Fn) (ps : List Prog) (C : Calls) (F : Blocks u.sig.ret) (h : Nat) : Prop :=
  AllArgs (paramsAt u h) fun as => ∀ m, F h as m = (body ps h).run C F as.length (envOf as) m

theorem eqs_of {u : Fn} {ps : List Prog} {C : Calls} {F : Blocks u.sig.ret} (h : AllIn (EqAt u ps C F) (List.range u.heads.length)) :
    Eqs u ps C F :=
  fun j as m hj hw => (h.use (List.mem_range.2 hj)).use (P := fun as => ∀ m, F j as m = _) hw m

def HeadAt (u : Fn) (ps : List Prog) (h : Nat) : Prop :=
  ((u.block h).is (body ps h) && (jumps (body ps h)).all fun j => decide (j.2 = paramsAt u j.1)) = true

theorem check_of {u : Fn} {ps : List Prog} (h0 : (u.shapeOk && ps.length == u.heads.length) = true)
    (h : AllIn (HeadAt u ps) (List.range u.heads.length)) : u.check ps = true := by
  unfold Fn.check
  rw [h0, Bool.true_and, List.all_eq_true]
  exact fun j hj => h.use hj

theorem least_of {u : Fn} {ps : List Prog} {C : Calls} {F : Blocks u.sig.ret}
    (h : AllIn (EndsAt u ps C F) (List.range u.heads.length)) : Least u ps C F :=
  fun j as m r hj hw => (h.use (List.mem_range.2 hj)).use (P := fun as => ∀ m r, F j as m = some r → Ends u ps C j as m r) hw m r

theorem ends_step {u : Fn} {ps : List Prog} {C : Calls} (F : Blocks u.sig.ret) {h : Nat} {as : List Val} {m : Mem}
    {r : BitVec u.sig.ret.bits} {x : Option (BitVec u.sig.ret.bits)} (hc : u.check ps = true) (l : List Nat)
    (hl : decide (h < u.heads.length) && (jumps (body ps h)).all (fun j => l.contains j.1) = true)
    (hj : AllIn (EndsAt u ps C F) l) (hx : x = (body ps h).run C F as.length (envOf as) m) (hr : x = some r) :
    Ends u ps C h as m r := by
  rw [hx] at hr
  rw [Bool.and_eq_true, decide_eq_true_eq] at hl
  rcases run_shape (rw := u.sig.ret) C (body ps h) as.length (envOf as) m with ⟨x, h1⟩ | ⟨h', as', m', h1, h2⟩
  · refine ⟨1, ?_⟩
    show (body ps h).run C _ as.length (envOf as) m = some r
    rw [h1, ← h1 F, hr]
  · rw [h2 F] at hr
    have h3 := jumps_ok hc hl.1 h1
    have h4 := List.all_eq_true.1 hl.2 _ h1
    simp only [List.contains_iff_mem] at h4
    obtain ⟨k, hk⟩ := (hj.use h4).use (P := fun as => ∀ m r, F h' as m = some r → Ends u ps C h' as m r) h3 m' r hr
    refine ⟨k + 1, ?_⟩
    show (body ps h).run C _ as.length (envOf as) m = some r
    rw [h2]
    exact hk

noncomputable abbrev calleeDen (C : Calls) (g : Nat) (w : Width) (total : Bool) (as : List Val) : Option (BitVec w.bits) :=
  Bool.rec (C.p w g as) (some (C.t w g as)) total

def CalleeOk (img : Mem) (callee : Nat → BitVec 64) (C : Calls) (g : Nat) (c : Callee) : Prop :=
  Meets img (callee g) c.sig (calleeDen C g c.sig.ret c.total)

def AllC (img : Mem) (callee : Nat → BitVec 64) (C : Calls) : List Callee → Nat → Prop
  | [], _ => True
  | c :: l, g => CalleeOk img callee C g c ∧ AllC img callee C l (g + 1)

theorem floatOk_of {C : Calls} (hw : ∀ (k : Nat) (as : List Val), C.t .w (k + fbase) as = fopT .w (k + fbase) as)
    (hx : ∀ (k : Nat) (as : List Val), C.t .x (k + fbase) as = fopT .x (k + fbase) as) : FloatOk C := by
  intro w k as
  cases w
  · exact hw k as
  · exact hx k as

theorem fop_refl (w : Width) (k : Nat) (as : List Val) : fopT w (k + fbase) as = fopT w (k + fbase) as := rfl

theorem callees_of {img : Mem} {callee : Nat → BitVec 64} {u : Fn} {C : Calls} (h : AllC img callee C u.callees 0) :
    CalleesOk img callee u C := by
  have key (l : List Callee) (j : Nat) (h : AllC img callee C l j) (g : Nat) (c : Callee) (hc : l[g]? = some c) :
      CalleeOk img callee C (j + g) c := by
    induction l generalizing j g with
    | nil => cases hc
    | cons a t ih =>
      cases g with
      | zero =>
        cases hc
        exact h.1
      | succ g =>
        have := ih (j + 1) h.2 g hc
        rwa [show j + 1 + g = j + (g + 1) by omega] at this
  intro g c hc
  have := key u.callees 0 h g c hc
  rw [Nat.zero_add] at this
  unfold CalleeOk at this
  cases ht : c.total
  · rw [ht] at this
    exact this
  · rw [ht] at this
    exact this

theorem Meets.congr {img : Mem} {entry : BitVec 64} {g : Sig} {d d' : List Val → Option (BitVec g.ret.bits)}
    (h : Meets img entry g d) (he : AllArgs g.args fun as => d as = d' as) : Meets img entry g d' := by
  intro s as hp hw ha
  have h1 := he.use hw
  obtain ⟨h2, h3⟩ := h s as hp hw ha
  exact ⟨fun r hr => h2 r (h1.trans hr), fun hx hn => h3 hx (h1.trans hn)⟩

def ArgList (s : State) (i : Nat) (as : List Val) (locs : List Nat := []) : Prop :=
  match as with
  | [] => True
  | a :: l => ArgAt s (locs.getD i i) a ∧ ArgList s (i + 1) l locs

theorem args_of {s : State} {as : List Val} {locs : List Nat} (h : ArgList s 0 as locs) : ArgsAt s as locs := by
  have key (l : List Val) (j : Nat) (h : ArgList s j l locs) (i : Nat) (v : Val) (hi : l[i]? = some v) :
      ArgAt s (locs.getD (j + i) (j + i)) v := by
    induction l generalizing j i with
    | nil => cases hi
    | cons a t ih =>
      cases i with
      | zero => cases hi; exact h.1
      | succ i =>
        have := ih (j + 1) h.2 i hi
        rwa [show j + 1 + i = j + (i + 1) by omega] at this
  intro i v hi
  have := key as 0 h i v hi
  rwa [Nat.zero_add] at this

noncomputable def only {α : Type} (p : Prop) (x : Option α) : Option α :=
  @ite _ p (Classical.propDecidable p) x none

theorem only_self {α : Type} (p : Prop) (x : Option α) (h : p) : x = only p x := by
  unfold only
  rw [ite_eq_left h]

theorem only_some {α : Type} (p : Prop) (x : Option α) (r : α) (h : only p x = some r) : p ∧ x = some r := by
  unfold only at h
  by_cases hp : p
  · rw [ite_eq_left hp] at h
    exact ⟨hp, h⟩
  · rw [ite_eq_right hp] at h
    cases h

theorem correct_of {img : Mem} {entry : BitVec 64} {g : Sig} {d : List Val → Option (BitVec g.ret.bits)} (h : Meets img entry g d)
    {s : State} (as : List Val) (hp : Pre img entry g.depth s) (hw : as.map Val.wd = g.args) (ha : ArgList s 0 as g.locs) :
    (∀ r, d as = some r → Returns g.depth g.keep g.ret s r g.fret) ∧ (g.exact = true → d as = none → Forever s) :=
  h s as hp hw (args_of ha)

section

variable {rw : Width} {C : Calls}

theorem pf_let {F : Blocks rw} {n : Nat} {ρ : Env} {m : Mem} (w : Width) (r : Rhs) (k : Prog)
    (b : BitVec w.bits → Option (BitVec rw.bits)) (e : BitVec w.bits) (he : e = r.ev ρ w)
    (hb : ∀ v, b v = k.run C F (n + 1) (ρ.set n (Val.mk w v)) m) : b e = (Prog.bind w r k).run C F n ρ m := by
  subst he
  exact hb _

theorem pf_in {F : Blocks rw} {n : Nat} {ρ : Env} {m : Mem} (w : Width) (r : Rhs) (k : Prog) {t : Option (BitVec rw.bits)}
    (h : t = k.run C F (n + 1) (ρ.set n (Val.mk w (r.ev ρ w))) m) : t = (Prog.bind w r k).run C F n ρ m := h

theorem pf_ite {F : Blocks rw} {n : Nat} {ρ : Env} {m : Mem} (c : Cnd) (p q : Prog) (b : Bool) {x y : Option (BitVec rw.bits)}
    (hc : b = c.ev ρ) (hx : x = p.run C F n ρ m) (hy : y = q.run C F n ρ m) :
    (if b = true then x else y) = (Prog.ite c p q).run C F n ρ m := by
  subst hc hx hy
  rfl

theorem pf_ret {F : Blocks rw} {n : Nat} {ρ : Env} {m : Mem} (e : E) (x : BitVec rw.bits) (h : x = e.ev ρ rw) :
    some x = (Prog.ret e).run C F n ρ m := congrArg some h

theorem pf_jump {F : Blocks rw} {n : Nat} {ρ : Env} {m : Mem} (h : Nat) (as : List (Width × E)) {t : Option (BitVec rw.bits)}
    (e : t = onTop (F h (argVals ρ as) m)) : t = (Prog.jump h as).run C F n ρ m := e

theorem pf_callT {F : Blocks rw} {n : Nat} {ρ : Env} {m : Mem} (w : Width) (g : Nat) (as : List (Width × E)) (k : Prog)
    (b : BitVec w.bits → Option (BitVec rw.bits)) (e : BitVec w.bits) (he : e = onTop (C.t w g (argVals ρ as)))
    (hb : ∀ v, b v = k.run C F (n + 1) (ρ.set n (Val.mk w v)) m) : b e = (Prog.callT w g as k).run C F n ρ m := by
  subst he
  exact hb _

theorem pf_callT_in {F : Blocks rw} {n : Nat} {ρ : Env} {m : Mem} (w : Width) (g : Nat) (as : List (Width × E)) (k : Prog)
    {t : Option (BitVec rw.bits)} (hb : ∀ v, t = k.run C F (n + 1) (ρ.set n (Val.mk w v)) m) :
    t = (Prog.callT w g as k).run C F n ρ m := hb _

theorem pf_callP {F : Blocks rw} {n : Nat} {ρ : Env} {m : Mem} (w : Width) (g : Nat) (as : List (Width × E)) (k : Prog)
    (x : Option (BitVec w.bits)) (b : BitVec w.bits → Option (BitVec rw.bits)) (hx : x = onTop (C.p w g (argVals ρ as)))
    (hb : ∀ v, b v = k.run C F (n + 1) (ρ.set n (Val.mk w v)) m) : x.bind b = (Prog.callP w g as k).run C F n ρ m := by
  subst hx
  exact congrArg _ (funext hb)

theorem pf_load {F : Blocks rw} {n : Nat} {ρ : Env} {m : Mem} (w : Width) (off : E) (k : Prog)
    (x : Option (BitVec w.bits)) (b : BitVec w.bits → Option (BitVec rw.bits)) (hx : x = ldW m (off.ev ρ .x) w)
    (hb : ∀ v, b v = k.run C F (n + 1) (ρ.set n (Val.mk w v)) m) : x.bind b = (Prog.load w off k).run C F n ρ m := by
  subst hx
  exact congrArg _ (funext hb)

theorem pf_store {F : Blocks rw} {n : Nat} {ρ : Env} {m : Mem} (w : Width) (size : Nat) (off v : E) (k : Prog)
    (x : Option Mem) (b : Mem → Option (BitVec rw.bits)) (hx : x = stW size m (off.ev ρ .x) w (v.ev ρ w))
    (hb : ∀ m', b m' = k.run C F n ρ m') : x.bind b = (Prog.store w size off v k).run C F n ρ m := by
  subst hx
  exact congrArg _ (funext hb)

theorem pf_loadN {F : Blocks rw} {n : Nat} {ρ : Env} {m : Mem} (h : Bool) (off : E) (k : Prog)
    (x : Option (BitVec 32)) (b : BitVec 32 → Option (BitVec rw.bits)) (hx : x = ldN m (off.ev ρ .x) h)
    (hb : ∀ v, b v = k.run C F (n + 1) (ρ.set n (Val.mk .w v)) m) : x.bind b = (Prog.loadN h off k).run C F n ρ m := by
  subst hx
  exact congrArg _ (funext hb)

theorem pf_storeN {F : Blocks rw} {n : Nat} {ρ : Env} {m : Mem} (h : Bool) (size : Nat) (off v : E) (k : Prog)
    (x : Option Mem) (b : Mem → Option (BitVec rw.bits)) (hx : x = stN size m (off.ev ρ .x) h (v.ev ρ .w))
    (hb : ∀ m', b m' = k.run C F n ρ m') : x.bind b = (Prog.storeN h size off v k).run C F n ρ m := by
  subst hx
  exact congrArg _ (funext hb)

variable {T : Nat → List Val → BitVec rw.bits}

theorem pt_let {n : Nat} {ρ : Env} (w : Width) (r : Rhs) (k : Prog)
    (b : BitVec w.bits → BitVec rw.bits) (e : BitVec w.bits) (he : e = r.ev ρ w)
    (hb : ∀ v, b v = k.runT C T (n + 1) (ρ.set n (Val.mk w v))) : b e = (Prog.bind w r k).runT C T n ρ := by
  subst he
  exact hb _

theorem pt_in {n : Nat} {ρ : Env} (w : Width) (r : Rhs) (k : Prog) {t : BitVec rw.bits}
    (h : t = k.runT C T (n + 1) (ρ.set n (Val.mk w (r.ev ρ w)))) : t = (Prog.bind w r k).runT C T n ρ := h

theorem pt_ite {n : Nat} {ρ : Env} (c : Cnd) (p q : Prog) (b : Bool) {x y : BitVec rw.bits}
    (hc : b = c.ev ρ) (hx : x = p.runT C T n ρ) (hy : y = q.runT C T n ρ) :
    (if b = true then x else y) = (Prog.ite c p q).runT C T n ρ := by
  subst hc hx hy
  rfl

theorem pt_ret {n : Nat} {ρ : Env} (e : E) (x : BitVec rw.bits) (h : x = e.ev ρ rw) :
    x = (Prog.ret e).runT C T n ρ := h

theorem pt_jump {n : Nat} {ρ : Env} (h : Nat) (as : List (Width × E)) {t : BitVec rw.bits}
    (e : t = onTop (T h (argVals ρ as))) : t = (Prog.jump h as).runT C T n ρ := e

theorem pt_callT {n : Nat} {ρ : Env} (w : Width) (g : Nat) (as : List (Width × E)) (k : Prog)
    (b : BitVec w.bits → BitVec rw.bits) (e : BitVec w.bits) (he : e = onTop (C.t w g (argVals ρ as)))
    (hb : ∀ v, b v = k.runT C T (n + 1) (ρ.set n (Val.mk w v))) : b e = (Prog.callT w g as k).runT C T n ρ := by
  subst he
  exact hb _

theorem pt_callT_in {n : Nat} {ρ : Env} (w : Width) (g : Nat) (as : List (Width × E)) (k : Prog)
    {t : BitVec rw.bits} (hb : ∀ v, t = k.runT C T (n + 1) (ρ.set n (Val.mk w v))) :
    t = (Prog.callT w g as k).runT C T n ρ := hb _

theorem pt_total (p : Prog) (ht : p.total = true) (n : Nat) (ρ : Env) (m : Mem) {t : BitVec rw.bits} (h : t = p.runT C T n ρ) :
    some t = p.run C (fun h as _ => some (T h as)) n ρ m := by
  rw [Prog.run_total C T p ht, h]

end

end A64Run
