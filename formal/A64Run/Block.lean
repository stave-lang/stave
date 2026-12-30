import A64Run.MemP
import A64Run.Forms

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

def FloatOk (C : Calls) : Prop :=
  ∀ (w : Width) (k : Nat) (as : List Val), C.t w (k + fbase) as = fopT w (k + fbase) as

structure Setup (img : Mem) (base : BitVec 64) (callee : Nat → BitVec 64) (u : Fn) (C : Calls) (s0 : State) : Prop where
  placed : ∃ data, Placed img base u.code callee data ∧ Holds img u.data data
  entry : s0.pc = base
  code : ∀ a b, img a = some b → s0.mem a = some b
  apart : ∀ a b, img a = some b → ¬ InStack s0.sp u.sig.depth a
  al : base.toNat % 4 = 0
  codeLt : 4 * u.code.length < 2 ^ 32
  heads : ∀ (h : Nat) (t : Head), u.heads[h]? = some t → t.st.fl = .junk ∧ t.st.n = t.params.length
  calls : ∀ g c, u.callees[g]? = some c →
    Meets img (callee g) c.sig (if c.total then fun as => some (C.t c.sig.ret g as) else C.p c.sig.ret g)
  world : World u s0
  flt : FloatOk C

def At (u : Fn) (base : BitVec 64) (s0 : State) (h : Nat) (as : List Val) (m : Mem) (s : State) : Prop :=
  ∃ t, u.heads[h]? = some t ∧ as.map Val.wd = t.params ∧ Rel u s0 (envOf as) t.st m s ∧ s.pc = pcOf base t.pc

def Done (u : Fn) (s0 t : State) (r : BitVec u.sig.ret.bits) : Prop :=
  ResAt t u.sig.ret r u.sig.fret ∧ Post u.sig.depth u.sig.keep s0 t

def Out (u : Fn) (base : BitVec 64) (C : Calls) (s0 : State) (j : Nat) (ρ : Env) (n : Nat) (m : Mem) (p : Prog) (s : State) : Prop :=
  (∃ k t, j ≤ k ∧ runN k s = some t ∧
    ((∃ r, Done u s0 t r ∧ ∀ F : Blocks u.sig.ret, p.run C F n ρ m = some r) ∨
     (∃ h as m', At u base s0 h as m' t ∧ ∀ F : Blocks u.sig.ret, p.run C F n ρ m = F h as m'))) ∨
  ((∀ F : Blocks u.sig.ret, p.run C F n ρ m = none) ∧ (u.sig.exact = true → Forever s))

theorem runN_add (a b : Nat) (s : State) : runN (a + b) s = (runN a s).bind (runN b) := by
  induction a generalizing s with
  | zero => simp [runN]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    show (next1 s).bind (runN (a + b)) = ((next1 s).bind (runN a)).bind (runN b)
    cases next1 s with
    | none => rfl
    | some t => exact ih t

theorem runN_of {a : Nat} {s t : State} (h : runN a s = some t) (b : Nat) : runN (a + b) s = runN b t := by
  rw [runN_add, h]
  rfl

theorem runN_prefix {a b : Nat} {s : State} (h : (runN (a + b) s).isSome = true) : (runN a s).isSome = true := by
  rw [runN_add] at h
  cases ha : runN a s with
  | none => rw [ha] at h; cases h
  | some t => rfl

theorem forever_of {a : Nat} {s t : State} (h : runN a s = some t) (hf : Forever t) : Forever s := by
  intro k
  have := hf k
  rw [← runN_of h k] at this
  rw [show a + k = k + a by omega] at this
  exact runN_prefix this

theorem Out.after {u : Fn} {base : BitVec 64} {C : Calls} {s0 : State} {a j : Nat} {ρ ρ' : Env} {n n' : Nat} {m m' : Mem}
    {p p' : Prog} {s s' : State} (hs : runN a s = some s') (h : Out u base C s0 j ρ' n' m' p' s')
    (he : ∀ F : Blocks u.sig.ret, p.run C F n ρ m = p'.run C F n' ρ' m') : Out u base C s0 (a + j) ρ n m p s := by
  rcases h with ⟨k, t, h1, h2, h3⟩ | ⟨h1, h2⟩
  · left
    refine ⟨a + k, t, by omega, by rw [runN_of hs k]; exact h2, ?_⟩
    rcases h3 with ⟨r, h4, h5⟩ | ⟨h', as, m'', h4, h5⟩
    · exact .inl ⟨r, h4, fun F => (he F).trans (h5 F)⟩
    · exact .inr ⟨h', as, m'', h4, fun F => (he F).trans (h5 F)⟩
  · exact .inr ⟨fun F => (he F).trans (h1 F), fun hx => forever_of hs (h2 hx)⟩

theorem pc_aligned {base : BitVec 64} (h : base.toNat % 4 = 0) (i : Nat) : (pcOf base i).toNat % 4 = 0 := by
  unfold pcOf
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem next1_word {s : State} {w : BitVec 32} {i : Instr} (ha : s.pc.toNat % 4 = 0) (hw : s.readU32 s.pc = some w)
    (hd : decode w = some i) : step s = execInstr s w i := by
  have : isAligned s.pc 4 = true := by
    unfold isAligned
    rw [beq_iff_eq]
    exact ha
  simp only [step, this, Bool.not_true, Bool.false_eq_true, ite_false, hw, hd]

theorem one {s t : State} (h : step s = .next t) : runN 1 s = some t := by
  simp only [runN, next1, h, Option.bind_some]

theorem loaded {rbase : Nat → BitVec 64} {img : Mem} {base : BitVec 64} {callee : Nat → BitVec 64} {u : Fn} {C : Calls} {s0 : State}
    (hu : Setup img base callee u C s0) {ρ : Env} {st : St} {s : State} (h : Core u ρ s0 st s rbase) (a : BitVec 64) (b : BitVec 8)
    (hi : img a = some b) : s.mem a = some b := by
  rw [h.out a (hu.apart a b hi)]
  exact hu.code a b hi

theorem pc_next (base : BitVec 64) (pc : Nat) : pcOf base pc + 4#64 = pcOf base (pc + 1) := by
  unfold pcOf
  rw [show (4#64) = BitVec.ofNat 64 4 from rfl, add_off, show 4 * pc + 4 = 4 * (pc + 1) by omega]

theorem target_ok {len pc t : Nat} {d : BitVec 64} (h : targetI len pc d = some t) (base : BitVec 64) :
    pcOf base pc + d = pcOf base t := by
  unfold targetI at h
  dsimp only at h
  split at h
  · rename_i hc
    cases h
    unfold pcOf
    rw [BitVec.add_assoc]
    exact congrArg _ hc.1
  · cases h

theorem ptrShift (a : BitVec 64) (g s : Nat) (h : g % 2 ^ s = 0) (hg : g < 2 ^ 64) (d : Nat) :
    (a <<< d + BitVec.ofNat 64 (g / 2 ^ s)) <<< s = a <<< (d + s) + BitVec.ofNat 64 g := by
  rw [BitVec.shiftLeft_add_distrib, ← BitVec.shiftLeft_add]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mul_mod,
    Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)]

theorem okPtr_ok {ρ ρ' : Env} {as : List (Width × E)} {k s j k' s' : Nat} {e : E} (h : okPtr as k s j k' s' e = true)
    (ha : ∀ (j : Nat) (w : Width) (e : E), as[j]? = some (w, e) → ρ' j = Val.mk w (e.ev ρ w)) :
    BitVec.ofNat 64 k + ev64 ρ' (.var .x j) <<< s = BitVec.ofNat 64 k' + ev64 ρ e <<< s' := by
  unfold okPtr at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h4 : ev64 ρ (ptrArg k s k' s' e) = ev64 ρ' (.var .x j) := (var_ev (ha j .x _ h3)).1
  rw [← h4]
  have h5 : ev64 ρ (ptrArg k s k' s' e) = ev64 ρ (shlE e (s' - s)) + BitVec.ofNat 64 (ptrGap k k' / 2 ^ s) := trim_ev ρ _ .x
  rw [h5]
  rw [shlE_x, ptrShift _ _ _ h2 (BitVec.isLt _), Nat.sub_add_cancel h1]
  unfold ptrGap
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm (_ <<< _), ← BitVec.add_assoc]
  congr 1
  rw [BitVec.add_comm, BitVec.sub_add_cancel]

theorem okBase_ok {ρ ρ' : Env} {as : List (Width × E)} {e e' : E} (h : okBase as e e' = true)
    (ha : ∀ (j : Nat) (w : Width) (e : E), as[j]? = some (w, e) → ρ' j = Val.mk w (e.ev ρ w)) : ev64 ρ' e = ev64 ρ e' := by
  unfold okBase at h
  split at h
  · rw [decide_eq_true_eq] at h
    exact (var_ev (ha _ .x _ h)).1.symm
  · rw [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rw [h.1]
    exact congrArg (· + _) (var_ev (ha _ .x _ h.2)).1.symm
  · cases h

theorem okRV_ok {rbase : Nat → BitVec 64} {ρ ρ' : Env} {as : List (Width × E)} {s0 : State} {bt : BitVec 64} {t c : RV} {v : BitVec 64}
    (h : okRV as t c = true) (hv : RVok ρ s0 bt c v rbase)
    (ha : ∀ (j : Nat) (w : Width) (e : E), as[j]? = some (w, e) → ρ' j = Val.mk w (e.ev ρ w)) : RVok ρ' s0 bt t v rbase := by
  unfold okRV at h
  split at h
  · trivial
  · rw [beq_iff_eq] at h
    subst h
    exact hv
  · rw [beq_iff_eq] at h
    subst h
    exact hv
  · rw [beq_iff_eq] at h
    subst h
    exact hv
  · rw [beq_iff_eq] at h
    subst h
    exact hv
  · rename_i k s j k'
    have h1 := okPtr_ok h ha
    rw [show v = bt + BitVec.ofNat 64 k' from hv]
    show _ = bt + BitVec.ofNat 64 k + ev64 ρ' (.var .x j) <<< s
    rw [BitVec.add_assoc, h1, show ev64 ρ (.lit 0) <<< s = 0#64 from BitVec.zero_shiftLeft _, BitVec.add_zero]
  · rename_i k s j k' s' e
    have h1 := okPtr_ok h ha
    rw [show v = bt + BitVec.ofNat 64 k' + ev64 ρ e <<< s' from hv]
    show _ = bt + BitVec.ofNat 64 k + ev64 ρ' (.var .x j) <<< s
    rw [BitVec.add_assoc, BitVec.add_assoc, h1]
  · rw [beq_iff_eq] at h
    subst h
    exact hv
  · rename_i j e
    rw [decide_eq_true_eq] at h
    have h1 := var_ev (ha j .x e h)
    rw [hv.1]
    exact h1
  · rename_i j e
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    have h1 := var_ev (ha j .w e h.2)
    rw [hv.1, isW_ev ρ e h.1]
    exact h1
  · rename_i j e
    rw [decide_eq_true_eq] at h
    have h1 := (var_ev (ha j .w e h)).2
    show v.setWidth 32 = _
    rw [← h1]
    exact Eq.trans hv (of64_zx .w _).symm
  · rename_i j e
    rw [decide_eq_true_eq] at h
    have h1 := (var_ev (ha j .w e h)).2
    show v.setWidth 32 = _
    rw [← h1]
    exact Eq.trans hv.2 (of64_zx .w _).symm
  · rename_i k e k' e'
    rw [Bool.and_eq_true] at h
    show v = pageOf (ev64 ρ' e)
    rw [okBase_ok h.2 ha]
    exact hv
  · cases h

theorem getR_mem {l : List (Nat × RV)} {k : Nat} {v : RV} (h : getR l k = v) (hv : v ≠ .init k) : (k, v) ∈ l := by
  induction l with
  | nil => exact absurd h.symm hv
  | cons p t ih =>
    obtain ⟨a, b⟩ := p
    unfold getR at h
    split at h
    · rename_i hk
      subst hk h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem okV_ok {ρ ρ' : Env} {as : List (Width × E)} {s0 : State} {t c : RV} {v : BitVec 128} (h : okV as t c = true)
    (hc : VOk ρ s0 c v) (ha : ∀ (j : Nat) (w : Width) (e : E), as[j]? = some (w, e) → ρ' j = Val.mk w (e.ev ρ w)) :
    VOk ρ' s0 t v := by
  unfold okV at h
  split at h
  · trivial
  · rw [beq_iff_eq] at h
    subst h
    exact hc
  · rw [beq_iff_eq] at h
    subst h
    exact hc
  · rename_i j e
    show v.setWidth 64 = (ρ' j).at64
    rw [ha j .x e (of_decide_eq_true h)]
    exact hc
  · rename_i j n
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    show v.setWidth 64 = (ρ' j).at64
    rw [ha j .x _ h.2, show v = BitVec.ofNat 128 n from hc, nat_mod_ofNat 128 64 (by decide)]
    rfl
  · cases h

theorem okVec_held {as : List (Width × E)} {t cur : List (Nat × RV)} (h : okVec as t cur = true) {k : Nat} (hk : k < 128)
    (ht : getR t (k + 128) = .init k) : getR cur (k + 128) = .init k := by
  unfold okVec at h
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  have h3 := h.1 _ (getR_mem ht (by simp only [ne_eq, RV.init.injEq]; omega))
  rw [Bool.or_eq_true] at h3
  have h4 := h3.resolve_left fun hb => by
    have := Nat.le_of_ble_eq_true hb
    omega
  dsimp only at h4
  rw [ht] at h4
  generalize getR cur (k + 128) = c at h4
  cases c with
  | init j =>
    have h5 : (k == j) = true := h4
    rw [eq_of_beq h5]
  | full e => cases e <;> cases h4
  | _ => cases h4

theorem okVec_cap {as : List (Width × E)} {t cur : List (Nat × RV)} (h : okVec as t cur = true) {k b : Nat} :
    getR t (k + 256) ≠ .low (.lit b) := by
  intro ht
  unfold okVec at h
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  have h3 := h.1 _ (getR_mem ht nofun)
  rw [Bool.or_eq_true] at h3
  have h4 := h3.resolve_left fun hb => by
    have := Nat.le_of_ble_eq_true hb
    omega
  dsimp only at h4
  rw [ht] at h4
  cases h4

theorem okVec_ok {ρ ρ' : Env} {as : List (Width × E)} {t cur : List (Nat × RV)} {s0 s : State} (h : okVec as t cur = true)
    (hv : VecOk ρ s0 cur s) (ha : ∀ (j : Nat) (w : Width) (e : E), as[j]? = some (w, e) → ρ' j = Val.mk w (e.ev ρ w)) :
    VecOk ρ' s0 t s := by
  intro r
  refine ⟨?_, fun c => (hv r).2.1 (okVec_held h (by unfold vkey; omega) c), fun _ c => absurd c (okVec_cap h)⟩
  unfold okVec at h
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  have big (hb : Nat.blt (vkey r) 64 = true) : False := by
    have := Nat.le_of_ble_eq_true hb
    unfold vkey at this
    omega
  by_cases h1 : getR t (vkey r) = .init (vkey r)
  · by_cases h2 : getR cur (vkey r) = .init (vkey r)
    · have hc := (hv r).1
      rw [h2] at hc
      rw [h1]
      exact hc
    · have h3 := h.2 _ (getR_mem rfl h2)
      rw [Bool.or_eq_true, Bool.or_eq_true] at h3
      refine okV_ok (h3.resolve_left fun hb => hb.elim big fun hb => ?_) (hv r).1 ha
      have := Nat.le_of_ble_eq_true hb
      unfold vkey at this
      omega
  · have h3 := h.1 _ (getR_mem rfl h1)
    rw [Bool.or_eq_true] at h3
    exact okV_ok (h3.resolve_left big) (hv r).1 ha

theorem argsFor_wd {t cur : St} {ws : List Width} {j : Nat} {as : List (Width × E)} (h : argsFor t cur ws j = some as) :
    as.map Prod.fst = ws := by
  induction ws generalizing j as with
  | nil => cases h; rfl
  | cons w ws ih =>
    simp only [argsFor, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨e, _, es, h1, rfl⟩ := h
    simp only [List.map_cons, ih h1]

theorem wd_mk (w : Width) (v : BitVec w.bits) : (Val.mk w v).wd = w := by cases w <;> rfl

theorem argVals_wd (ρ : Env) (as : List (Width × E)) : (argVals ρ as).map Val.wd = as.map Prod.fst := by
  simp only [argVals, List.map_map]
  apply List.map_congr_left
  intro p _
  exact wd_mk _ _

theorem jump_ok {img : Mem} {base : BitVec 64} {callee : Nat → BitVec 64} {u : Fn} {C : Calls} {s0 : State}
    (hu : Setup img base callee u C s0) {ρ : Env} {st : St} {m : Mem} {s : State} {h pc : Nat} {p : Prog} {t : Head}
    (ht : u.heads[h]? = some t) (hj : jumpTo u.heads h pc st = .ok p) (hr : Rel u s0 ρ st m s)
    (hpc : s.pc = pcOf base t.pc) : Out u base C s0 0 ρ st.n m p s := by
  unfold jumpTo at hj
  rw [ht] at hj
  dsimp only at hj
  split at hj
  · cases hj
  · rename_i as has
    split at hj
    · rename_i hok
      cases hj
      left
      refine ⟨0, s, Nat.le_refl _, rfl, .inr ⟨h, argVals ρ as, m, ⟨t, ht, ?_, ⟨fun ρ' hρ => ?_, hr.zone⟩, hpc⟩, fun _ => rfl⟩⟩
      · rw [argVals_wd, argsFor_wd has]
      · have hcore := hr.core ρ (Agree.refl _ _)
        obtain ⟨hf, hn⟩ := hu.heads h t ht
        have hlen : as.length = t.params.length := by rw [← argsFor_wd has, List.length_map]
        have ha : ∀ (j : Nat) (w : Width) (e : E), as[j]? = some (w, e) → ρ' j = Val.mk w (e.ev ρ w) := by
          intro j w e hj
          have hlt : j < as.length := by
            rcases Nat.lt_or_ge j as.length with h | h
            · exact h
            · rw [List.getElem?_eq_none h] at hj; cases hj
          rw [hρ j (by omega)]
          simp only [envOf, argVals, List.getD_eq_getElem?_getD, List.getElem?_map, hj, Option.map_some, Option.getD_some]
        simp only [okHead, Bool.and_eq_true, beq_iff_eq] at hok
        obtain ⟨⟨⟨h1, h0⟩, h2⟩, h3⟩ := hok
        simp only [List.all_eq_true, List.mem_range] at h2 h3
        refine ⟨fun r hr31 => ⟨okRV_ok (h2 r hr31) (hcore.regs r hr31).1 ha, fun c => (hcore.regs r hr31).2.1 (okVec_held h0 (by omega) c), fun b c => absurd c (okVec_cap h0)⟩, fun c g hk => ?_, okVec_ok h0 hcore.vec ha, ?_, ?_, fun c hc => ?_, hcore.out, hcore.mapped⟩
        · rw [hf] at hk; cases hk
        · rw [h1]; exact hcore.sp
        · rw [h1]; exact hcore.spLe
        · have h4 := h3 c hc
          split at h4
          · rename_i v hv
            obtain ⟨⟨x, h5, h6⟩, h7, h8⟩ := hcore.cells _ (findCell_mem hv)
            exact ⟨⟨x, okRV_ok h4 h5 ha, h6⟩, h7, h8⟩
          · cases h4
    · cases hj

theorem key_of {k : Nat} (h : 64 ≤ k) (h' : k < 96) : vkey (BitVec.ofNat 5 (k - 64)) = k := by
  unfold vkey
  rw [BitVec.toNat_ofNat]
  omega

theorem rdK_ok {rbase : Nat → BitVec 64} {ρ : Env} {s0 : State} {bt : BitVec 64} {st : St} {s : State} (hr : RegsOk ρ s0 bt st.regs s rbase)
    (hv : VecOk ρ s0 st.regs s) {k : Nat} {w : Width} {e : E} (h : rdK st k w = some e) :
    ArgAt s k (Val.mk w (e.ev ρ w)) ∧ (k < 30 ∨ 64 ≤ k) := by
  unfold rdK at h
  split at h
  · rename_i hk
    refine ⟨?_, .inl hk⟩
    have h1 := rdE_ok hr h
    rw [readGpr_eq] at h1
    have h2 := congrArg (of64 w) h1
    rw [of64_zx, of64_zx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h2
    rw [← h2]
    cases w <;> simp only [ArgAt, Val.mk, keyReg_lt s (show k < 64 by omega), of64]
  · split at h
    · rename_i hk
      obtain ⟨h1, h2, rfl⟩ := hk
      refine ⟨?_, .inr h1⟩
      show keyReg s k = _
      rw [keyReg_ge s h1]
      exact rdD_ok hv h
    · cases h

theorem res_at {rbase : Nat → BitVec 64} {ρ : Env} {s0 : State} {bt : BitVec 64} {st : St} {s : State} (hr : RegsOk ρ s0 bt st.regs s rbase)
    (hv : VecOk ρ s0 st.regs s) {f : Bool} {w : Width} {e : E}
    (h : (if f then rdK st 64 w else rdE st 0#5 w) = some e) : ResAt s w (e.ev ρ w) f := by
  cases f
  · rw [ite_eq_right Bool.false_ne_true] at h
    have h1 := rdE_ok hr h
    rw [readGpr_eq] at h1
    have h2 := congrArg (of64 w) h1
    rw [of64_zx, of64_zx] at h2
    rw [← h2]
    cases w <;> rfl
  · rw [ite_eq_left rfl] at h
    have h1 := (rdK_ok hr hv h).1
    cases w <;> exact h1

theorem kept_ok {rbase : Nat → BitVec 64} {u : Fn} {ρ : Env} {s0 : State} {st : St} {s : State} (hcore : Core u ρ s0 st s rbase) {r : Nat}
    (h1 : getR st.regs r = .init r ∨ getR st.regs (r + 128) = .init r) :
    gpr s r = gpr s0 r ∧ (64 ≤ r → r < 96 → low64 s (r - 64) = low64 s0 (r - 64)) := by
  refine ⟨?_, fun h64 h96 => ?_⟩
  · by_cases h31 : r < 31
    · have h2 := hcore.regs r h31
      rcases h1 with h1 | h1
      · rw [h1] at h2
        exact h2.1.trans (keyReg_lt s0 (by omega))
      · exact h2.2.1 h1
    · rw [gpr_ge _ _ h31, gpr_ge _ _ h31]
  · have hkey : vkey (BitVec.ofNat 5 (r - 64)) = r := key_of h64 h96
    have h2 := hcore.vec (BitVec.ofNat 5 (r - 64))
    rw [hkey] at h2
    rcases h1 with h1 | h1
    · rw [h1] at h2
      exact h2.1
    · exact h2.2.1 h1

theorem ret_done {u : Fn} {s0 : State} {rbase : Nat → BitVec 64} {ρ : Env} {st : St} {m : Mem} {s : State} {pc : Nat} {rn : Reg} {p : Prog}
    {w : BitVec 32} (C : Calls) (h : retI u pc st rn = .ok p) (hr : Rel u s0 ρ st m s rbase) (hs : step s = execInstr s w (.ret rn)) :
    ∃ t, runN 1 s = some t ∧ ∃ r, Done u s0 t r ∧ ∀ F : Blocks u.sig.ret, p.run C F st.n ρ m = some r := by
  unfold retI at h
  split at h
  · cases h
  · rename_i h30
    split at h
    · cases h
    · rename_i hlr
      split at h
      · cases h
      · rename_i hsp
        split at h
        · cases h
        · rename_i hk
          split at h
          · rename_i e he
            cases h
            have hcore := hr.core ρ (Agree.refl _ _)
            simp only [ne_eq, Decidable.not_not] at h30 hlr hsp
            subst h30
            have kept (r : Nat) (hr' : r ∈ u.sig.keep) : getR st.regs r = .init r ∨ getR st.regs (r + 128) = .init r := by
              have h1 := List.find?_eq_none.1 hk r hr'
              simpa only [Bool.and_eq_true, bne_iff_ne, ne_eq, ← not_or, Decidable.not_not] using h1
            refine ⟨s.setPc (s.readGpr 30#5 .x), one hs, e.ev ρ u.sig.ret, ⟨?_, ?_⟩, fun _ => rfl⟩
            · have h1 := res_at hcore.regs hcore.vec he
              exact h1
            · refine ⟨?_, ?_, fun r hr' => ?_, fun r hr' h64 h96 => ?_, hcore.out, hcore.mapped⟩
              · have h1 := (hcore.regs 30 (by decide)).1
                rw [hlr] at h1
                exact (readGpr_eq s 30#5 .x).trans h1
              · show s.sp = s0.sp
                rw [hcore.sp, hsp]
                unfold bot bottom
                rw [BitVec.sub_add_cancel]
              · exact (kept_ok hcore (kept r hr')).1
              · exact (kept_ok hcore (kept r hr')).2 h64 h96
          · cases h

theorem ret_ok {img : Mem} {base : BitVec 64} {callee : Nat → BitVec 64} {u : Fn} {C : Calls} {s0 : State}
    (_ : Setup img base callee u C s0) {ρ : Env} {st : St} {m : Mem} {s : State} {pc : Nat} {rn : Reg} {p : Prog} {w : BitVec 32}
    (h : retI u pc st rn = .ok p) (hr : Rel u s0 ρ st m s) (hs : step s = execInstr s w (.ret rn)) :
    Out u base C s0 1 ρ st.n m p s := by
  obtain ⟨t, h1, h2⟩ := ret_done C h hr hs
  exact .inl ⟨1, t, Nat.le_refl _, h1, .inl h2⟩

theorem branch_inv {c : Cnd} {a b : Res} {p : Prog} (h : branch c a b = .ok p) :
    ∃ x y, a = .ok x ∧ b = .ok y ∧ p = .ite c x y := by
  unfold branch at h
  split at h
  · cases h; exact ⟨_, _, rfl, rfl, rfl⟩
  · cases h
  · cases h

end A64Run
