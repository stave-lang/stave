import A64Run.Bytes

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

def Agree (n : Nat) (ρ' ρ : Env) : Prop := ∀ i, i < n → ρ' i = ρ i

def bot (u : Fn) (s0 : State) : BitVec 64 := bottom s0.sp u.sig.depth

def CellOk (u : Fn) (ρ : Env) (s0 s : State) (c : Cell) (rbase : Nat → BitVec 64 := fun _ => 0#64) : Prop :=
  (∃ v : BitVec 64, RVok ρ s0 (bot u s0) c.rv v rbase ∧
    ∀ i, i < c.wd.bytes → s.mem (bot u s0 + BitVec.ofNat 64 (c.off + i)) = some (byteOf v i)) ∧
  c.off + c.wd.bytes ≤ u.sig.depth ∧ apart c.off c.wd.bytes u.lo u.size = true

structure Core (u : Fn) (ρ : Env) (s0 : State) (st : St) (s : State) (rbase : Nat → BitVec 64 := fun _ => 0#64) : Prop where
  regs : RegsOk ρ s0 (bot u s0) st.regs s rbase
  fl : FlagsOk ρ st.fl s
  vec : VecOk ρ s0 st.regs s
  sp : s.sp = bot u s0 + BitVec.ofNat 64 st.sp
  spLe : st.sp ≤ u.sig.depth
  cells : ∀ c, c ∈ st.cells → CellOk u ρ s0 s c rbase
  out : ∀ a, ¬ InStack s0.sp u.sig.depth a → s.mem a = s0.mem a
  mapped : ∀ a, (s0.mem a).isSome = true → (s.mem a).isSome = true

def ZoneOk (u : Fn) (s0 : State) (m : Mem) (s : State) : Prop :=
  ∀ o b, m o = some b → o.toNat < u.size ∧ s.mem (bot u s0 + BitVec.ofNat 64 u.lo + o) = some b

structure Rel (u : Fn) (s0 : State) (ρ : Env) (st : St) (m : Mem) (s : State) (rbase : Nat → BitVec 64 := fun _ => 0#64) : Prop where
  core : ∀ ρ', Agree st.n ρ' ρ → Core u ρ' s0 st s rbase
  zone : ZoneOk u s0 m s

structure World (u : Fn) (s0 : State) : Prop where
  spAl : s0.sp.toNat % 16 = 0
  stack : ∀ a, InStack s0.sp u.sig.depth a → (s0.mem a).isSome = true
  depthLt : u.sig.depth < 2 ^ 32
  depthAl : u.sig.depth % 16 = 0
  zoneLe : u.lo + u.size ≤ u.sig.depth
  exact : u.sig.exact = true → u.size = 0

theorem Agree.refl (n : Nat) (ρ : Env) : Agree n ρ ρ := fun _ _ => rfl

theorem Agree.set {n : Nat} {ρ ρ' : Env} {v : Val} (h : Agree (n + 1) ρ' (ρ.set n v)) : Agree n ρ' ρ ∧ ρ' n = v := by
  constructor
  · intro i hi
    rw [h i (by omega)]
    have : Nat.beq i n = false := Bool.eq_false_iff.2 fun c => by
      have := Nat.eq_of_beq_eq_true c
      omega
    simp [Env.set, this]
  · rw [h n (by omega)]
    simp [Env.set]

theorem getR_filter (q : Nat → Bool) (rs : List (Nat × RV)) (k : Nat) :
    getR (rs.filter fun p => q p.1) k = if q k = true then getR rs k else .init k := by
  induction rs with
  | nil => simp [getR]
  | cons p t ih =>
    obtain ⟨a, b⟩ := p
    by_cases ha : q a = true
    · rw [List.filter_cons_of_pos (by exact ha)]
      show (if a = k then b else getR _ k) = if q k = true then (if a = k then b else getR t k) else _
      by_cases hk : a = k
      · subst hk
        simp [ha]
      · rw [ite_eq_right hk, ite_eq_right hk, ih]
    · rw [List.filter_cons_of_neg (by exact ha), ih]
      show _ = if q k = true then (if a = k then b else getR t k) else _
      by_cases hk : a = k
      · subst hk
        rw [ite_eq_right ha, ite_eq_right ha]
      · rw [ite_eq_right hk]

theorem getR_putR (rs : List (Nat × RV)) (r : Nat) (v : RV) (k : Nat) (h31 : r ≠ 31) :
    getR (putR rs r v) k = if k = r then v else if k = r + 128 ∨ k = r + 256 then .init k else getR rs k := by
  unfold putR
  rw [ite_eq_right h31]
  show (if r = k then v else getR _ k) = _
  by_cases hk : k = r
  · rw [ite_eq_left hk.symm, ite_eq_left hk]
  · rw [ite_eq_right (fun c => hk c.symm), ite_eq_right hk, getR_filter fun a => a != r && a != r + 128 && a != r + 256]
    by_cases h2 : k = r + 128
    · simp [h2]
    · by_cases h3 : k = r + 256
      · simp [h3]
      · simp [hk, h2, h3]

theorem getR_put (rs : List (Nat × RV)) (r : Nat) (v : RV) (k : Nat) (hk : k < 128) :
    getR (putR rs r v) k = if k = r ∧ r ≠ 31 then v else getR rs k := by
  by_cases h31 : r = 31
  · simp [putR, h31]
  · rw [getR_putR _ _ _ _ h31, ite_eq_right (show ¬ (k = r + 128 ∨ k = r + 256) by omega)]
    simp [h31]

theorem getR_held (rs : List (Nat × RV)) (r : Nat) (v : RV) (k : Nat) (hr : r < 128) (h : getR (putR rs r v) (k + 128) = .init k) :
    getR rs (k + 128) = .init k ∧ (k = r → r = 31) := by
  by_cases h31 : r = 31
  · unfold putR at h
    rw [ite_eq_left h31] at h
    exact ⟨h, fun _ => h31⟩
  · rw [getR_putR _ _ _ _ h31, ite_eq_right (by omega)] at h
    split at h
    · simp only [RV.init.injEq] at h
      omega
    · exact ⟨h, fun c => by omega⟩

theorem getR_cap (rs : List (Nat × RV)) (r : Nat) (v : RV) (k b : Nat) (hr : r < 128) (h : getR (putR rs r v) (k + 256) = .low (.lit b)) :
    getR rs (k + 256) = .low (.lit b) ∧ (k = r → r = 31) := by
  by_cases h31 : r = 31
  · unfold putR at h
    rw [ite_eq_left h31] at h
    exact ⟨h, fun _ => h31⟩
  · rw [getR_putR _ _ _ _ h31, ite_eq_right (by omega)] at h
    split at h
    · cases h
    · exact ⟨h, fun c => by omega⟩

theorem gpr_nzcv (s : State) (f : Nzcv) (r : Nat) : gpr (s.setNzcv f) r = gpr s r := rfl

theorem gpr_pc (s : State) (p : BitVec 64) (r : Nat) : gpr (s.setPc p) r = gpr s r := rfl

theorem write_sp (s : State) (r : Reg) (w : Width) (v : BitVec 64) : (s.writeGpr r w v).sp = s.sp := by
  unfold State.writeGpr
  split <;> rfl

theorem write_mem (s : State) (r : Reg) (w : Width) (v : BitVec 64) : (s.writeGpr r w v).mem = s.mem := by
  unfold State.writeGpr
  split <;> rfl

theorem write_pc (s : State) (r : Reg) (w : Width) (v : BitVec 64) : (s.writeGpr r w v).pc = s.pc := by
  unfold State.writeGpr
  split <;> rfl

theorem write_vregs (s : State) (r : Reg) (w : Width) (v : BitVec 64) : (s.writeGpr r w v).vregs = s.vregs := by
  unfold State.writeGpr
  split <;> rfl

theorem VecOk.keep {ρ : Env} {s0 : State} {regs regs' : List (Nat × RV)} {s s' : State} (h : VecOk ρ s0 regs s) (hs : s'.vregs = s.vregs)
    (hr : ∀ r : Reg, getR regs' (vkey r) = getR regs (vkey r) ∧
      (getR regs' (vkey r + 128) = .init (vkey r) → getR regs (vkey r + 128) = .init (vkey r)) ∧
      ∀ k, getR regs' (vkey r + 256) = .low (.lit k) → getR regs (vkey r + 256) = .low (.lit k)) : VecOk ρ s0 regs' s' := by
  intro r
  rw [(hr r).1]
  refine And.imp_right (And.imp (fun (h : _ → _) c => h ((hr r).2.1 c)) fun (h : ∀ _, _ → _) k c => h k ((hr r).2.2 k c)) ?_
  have := h r
  unfold vreg at this ⊢
  rw [hs]
  exact this

theorem VecOk.put {ρ : Env} {s0 : State} {regs : List (Nat × RV)} {s s' : State} (h : VecOk ρ s0 regs s) (hs : s'.vregs = s.vregs) (rd : Reg) (rv : RV) :
    VecOk ρ s0 (putR regs rd.toNat rv) s' := by
  have := rd.isLt
  refine h.keep hs fun r => ⟨?_, fun c => (getR_held _ _ _ _ (by omega) c).1, fun _ c => (getR_cap _ _ _ _ _ (by omega) c).1⟩
  rw [getR_put _ _ _ _ (by unfold vkey; omega), ite_eq_right]
  unfold vkey
  omega

theorem VecOk.set {ρ : Env} {s0 : State} {regs : List (Nat × RV)} {s s' : State} (h : VecOk ρ s0 regs s) (rd : Reg) {rv : RV} {v : BitVec 128}
    (hs : ∀ r : Reg, vreg s' r = if r.toNat = rd.toNat then v else vreg s r) (hv : VOk ρ s0 rv v) :
    VecOk ρ s0 (putR regs (vkey rd) rv) s' := by
  intro r
  rw [getR_put _ _ _ _ (by unfold vkey; omega), hs r]
  by_cases he : r.toNat = rd.toNat
  · rw [ite_eq_left ⟨by unfold vkey; omega, by unfold vkey; omega⟩, ite_eq_left he]
    refine ⟨hv, fun c => ?_, fun k c => ?_⟩
    · have := (getR_held _ _ _ _ (by unfold vkey; omega) c).2 (by unfold vkey; omega)
      unfold vkey at this
      omega
    · have := (getR_cap _ _ _ _ _ (by unfold vkey; omega) c).2 (by unfold vkey; omega)
      unfold vkey at this
      omega
  · rw [ite_eq_right (by unfold vkey; omega), ite_eq_right he]
    exact ⟨(h r).1, fun c => (h r).2.1 (getR_held _ _ _ _ (by unfold vkey; omega) c).1,
      fun k c => (h r).2.2 k (getR_cap _ _ _ _ _ (by unfold vkey; omega) c).1⟩

theorem Core.of_same {u : Fn} {ρ : Env} {s0 : State} {rbase : Nat → BitVec 64} {st st' : St} {s s' : State}
    (h : Core u ρ s0 st s rbase)
    (hr : RegsOk ρ s0 (bot u s0) st'.regs s' rbase) (hf : FlagsOk ρ st'.fl s') (hv : VecOk ρ s0 st'.regs s')
    (hsp : s'.sp = bot u s0 + BitVec.ofNat 64 st'.sp) (hle : st'.sp ≤ u.sig.depth)
    (hm : s'.mem = s.mem) (hc : st'.cells = st.cells) : Core u ρ s0 st' s' rbase where
  regs := hr
  fl := hf
  vec := hv
  sp := hsp
  spLe := hle
  cells := by
    intro c hc'
    rw [hc] at hc'
    obtain ⟨⟨v, h1, h2⟩, h3, h4⟩ := h.cells c hc'
    exact ⟨⟨v, h1, fun i hi => by rw [hm]; exact h2 i hi⟩, h3, h4⟩
  out := fun a ha => by rw [hm]; exact h.out a ha
  mapped := fun a ha => by rw [hm]; exact h.mapped a ha

theorem Core.pc {u : Fn} {ρ : Env} {s0 : State} {rbase : Nat → BitVec 64} {st : St} {s : State}
    (h : Core u ρ s0 st s rbase) (p : BitVec 64) :
    Core u ρ s0 st (s.setPc p) rbase :=
  h.of_same h.regs h.fl h.vec h.sp h.spLe rfl rfl

theorem Rel.pc {u : Fn} {s0 : State} {rbase : Nat → BitVec 64} {ρ : Env} {st : St} {m : Mem} {s : State}
    (h : Rel u s0 ρ st m s rbase) (p : BitVec 64) :
    Rel u s0 ρ st m (s.setPc p) rbase :=
  ⟨fun ρ' hρ => (h.core ρ' hρ).pc p, h.zone⟩

theorem ZoneOk.of_mem {u : Fn} {s0 : State} {m : Mem} {s s' : State} (h : ZoneOk u s0 m s) (hm : s'.mem = s.mem) :
    ZoneOk u s0 m s' := by
  intro o b ho
  rw [hm]
  exact h o b ho

def wrt (s : State) (v : VI) (x : BitVec v.w.bits) (nz : Nzcv) : State :=
  (s.writeGpr v.rd v.w (zx v.w x)).setNzcv nz

theorem wrt_keep (s : State) (rd : Reg) (w : Width) (r : Rhs) (x : BitVec w.bits) (v : BitVec 64)
    (h : State.maskWidth w v = zx w x) : s.writeGpr rd w v = wrt s ⟨rd, w, r, .keep⟩ x s.nzcv := by
  unfold wrt
  rw [← write_nzcv s rd w (zx w x), ← h, write_mask]
  rfl

theorem gpr_wrt (s : State) (v : VI) (x : BitVec v.w.bits) (nz : Nzcv) (k : Nat) :
    gpr (wrt s v x nz) k = if k = v.rd.toNat ∧ k < 31 then zx v.w x else gpr s k := by
  unfold wrt
  rw [gpr_nzcv, gpr_write, mask_zx]

theorem regs_put {ρ : Env} {s0 : State} {bt : BitVec 64} {rbase : Nat → BitVec 64} {regs : List (Nat × RV)} {s s' : State} {rd : Reg} {rv : RV}
    {x : BitVec 64} (h : RegsOk ρ s0 bt regs s rbase) (hx : rd ≠ 31#5 → RVok ρ s0 bt rv x rbase)
    (hs : ∀ k, gpr s' k = if k = rd.toNat ∧ k < 31 then x else gpr s k) :
    RegsOk ρ s0 bt (putR regs rd.toNat rv) s' rbase := by
  intro k hk
  have hlt := rd.isLt
  refine ⟨?_, fun c => ?_, fun b c => ?_⟩
  rotate_left
  · obtain ⟨h1, h2⟩ := getR_held _ _ _ _ (by omega) c
    rw [hs k, ite_eq_right (fun e => by have := h2 e.1; omega)]
    exact (h k hk).2.1 h1
  · obtain ⟨h1, h2⟩ := getR_cap _ _ _ _ _ (by omega) c
    rw [hs k, ite_eq_right (fun e => by have := h2 e.1; omega)]
    exact (h k hk).2.2 b h1
  rw [getR_put _ _ _ _ (by omega), hs k]
  by_cases h1 : k = rd.toNat
  · subst h1
    have h2 : rd.toNat ≠ 31 := by omega
    have h3 : rd ≠ 31#5 := fun c => h2 (by rw [c]; rfl)
    simp only [hk, h2, ne_eq, not_false_eq_true, and_self, ite_true]
    exact hx h3
  · simp only [h1, false_and, ite_false]
    exact (h k hk).1

theorem regs_vec {ρ : Env} {s0 : State} {bt : BitVec 64} {rbase : Nat → BitVec 64} {regs : List (Nat × RV)} {s s' : State}
    (h : RegsOk ρ s0 bt regs s rbase) (rd : Reg)
    {rv : RV} (hs : ∀ k, gpr s' k = gpr s k) : RegsOk ρ s0 bt (putR regs (vkey rd) rv) s' rbase := by
  intro k hk
  rw [hs k, getR_put _ _ _ _ (by omega), ite_eq_right (by unfold vkey; omega)]
  exact ⟨(h k hk).1, fun c => (h k hk).2.1 (getR_held _ _ _ _ (by unfold vkey; omega) c).1,
    fun b c => (h k hk).2.2 b (getR_cap _ _ _ _ _ (by unfold vkey; omega) c).1⟩

theorem capR_at (regs : List (Nat × RV)) (rd : Reg) (c : Option Nat) (k : Nat) (hk : k < 256 ∨ 287 < k) : getR (capR regs rd.toNat c) k = getR regs k := by
  have := rd.isLt
  unfold capR
  split
  · split
    · rfl
    · show (if rd.toNat + 256 = k then _ else getR regs k) = _
      rw [ite_eq_right (by omega)]
  · rfl

theorem regs_cap {ρ : Env} {s0 : State} {bt : BitVec 64} {rbase : Nat → BitVec 64} {regs : List (Nat × RV)} {s : State}
    (h : RegsOk ρ s0 bt regs s rbase) {rd : Reg} {c : Option Nat}
    (hc : ∀ b, c = some b → rd.toNat < 31 → (gpr s rd.toNat).toNat < 2 ^ b) : RegsOk ρ s0 bt (capR regs rd.toNat c) s rbase := by
  intro k hk
  rw [capR_at _ _ _ _ (by omega), capR_at _ _ _ _ (by omega)]
  refine ⟨(h k hk).1, (h k hk).2.1, fun b e => ?_⟩
  unfold capR at e
  split at e
  · rename_i b'
    split at e
    · exact (h k hk).2.2 b e
    · rename_i h31
      have e' : (if rd.toNat + 256 = k + 256 then RV.low (.lit b') else getR regs (k + 256)) = .low (.lit b) := e
      split at e'
      · rename_i he
        have hk' : k = rd.toNat := by omega
        cases e'
        rw [hk']
        exact hc _ rfl (by omega)
      · exact (h k hk).2.2 b e'
  · exact (h k hk).2.2 b e

theorem capOf_ok {ρ : Env} {w : Width} {r : Rhs} {b : Nat} (h : capOf w r = some b) : (zx w (r.ev ρ w)).toNat < 2 ^ b := by
  unfold capOf at h
  split at h
  · rename_i e k
    split at h
    · rename_i hk
      cases h
      show ((e.ev ρ .x) >>> k).toNat < _
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have h1 : (e.ev ρ .x).toNat < 2 ^ 64 := (e.ev ρ .x).isLt
      by_cases h64 : k ≤ 64
      · refine Nat.div_lt_of_lt_mul ?_
        rw [← Nat.pow_add, show k + (64 - k) = 64 by omega]
        exact h1
      · rw [Nat.div_eq_of_lt (Nat.lt_trans h1 (Nat.pow_lt_pow_right (by decide) (by omega)))]
        exact Nat.two_pow_pos _
    · cases h
  · cases h

theorem atom_ev {ρ : Env} {w : Width} {e : E} (h : e.atom w = true) (x : BitVec w.bits) (hx : x = e.ev ρ w) :
    zx w x = e.ev ρ .x ∧ (zx w x).setWidth 32 = e.ev ρ .w := by
  subst hx
  cases w with
  | w =>
    refine ⟨?_, of64_zx .w _⟩
    refine (isW_ev ρ e ?_).symm
    cases e with
    | lit n => simpa [E.atom, E.isW] using h
    | var k i => cases k <;> first | rfl | cases h
    | _ => cases h
  | x =>
    refine ⟨rfl, ?_⟩
    cases e with
    | lit n => exact of64_lit .w n
    | var k i =>
      cases k
      · exact of64_zx .w _
      · rfl
    | _ => cases h

theorem ruleFlags {ρ : Env} {st : St} {s : State} {v : VI} {nz : Nzcv} (hf : FlagsOk ρ st.fl s) (h : FlOk ρ s v nz)
    (e : E) (he : v.fl.isLog = true → e.ev ρ v.w = v.r.ev ρ v.w) : FlagsNz ρ (flOf st v.w e v.fl) nz := by
  unfold FlOk at h
  cases hfl : v.fl with
  | keep =>
    rw [hfl] at h
    show FlagsNz ρ st.fl nz
    rw [h]
    exact hf
  | sub a b => rw [hfl] at h; exact flags_of (fun _ => h) (fun _ _ => by simp [flOf])
  | add a b => rw [hfl] at h; exact flags_of (fun _ => h) (fun _ _ => by simp [flOf])
  | log =>
    rw [hfl] at h he
    refine flags_of (fun _ => ?_) (fun _ _ => by simp [flOf])
    show nz = logFlags (e.ev ρ v.w)
    rw [he rfl]
    exact h
  | set f =>
    rw [hfl] at h
    exact h

theorem map_ok {f : Prog → Prog} {r : Res} {p : Prog} (h : r.map f = .ok p) : ∃ q, r = .ok q ∧ p = f q := by
  cases r with
  | ok q => cases h; exact ⟨q, rfl, rfl⟩
  | error e => cases h

theorem Agree.put (n : Nat) (ρ : Env) (v : Val) : Agree n (ρ.set n v) ρ := by
  intro i hi
  have : Nat.beq i n = false := Bool.eq_false_iff.2 fun c => by
    have := Nat.eq_of_beq_eq_true c
    omega
  simp [Env.set, this]

theorem commit_grow {u : Fn} {s0 : State} {rbase : Nat → BitVec 64} {ρ : Env} {st : St} {m : Mem} {s s' : State} {v : VI} {k : St → Res} {p : Prog}
    (h : commit st v k = .ok p) (hr : Rel u s0 ρ st m s rbase)
    (H : ∀ ρ', Agree st.n ρ' ρ → ∃ nz, s' = wrt s v (v.r.ev ρ' v.w) nz ∧ FlOk ρ' s v nz) :
    ∃ st' ρ' p', k st' = .ok p' ∧ Rel u s0 ρ' st' m s' rbase ∧ (Agree st.n ρ' ρ ∧ st.n ≤ st'.n) ∧ ∀ {rw : Width} (C : Calls) (F : Blocks rw) (m : Mem),
      p.run C F st.n ρ m = p'.run C F st'.n ρ' m := by
  have hmem : s'.mem = s.mem := by
    obtain ⟨nz, rfl, _⟩ := H ρ (Agree.refl _ _)
    exact write_mem _ _ _ _
  have hsp : s'.sp = s.sp := by
    obtain ⟨nz, rfl, _⟩ := H ρ (Agree.refl _ _)
    exact write_sp _ _ _ _
  have hvr : s'.vregs = s.vregs := by
    obtain ⟨nz, rfl, _⟩ := H ρ (Agree.refl _ _)
    exact write_vregs _ _ _ _
  unfold commit at h
  split at h
  · rename_i hc
    refine ⟨_, ρ, p, h, ⟨fun ρ' hρ => ?_, hr.zone.of_mem hmem⟩, ⟨Agree.refl _ _, Nat.le_refl _⟩, fun _ _ _ => rfl⟩
    have hcore := hr.core ρ' hρ
    obtain ⟨nz, h1, h2⟩ := H ρ' hρ
    refine hcore.of_same ?_ ?_ (hcore.vec.keep hvr fun _ => ⟨rfl, id, fun _ => id⟩) (hsp.trans hcore.sp) hcore.spLe hmem rfl
    · intro r hr31
      have : gpr s' r = gpr s r := by
        rw [h1, gpr_wrt, ite_eq_right]
        rintro ⟨h3, h4⟩
        rw [hc.1] at h3
        exact absurd h3 (by change r ≠ 31; omega)
      rw [this]
      exact hcore.regs r hr31
    · rw [h1]
      exact ruleFlags hcore.fl h2 _ (fun c => by rw [hc.2] at c; cases c)
  · dsimp only at h
    split at h
    · rename_i e he
      refine ⟨_, ρ, p, h, ⟨fun ρ' hρ => ?_, hr.zone.of_mem hmem⟩, ⟨Agree.refl _ _, Nat.le_refl _⟩, fun _ _ _ => rfl⟩
      have hcore := hr.core ρ' hρ
      obtain ⟨nz, h1, h2⟩ := H ρ' hρ
      have hat : e.atom v.w = true ∧ v.r.ev ρ' v.w = e.ev ρ' v.w := by
        have h3 := rhsSimp_ev ρ' v.r v.w
        unfold Rhs.atom? at he
        split at he
        · rename_i e' heq
          split at he
          · rename_i ha
            cases he
            rw [heq] at h3
            exact ⟨ha, h3.symm⟩
          · cases he
        · cases he
      refine hcore.of_same ?_ ?_ (hcore.vec.put hvr _ _) (hsp.trans hcore.sp) hcore.spLe hmem rfl
      · refine regs_put (x := zx v.w (v.r.ev ρ' v.w)) hcore.regs (fun _ => ?_) (fun k => ?_)
        · exact atom_ev hat.1 _ hat.2
        · rw [h1, gpr_wrt]
      · rw [h1]
        exact ruleFlags hcore.fl h2 _ (fun _ => hat.2.symm)
    · obtain ⟨q, hq, rfl⟩ := map_ok h
      refine ⟨_, ρ.set st.n (Val.mk v.w (v.r.ev ρ v.w)), q, hq, ⟨fun ρ' hρ => ?_, hr.zone.of_mem hmem⟩, ⟨Agree.put _ _ _, Nat.le_succ _⟩, fun C F m => ?_⟩
      · obtain ⟨hag, hn⟩ := Agree.set hρ
        have hcore := hr.core ρ' hag
        obtain ⟨nz, h1, h2⟩ := H ρ' hag
        obtain ⟨nz', h1', h2'⟩ := H ρ (Agree.refl _ _)
        have hvar : (E.var v.w st.n).ev ρ' v.w = v.r.ev ρ v.w := by
          have : ∀ (w : Width) (x : BitVec w.bits), ρ' st.n = Val.mk w x → (E.var w st.n).ev ρ' w = x := by
            intro w x hx
            cases w <;> simp only [E.ev, hx, Val.mk, Val.at32, Val.at64, of32, of64]
          exact this _ _ hn
        have hnz : nz' = nz := by
          have := congrArg State.nzcv (h1'.symm.trans h1)
          exact this
        refine hcore.of_same ?_ ?_ ((hcore.vec.put hvr v.rd (.full (.var v.w st.n))).keep rfl fun r => ?_) (hsp.trans hcore.sp) hcore.spLe hmem rfl
        rotate_right
        · dsimp only
          have := v.rd.isLt
          refine ⟨capR_at _ _ _ _ (by unfold vkey; omega), fun c => ?_, fun k c => ?_⟩
          · rwa [capR_at _ _ _ _ (by unfold vkey; omega)] at c
          · rwa [capR_at _ _ _ _ (by unfold vkey; omega)] at c
        · refine regs_cap (regs_put (x := zx v.w (v.r.ev ρ v.w)) hcore.regs (fun _ => ?_) (fun k => ?_)) fun b hb hlt => ?_
          rotate_right
          · rw [h1', gpr_wrt, ite_eq_left ⟨rfl, hlt⟩, ← rhsSimp_ev]
            exact capOf_ok hb
          · refine atom_ev ?_ _ hvar.symm
            cases hw : v.w <;> simp [E.atom]
          · rw [h1', gpr_wrt]
        · rw [h1]
          show FlagsNz _ _ nz
          by_cases hl : v.fl.isLog = true
          · have hfl : v.fl = .log := by
              cases hfl : v.fl <;> rw [hfl] at hl <;> first | rfl | cases hl
            rw [hfl]
            refine flags_of (fun _ => ?_) (fun _ _ => by simp [flOf])
            show nz = logFlags _
            rw [hvar, ← hnz]
            unfold FlOk at h2'
            rw [hfl] at h2'
            exact h2'
          · exact ruleFlags hcore.fl h2 _ (fun c => absurd c hl)
      · show q.run C F (st.n + 1) (ρ.set st.n (Val.mk v.w ((v.r.simp v.w).ev ρ v.w))) m = _
        rw [rhsSimp_ev]

theorem commit_ok {u : Fn} {s0 : State} {rbase : Nat → BitVec 64} {ρ : Env} {st : St} {m : Mem} {s s' : State} {v : VI} {k : St → Res} {p : Prog}
    (h : commit st v k = .ok p) (hr : Rel u s0 ρ st m s rbase)
    (H : ∀ ρ', Agree st.n ρ' ρ → ∃ nz, s' = wrt s v (v.r.ev ρ' v.w) nz ∧ FlOk ρ' s v nz) :
    ∃ st' ρ' p', k st' = .ok p' ∧ Rel u s0 ρ' st' m s' rbase ∧ ∀ {rw : Width} (C : Calls) (F : Blocks rw) (m : Mem),
      p.run C F st.n ρ m = p'.run C F st'.n ρ' m := by
  obtain ⟨st', ρ', p', h1, h2, _, h3⟩ := commit_grow h hr H
  exact ⟨st', ρ', p', h1, h2, h3⟩

def isRo : RV → Bool
  | .roPage .. => true
  | .ro .. => true
  | _ => false

def eraseRoRV (v : RV) : RV := if isRo v then .junk else v

def eraseRoRegs (rs : List (Nat × RV)) : List (Nat × RV) :=
  rs.map fun (k, v) => (k, eraseRoRV v)

def eraseRoCells (cs : List Cell) : List Cell :=
  cs.map fun c => { c with rv := eraseRoRV c.rv }

def eraseRoSt (st : St) : St :=
  { st with regs := eraseRoRegs st.regs, cells := eraseRoCells st.cells }

theorem getR_eraseRoRegs (rs : List (Nat × RV)) (k : Nat) :
    getR (eraseRoRegs rs) k = eraseRoRV (getR rs k) := by
  induction rs with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨a, b⟩ := p
    simp only [eraseRoRegs, List.map_cons, getR]
    split
    · rfl
    · exact ih

theorem rvok_rbase_irrel {ρ : Env} {s0 : State} {bt : BitVec 64} {rb1 rb2 : Nat → BitVec 64} {rv : RV} {x : BitVec 64}
    (hno : isRo rv = false) (h : RVok ρ s0 bt rv x rb1) : RVok ρ s0 bt rv x rb2 := by
  cases rv <;> simp only [isRo, Bool.true_eq_false] at hno <;> exact h

theorem eraseRo_rvok {ρ : Env} {s0 : State} {bt : BitVec 64} {rb : Nat → BitVec 64} {rv : RV} {x : BitVec 64}
    (h : RVok ρ s0 bt rv x rb) : RVok ρ s0 bt (eraseRoRV rv) x (fun _ => 0#64) := by
  cases rv <;> first | trivial | exact h

theorem eraseRo_regsOk {ρ : Env} {s0 : State} {bt : BitVec 64} {rb : Nat → BitVec 64} {rs : List (Nat × RV)} {s : State}
    (h : RegsOk ρ s0 bt rs s rb) : RegsOk ρ s0 bt (eraseRoRegs rs) s (fun _ => 0#64) := by
  intro r hr
  have ⟨h1, h2, h3⟩ := h r hr
  refine ⟨?_, ?_, ?_⟩
  · rw [getR_eraseRoRegs]; exact eraseRo_rvok h1
  · intro c
    rw [getR_eraseRoRegs] at c
    apply h2
    cases hq : getR rs (r + 128) <;> rw [hq] at c <;> simp only [eraseRoRV, isRo, ite_true, ite_false, Bool.false_eq_true] at c <;> first | exact c | cases c
  · intro b c
    rw [getR_eraseRoRegs] at c
    apply h3 b
    cases hq : getR rs (r + 256) <;> rw [hq] at c <;> simp only [eraseRoRV, isRo, ite_true, ite_false, Bool.false_eq_true] at c <;> first | exact c | cases c

theorem eraseRo_vecOk {ρ : Env} {s0 : State} {rs : List (Nat × RV)} {s : State}
    (h : VecOk ρ s0 rs s) : VecOk ρ s0 (eraseRoRegs rs) s := by
  intro r
  have ⟨h1, h2, h3⟩ := h r
  refine ⟨?_, ?_, ?_⟩
  · rw [getR_eraseRoRegs]
    cases hq : getR rs (vkey r) <;> rw [hq] at h1 <;> first | exact h1 | trivial
  · intro c
    rw [getR_eraseRoRegs] at c
    apply h2
    cases hq : getR rs (vkey r + 128) <;> rw [hq] at c <;> simp only [eraseRoRV, isRo, ite_true, ite_false, Bool.false_eq_true] at c <;> first | exact c | cases c
  · intro k c
    rw [getR_eraseRoRegs] at c
    apply h3 k
    cases hq : getR rs (vkey r + 256) <;> rw [hq] at c <;> simp only [eraseRoRV, isRo, ite_true, ite_false, Bool.false_eq_true] at c <;> first | exact c | cases c

theorem eraseRo_core {u : Fn} {ρ : Env} {s0 : State} {rb : Nat → BitVec 64} {st : St} {s : State}
    (h : Core u ρ s0 st s rb) : Core u ρ s0 (eraseRoSt st) s (fun _ => 0#64) where
  regs := eraseRo_regsOk h.regs
  fl := h.fl
  vec := eraseRo_vecOk h.vec
  sp := h.sp
  spLe := h.spLe
  cells := by
    intro c hc
    simp only [eraseRoSt, eraseRoCells, List.mem_map] at hc
    obtain ⟨c0, h0, rfl⟩ := hc
    obtain ⟨⟨v, h1, h2⟩, h3, h4⟩ := h.cells c0 h0
    exact ⟨⟨v, eraseRo_rvok h1, h2⟩, h3, h4⟩
  out := h.out
  mapped := h.mapped

theorem eraseRo_rel {u : Fn} {s0 : State} {rb : Nat → BitVec 64} {ρ : Env} {st : St} {m : Mem} {s : State}
    (h : Rel u s0 ρ st m s rb) : Rel u s0 ρ (eraseRoSt st) m s (fun _ => 0#64) :=
  ⟨fun ρ' hρ => eraseRo_core (h.core ρ' hρ), h.zone⟩

theorem liftRo_regsOk {ρ : Env} {s0 : State} {bt : BitVec 64} {rb : Nat → BitVec 64} {rs rs' : List (Nat × RV)} {s s' : State}
    (h0 : RegsOk ρ s0 bt rs s rb) (h1 : RegsOk ρ s0 bt (eraseRoRegs rs') s' (fun _ => 0#64))
    (hro : ∀ r, r < 31 → isRo (getR rs' r) = true → getR rs' r = getR rs r ∧ gpr s' r = gpr s r) :
    RegsOk ρ s0 bt rs' s' rb := by
  intro r hr
  have ⟨g1, g2, g3⟩ := h1 r hr
  refine ⟨?_, ?_, ?_⟩
  · cases hq : isRo (getR rs' r)
    · rw [getR_eraseRoRegs, eraseRoRV, hq] at g1
      simp only [Bool.false_eq_true, ite_false] at g1
      exact rvok_rbase_irrel hq g1
    · obtain ⟨e1, e2⟩ := hro r hr hq
      rw [e1, e2]
      exact (h0 r hr).1
  · intro c
    apply g2
    rw [getR_eraseRoRegs, c]
    rfl
  · intro b c
    apply g3 b
    rw [getR_eraseRoRegs, c]
    rfl

theorem liftRo_vecOk {ρ : Env} {s0 : State} {rs' : List (Nat × RV)} {s' : State}
    (h1 : VecOk ρ s0 (eraseRoRegs rs') s') (hno : ∀ r : Reg, isRo (getR rs' (vkey r)) = false) :
    VecOk ρ s0 rs' s' := by
  intro r
  have ⟨g1, g2, g3⟩ := h1 r
  refine ⟨?_, ?_, ?_⟩
  · rw [getR_eraseRoRegs, eraseRoRV, hno r] at g1
    exact g1
  · intro c
    apply g2
    rw [getR_eraseRoRegs, c]
    rfl
  · intro k c
    apply g3 k
    rw [getR_eraseRoRegs, c]
    rfl

theorem liftRo_core {u : Fn} {ρ : Env} {s0 : State} {rb : Nat → BitVec 64} {st st' : St} {s s' : State}
    (h0 : Core u ρ s0 st s rb) (h1 : Core u ρ s0 (eraseRoSt st') s' (fun _ => 0#64))
    (hro : ∀ r, r < 31 → isRo (getR st'.regs r) = true → getR st'.regs r = getR st.regs r ∧ gpr s' r = gpr s r)
    (hvec : ∀ r : Reg, isRo (getR st'.regs (vkey r)) = false)
    (hcells : ∀ c, c ∈ st'.cells → isRo c.rv = true → CellOk u ρ s0 s' c rb) :
    Core u ρ s0 st' s' rb where
  regs := liftRo_regsOk h0.regs h1.regs hro
  fl := h1.fl
  vec := liftRo_vecOk h1.vec hvec
  sp := h1.sp
  spLe := h1.spLe
  cells := by
    intro c hc
    cases hq : isRo c.rv
    · have hmem : { c with rv := eraseRoRV c.rv } ∈ (eraseRoSt st').cells :=
        List.mem_map.2 ⟨c, hc, rfl⟩
      obtain ⟨⟨v, g1, g2⟩, g3, g4⟩ := h1.cells _ hmem
      simp only [eraseRoRV, hq, Bool.false_eq_true, ite_false] at g1
      exact ⟨⟨v, rvok_rbase_irrel hq g1, g2⟩, g3, g4⟩
    · exact hcells c hc hq
  out := h1.out
  mapped := h1.mapped

end A64Run
