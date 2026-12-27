import A64Run.Bytes

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

def Agree (n : Nat) (ρ' ρ : Env) : Prop := ∀ i, i < n → ρ' i = ρ i

def bot (u : Fn) (s0 : State) : BitVec 64 := bottom s0.sp u.sig.depth

def CellOk (u : Fn) (ρ : Env) (s0 s : State) (c : Cell) : Prop :=
  (∃ v : BitVec 64, RVok ρ s0 (bot u s0) c.rv v ∧
    ∀ i, i < bytesOf c.wd → s.mem (bot u s0 + BitVec.ofNat 64 (c.off + i)) = some (byteOf v i)) ∧
  c.off + bytesOf c.wd ≤ u.sig.depth ∧ apart c.off (bytesOf c.wd) u.lo u.size = true

structure Core (u : Fn) (ρ : Env) (s0 : State) (st : St) (s : State) : Prop where
  regs : RegsOk ρ s0 (bot u s0) st.regs s
  fl : FlagsOk ρ st.fl s
  vec : VecOk ρ s0 st.regs s
  sp : s.sp = bot u s0 + BitVec.ofNat 64 st.sp
  spLe : st.sp ≤ u.sig.depth
  cells : ∀ c, c ∈ st.cells → CellOk u ρ s0 s c
  out : ∀ a, ¬ InStack s0.sp u.sig.depth a → s.mem a = s0.mem a
  mapped : ∀ a, (s0.mem a).isSome = true → (s.mem a).isSome = true

def ZoneOk (u : Fn) (s0 : State) (m : Mem) (s : State) : Prop :=
  ∀ o b, m o = some b → o.toNat < u.size ∧ s.mem (bot u s0 + BitVec.ofNat 64 u.lo + o) = some b

structure Rel (u : Fn) (s0 : State) (ρ : Env) (st : St) (m : Mem) (s : State) : Prop where
  core : ∀ ρ', Agree st.n ρ' ρ → Core u ρ' s0 st s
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

theorem getR_put (rs : List (Nat × RV)) (r : Nat) (v : RV) (k : Nat) :
    getR (putR rs r v) k = if k = r ∧ r ≠ 31 then v else getR rs k := by
  unfold putR
  by_cases h31 : r = 31
  · simp [h31]
  · simp only [h31, ite_false, ne_eq, not_false_eq_true, and_true]
    by_cases hk : k = r
    · subst hk
      simp [getR]
    · have hk' : r ≠ k := fun c => hk c.symm
      simp only [getR, hk, hk', ite_false]
      induction rs with
      | nil => rfl
      | cons p t ih =>
        obtain ⟨a, b⟩ := p
        by_cases ha : a = r
        · subst ha
          simp [getR, hk', ih]
        · have : (a != r) = true := by simp [ha]
          simp only [List.filter_cons, this, ite_true, getR, ih]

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
    (hr : ∀ r : Reg, getR regs' (vkey r) = getR regs (vkey r)) : VecOk ρ s0 regs' s' := by
  intro r
  rw [hr]
  have := h r
  unfold vreg at this ⊢
  rw [hs]
  exact this

theorem VecOk.put {ρ : Env} {s0 : State} {regs : List (Nat × RV)} {s s' : State} (h : VecOk ρ s0 regs s) (hs : s'.vregs = s.vregs) (rd : Reg) (rv : RV) :
    VecOk ρ s0 (putR regs rd.toNat rv) s' := by
  refine h.keep hs fun r => ?_
  rw [getR_put, ite_eq_right]
  unfold vkey
  have := rd.isLt
  omega

theorem VecOk.set {ρ : Env} {s0 : State} {regs : List (Nat × RV)} {s s' : State} (h : VecOk ρ s0 regs s) (rd : Reg) {rv : RV} {v : BitVec 128}
    (hs : ∀ r : Reg, vreg s' r = if r.toNat = rd.toNat then v else vreg s r) (hv : VOk ρ s0 rv v) :
    VecOk ρ s0 (putR regs (vkey rd) rv) s' := by
  intro r
  rw [getR_put, hs r]
  by_cases he : r.toNat = rd.toNat
  · rw [ite_eq_left ⟨by unfold vkey; omega, by unfold vkey; omega⟩, ite_eq_left he]
    exact hv
  · rw [ite_eq_right (by unfold vkey; omega), ite_eq_right he]
    exact h r

theorem Core.of_same {u : Fn} {ρ : Env} {s0 : State} {st st' : St} {s s' : State} (h : Core u ρ s0 st s)
    (hr : RegsOk ρ s0 (bot u s0) st'.regs s') (hf : FlagsOk ρ st'.fl s') (hv : VecOk ρ s0 st'.regs s')
    (hsp : s'.sp = bot u s0 + BitVec.ofNat 64 st'.sp) (hle : st'.sp ≤ u.sig.depth)
    (hm : s'.mem = s.mem) (hc : st'.cells = st.cells) : Core u ρ s0 st' s' where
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

theorem Core.pc {u : Fn} {ρ : Env} {s0 : State} {st : St} {s : State} (h : Core u ρ s0 st s) (p : BitVec 64) :
    Core u ρ s0 st (s.setPc p) :=
  h.of_same h.regs h.fl h.vec h.sp h.spLe rfl rfl

theorem Rel.pc {u : Fn} {s0 : State} {ρ : Env} {st : St} {m : Mem} {s : State} (h : Rel u s0 ρ st m s) (p : BitVec 64) :
    Rel u s0 ρ st m (s.setPc p) :=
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

theorem regs_put {ρ : Env} {s0 : State} {bt : BitVec 64} {regs : List (Nat × RV)} {s s' : State} {rd : Reg} {rv : RV}
    {x : BitVec 64} (h : RegsOk ρ s0 bt regs s) (hx : rd ≠ 31#5 → RVok ρ s0 bt rv x)
    (hs : ∀ k, gpr s' k = if k = rd.toNat ∧ k < 31 then x else gpr s k) :
    RegsOk ρ s0 bt (putR regs rd.toNat rv) s' := by
  intro k hk
  rw [getR_put, hs k]
  by_cases h1 : k = rd.toNat
  · subst h1
    have h2 : rd.toNat ≠ 31 := by omega
    have h3 : rd ≠ 31#5 := fun c => h2 (by rw [c]; rfl)
    simp only [hk, h2, ne_eq, not_false_eq_true, and_self, ite_true]
    exact hx h3
  · simp only [h1, false_and, ite_false]
    exact h k hk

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

theorem commit_ok {u : Fn} {s0 : State} {ρ : Env} {st : St} {m : Mem} {s s' : State} {v : VI} {k : St → Res} {p : Prog}
    (h : commit st v k = .ok p) (hr : Rel u s0 ρ st m s)
    (H : ∀ ρ', Agree st.n ρ' ρ → ∃ nz, s' = wrt s v (v.r.ev ρ' v.w) nz ∧ FlOk ρ' s v nz) :
    ∃ st' ρ' p', k st' = .ok p' ∧ Rel u s0 ρ' st' m s' ∧ ∀ {rw : Width} (C : Calls) (F : Blocks rw) (m : Mem),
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
    refine ⟨_, ρ, p, h, ⟨fun ρ' hρ => ?_, hr.zone.of_mem hmem⟩, fun _ _ _ => rfl⟩
    have hcore := hr.core ρ' hρ
    obtain ⟨nz, h1, h2⟩ := H ρ' hρ
    refine hcore.of_same ?_ ?_ (hcore.vec.keep hvr fun _ => rfl) (hsp.trans hcore.sp) hcore.spLe hmem rfl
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
      refine ⟨_, ρ, p, h, ⟨fun ρ' hρ => ?_, hr.zone.of_mem hmem⟩, fun _ _ _ => rfl⟩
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
      refine ⟨_, ρ.set st.n (Val.mk v.w (v.r.ev ρ v.w)), q, hq, ⟨fun ρ' hρ => ?_, hr.zone.of_mem hmem⟩, fun C F m => ?_⟩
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
        refine hcore.of_same ?_ ?_ (hcore.vec.put hvr _ _) (hsp.trans hcore.sp) hcore.spLe hmem rfl
        · refine regs_put (x := zx v.w (v.r.ev ρ v.w)) hcore.regs (fun _ => ?_) (fun k => ?_)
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

end A64Run
