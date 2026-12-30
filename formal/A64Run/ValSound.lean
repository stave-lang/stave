import A64Run.Word

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

abbrev ev64 (ρ : Env) (e : E) : BitVec 64 := e.ev ρ .x

def pageAt (s0 : State) (i : Nat) : BitVec 64 :=
  match (s0.readU32 (pcOf s0.pc i)).bind decode with
  | some (.adrp _ imm) => pageOf (pcOf s0.pc i) + (imm.signExtend 64 <<< 12)
  | _ => 0#64

def lowAt (s0 : State) (i : Nat) : BitVec 64 :=
  match (s0.readU32 (pcOf s0.pc i)).bind decode with
  | some (.addSubImm _ _ _ _ imm _) => imm.setWidth 64
  | _ => 0#64

def spotV (s0 : State) : Spot → BitVec 64
  | .code t => pcOf s0.pc t
  | .tab i j => pageAt s0 i + lowAt s0 j
  | .rel i j t => pcOf s0.pc t - (pageAt s0 i + lowAt s0 j)
  | .tp => tpOf s0
  | .tpHi i => tpOf s0 + (lowAt s0 i <<< 12)
  | .pg i => pageAt s0 i

def RVok (ρ : Env) (s0 : State) (bt : BitVec 64) (rv : RV) (v : BitVec 64)
    (rbase : Nat → BitVec 64 := fun _ => 0#64) : Prop :=
  match rv with
  | .full e => v = e.ev ρ .x ∧ v.setWidth 32 = e.ev ρ .w
  | .low e => v.setWidth 32 = e.ev ρ .w
  | .init r => v = keyReg s0 r
  | .frame k => v = bt + BitVec.ofNat 64 k
  | .ptr k s e => v = bt + BitVec.ofNat 64 k + ev64 ρ e <<< s
  | .page i => v = pageAt s0 i
  | .spot a => v = spotV s0 a
  | .roPage _ b off => v = pageOf (rbase b + BitVec.ofNat 64 off)
  | .ro b e => v = rbase b + ev64 ρ e
  | .gpage _ e => v = pageOf (e.ev ρ .x)
  | .quad _ _ => True
  | .junk => True

def RegsOk (ρ : Env) (s0 : State) (bt : BitVec 64) (regs : List (Nat × RV)) (s : State)
    (rbase : Nat → BitVec 64 := fun _ => 0#64) : Prop :=
  ∀ r, r < 31 → RVok ρ s0 bt (getR regs r) (gpr s r) rbase ∧ (getR regs (r + 128) = .init r → gpr s r = gpr s0 r) ∧
    ∀ b, getR regs (r + 256) = .low (.lit b) → (gpr s r).toNat < 2 ^ b

def VOk (ρ : Env) (s0 : State) : RV → BitVec 128 → Prop
  | .full (.lit n), v => v = BitVec.ofNat 128 n
  | .low e, v => v.setWidth 64 = e.ev ρ .x
  | .quad a b, v => v.setWidth 64 = a.ev ρ .x ∧ (v >>> 64).setWidth 64 = b.ev ρ .x
  | .init k, v => v.setWidth 64 = low64 s0 (k - 64)
  | _, _ => True

def Mark : Nat → BitVec 128 → Prop
  | 0, v => ∃ x, v = quad x x x x
  | 1, v => (lane v 0 = 0#32 ∨ lane v 1 = 0#32) ∧ (lane v 2 = 0#32 ∨ lane v 3 = 0#32)
  | 2, v => (lane v 0 = BitVec.allOnes 32 ∨ lane v 1 = BitVec.allOnes 32) ∧ (lane v 2 = BitVec.allOnes 32 ∨ lane v 3 = BitVec.allOnes 32)
  | _, _ => True

def VecOk (ρ : Env) (s0 : State) (regs : List (Nat × RV)) (s : State) : Prop :=
  ∀ r : Reg, VOk ρ s0 (getR regs (vkey r)) (vreg s r) ∧
    (getR regs (vkey r + 128) = .init (vkey r) → (vreg s r).setWidth 64 = (vreg s0 r).setWidth 64) ∧
    ∀ k, getR regs (vkey r + 256) = .low (.lit k) → Mark k (vreg s r)

def FlagsNz (ρ : Env) (f : Fl) (nz : Nzcv) : Prop :=
  ∀ c g, known f c = some g → g.ev ρ = Nzcv.condHolds c nz

def FlagsOk (ρ : Env) (f : Fl) (s : State) : Prop := FlagsNz ρ f s.nzcv

theorem flags_of {ρ : Env} {f : Fl} {nz : Nzcv} (h : f.known = true → nz = f.ev ρ) (hs : ∀ a b, f ≠ .same a b) :
    FlagsNz ρ f nz := by
  intro c g hg
  unfold known at hg
  split at hg
  · exact absurd rfl (hs _ _)
  · split at hg
    · rename_i hk
      cases hg
      rw [Fl.ev_cond ρ _ hk, h hk]
    · cases hg

theorem nat_mod_ofNat (m n : Nat) (h : n ≤ m) (x : Nat) : (BitVec.ofNat m x).setWidth n = BitVec.ofNat n x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, hi, show i < m by omega, decide_true, Bool.true_and]

theorem ofNat_reg (r : Reg) : BitVec.ofNat 5 r.toNat = r := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem low64_key (s : State) (r : Reg) : low64 s (vkey r - 64) = (vreg s r).setWidth 64 := by
  unfold low64 vkey
  rw [show 64 + r.toNat - 64 = r.toNat by omega, ofNat_reg]

theorem keyReg_lt (s : State) {k : Nat} (h : k < 64) : keyReg s k = gpr s k := ite_eq_left h

theorem keyReg_ge (s : State) {k : Nat} (h : 64 ≤ k) : keyReg s k = low64 s (k - 64) := ite_eq_right (by omega)

theorem lit_zero (ρ : Env) (w : Width) : (E.lit 0).ev ρ w = 0#w.bits := rfl

theorem toNat_lt {r : Reg} (h : r ≠ 31#5) : r.toNat < 31 :=
  Classical.byContradiction fun c => h ((reg31 r).2 c)

theorem rdE_ok {ρ : Env} {s0 : State} {bt : BitVec 64} {rbase : Nat → BitVec 64} {st : St} {s : State}
    (hr : RegsOk ρ s0 bt st.regs s rbase)
    {r : Reg} {w : Width} {e : E} (h : rdE st r w = some e) : s.readGpr r w = zx w (e.ev ρ w) := by
  rw [readGpr_eq]
  congr 1
  unfold rdE at h
  split at h
  · rename_i h31
    subst h31
    cases h
    rw [gpr_ge s _ (by decide)]
    cases w <;> rfl
  · rename_i h31
    have hv := (hr r.toNat (toNat_lt h31)).1
    cases hg : getR st.regs r.toNat with
    | full e' =>
      rw [hg] at h hv
      cases h
      cases w
      · exact hv.2
      · exact hv.1
    | low e' =>
      rw [hg] at h hv
      cases w
      · cases h
        exact hv
      · cases h
    | init k => rw [hg] at h; cases w <;> cases h
    | frame k => rw [hg] at h; cases w <;> cases h
    | ptr k p e => rw [hg] at h; cases w <;> cases h
    | page i => rw [hg] at h; cases w <;> cases h
    | roPage k b off => rw [hg] at h; cases w <;> cases h
    | ro b e => rw [hg] at h; cases w <;> cases h
    | gpage _ _ => rw [hg] at h; cases w <;> cases h
    | quad _ _ => rw [hg] at h; cases w <;> cases h
    | spot _ => rw [hg] at h; cases w <;> cases h
    | junk => rw [hg] at h; cases w <;> cases h

theorem rdD_ok {ρ : Env} {s0 : State} {st : St} {s : State} (hv : VecOk ρ s0 st.regs s) {r : Reg} {e : E}
    (h : rdD st r = some e) : (vreg s r).setWidth 64 = e.ev ρ .x := by
  have h1 := (hv r).1
  unfold rdD at h
  split at h
  · rename_i e' he
    cases h
    rw [he] at h1
    exact h1
  · rename_i n he
    rw [he] at h1
    rw [show vreg s r = BitVec.ofNat 128 n from h1, nat_mod_ofNat 128 64 (by decide)]
    split at h
    · cases h; rfl
    · cases h
      show _ = BitVec.ofNat 64 (n % 2 ^ 64)
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod]
  · cases h

theorem mkLow_ev (ρ : Env) (e : E) : e.mkLow.ev ρ .x = zx .w (e.ev ρ .w) := by
  unfold E.mkLow
  split
  · rename_i h
    cases e with
    | lit n =>
      simp only [E.isW, decide_eq_true_eq] at h
      show BitVec.ofNat 64 n = (BitVec.ofNat 32 n).setWidth 64
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
      omega
    | var k i =>
      cases k
      · rfl
      · cases h
    | low a => rfl
    | bin _ _ _ => cases h
    | shi _ _ _ => cases h
    | not _ => cases h
    | sx _ => cases h
    | mulh _ _ _ => cases h
    | bit _ _ => cases h
  · rfl

theorem isW_ev (ρ : Env) (e : E) (h : e.isW = true) : e.ev ρ .x = zx .w (e.ev ρ .w) := by
  have := mkLow_ev ρ e
  rwa [E.mkLow, ite_eq_left h] at this

theorem lowE_ok {ρ : Env} {s0 : State} {bt : BitVec 64} {rbase : Nat → BitVec 64} {st : St} {s : State}
    (hr : RegsOk ρ s0 bt st.regs s rbase)
    {r : Reg} {w : Width} {fits : Bool} {e : E} (h : lowE st r w fits = some e) :
    s.readGpr r w = zx w (e.ev ρ w) ∨
    (fits = true ∧ w = .x ∧ ∀ i, i < 32 → (s.readGpr r .x).getLsbD i = (e.ev ρ .x).getLsbD i) := by
  unfold lowE at h
  split at h
  · rename_i e' heq
    cases h
    exact .inl (rdE_ok hr heq)
  · rename_i hn
    split at h
    · rename_i hf
      cases w
      · rw [hn] at h; cases h
      · right
        refine ⟨hf, rfl, ?_⟩
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨e', he, rfl⟩ := h
        have h1 := rdE_ok hr he
        intro i hi
        have h2 : of64 .w (s.readGpr r .x) = e'.ev ρ .w := by
          rw [readGpr_eq] at h1 ⊢
          have := congrArg (of64 .w) h1
          rwa [of64_zx, of64_zx] at this
        show _ = (BitVec.setWidth 64 (e'.ev ρ .w)).getLsbD i
        rw [← h2]
        show _ = (((s.readGpr r .x).setWidth 32).setWidth 64).getLsbD i
        have : i < 64 := by omega
        rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, decide_eq_true hi, decide_eq_true this, Bool.true_and,
          Bool.true_and]
    · cases h

def FlOk (ρ : Env) (s : State) (v : VI) (nz : Nzcv) : Prop :=
  match v.fl with
  | .keep => nz = s.nzcv
  | .sub a b => nz = subFlags (a.ev ρ v.w) (b.ev ρ v.w)
  | .add a b => nz = addFlags (a.ev ρ v.w) (b.ev ρ v.w)
  | .log => nz = logFlags (v.r.ev ρ v.w)
  | .set f => FlagsNz ρ f nz

def done (s : State) (v : VI) (x : BitVec v.w.bits) (nz : Nzcv) : State :=
  advance ((s.writeGpr v.rd v.w (zx v.w x)).setNzcv nz)

theorem write_nzcv (s : State) (r : Reg) (w : Width) (v : BitVec 64) : (s.writeGpr r w v).nzcv = s.nzcv := by
  unfold State.writeGpr
  split <;> rfl

theorem write_mask (s : State) (r : Reg) (w : Width) (v : BitVec 64) :
    s.writeGpr r w (State.maskWidth w v) = s.writeGpr r w v := by
  unfold State.writeGpr
  split
  · cases w
    · simp only [maskWidth_eq, of64_zx]
    · rfl
  · rfl

theorem done_keep (s : State) (rd : Reg) (w : Width) (r : Rhs) (x : BitVec w.bits) (v : BitVec 64)
    (h : State.maskWidth w v = zx w x) :
    advance (s.writeGpr rd w v) = done s ⟨rd, w, r, .keep⟩ x s.nzcv := by
  unfold done
  rw [← write_nzcv s rd w (zx w x), ← h, write_mask]
  rfl

theorem known_ok {ρ : Env} {f : Fl} {s : State} (hf : FlagsOk ρ f s) {c : Cond} {g : Cnd} (h : known f c = some g) :
    g.ev ρ = Nzcv.condHolds c s.nzcv := hf c g h

theorem closed_ev (ρ ρ' : Env) (e : E) (h : e.closed = true) (w : Width) : e.ev ρ w = e.ev ρ' w := by
  induction e generalizing w with
  | lit n => rfl
  | var k i => cases h
  | bin o a b iha ihb =>
    simp only [E.closed, Bool.and_eq_true] at h
    simp only [E.ev, iha h.1, ihb h.2]
  | shi o a k ih => simp only [E.ev, ih h]
  | not a ih => simp only [E.ev, ih h]
  | low a ih => simp only [E.ev, ih h]
  | sx a ih => simp only [E.ev, ih h]
  | mulh s a b iha ihb =>
    simp only [E.closed, Bool.and_eq_true] at h
    cases s <;> simp only [E.ev, iha h.1, ihb h.2]
  | bit op a ih => simp only [E.ev, ih h]

theorem trim_ev (ρ : Env) (e : E) (w : Width) : e.trim.ev ρ w = e.ev ρ w := by
  unfold E.trim
  split <;> simp [E.ev, evBin]

theorem simp_ev (ρ : Env) (e : E) (w : Width) : (e.simp w).ev ρ w = e.ev ρ w := by
  unfold E.simp
  split
  · rename_i h
    show BitVec.ofNat w.bits _ = _
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact closed_ev _ _ e h w
  · exact trim_ev ρ e w

theorem rhsSimp_ev (ρ : Env) (r : Rhs) (w : Width) : (r.simp w).ev ρ w = r.ev ρ w := by
  cases r with
  | val e => exact simp_ev ρ e w
  | sel c a b => rfl

theorem addSub_plain (op : AddSubOp) (h : op.setsFlags = false) (w : Width) (a b : BitVec w.bits) (ρ : Env) (ea eb : E)
    (ha : ea.ev ρ w = a) (hb : eb.ev ρ w = b) :
    evalAddSub op w (zx w a) (zx w b) = (zx w ((addSubE op ea eb).ev ρ w), none) ∧ addSubF op ea eb = .keep := by
  cases op <;> first | cases h | skip
  · simp only [evalAddSub, awc_add, addSubE, E.ev, evBin, ha, hb, addSubF, and_self]
  · simp only [evalAddSub, awc_sub, addSubE, E.ev, evBin, ha, hb, addSubF, and_self]

theorem addSub_flags (op : AddSubOp) (h : op.setsFlags = true) (w : Width) (a b : BitVec w.bits) (ρ : Env) (ea eb : E)
    (ha : ea.ev ρ w = a) (hb : eb.ev ρ w = b) (rd : Reg) (s : State) :
    ∃ nz, evalAddSub op w (zx w a) (zx w b) = (zx w ((addSubE op ea eb).ev ρ w), some nz) ∧
      FlOk ρ s ⟨rd, w, .val (addSubE op ea eb), addSubF op ea eb⟩ nz := by
  cases op <;> first | cases h | skip
  · refine ⟨addFlags a b, ?_, ?_⟩
    · simp only [evalAddSub, awc_add, addSubE, E.ev, evBin, ha, hb]
    · simp only [FlOk, addSubF, ha, hb]
  · refine ⟨subFlags a b, ?_, ?_⟩
    · simp only [evalAddSub, awc_sub, addSubE, E.ev, evBin, ha, hb]
    · simp only [FlOk, addSubF, ha, hb]

theorem addSub_ok {ρ : Env} {s : State} (op : AddSubOp) (w : Width) (a b : BitVec 64) (ea eb : E)
    (ha : a = zx w (ea.ev ρ w)) (hb : b = zx w (eb.ev ρ w)) (rd : Reg) :
    ∃ nz, advance (match (evalAddSub op w a b).2 with
        | some f => (s.writeGpr rd w (evalAddSub op w a b).1).setNzcv f
        | none => s.writeGpr rd w (evalAddSub op w a b).1) =
          done s ⟨rd, w, .val (addSubE op ea eb), addSubF op ea eb⟩ ((addSubE op ea eb).ev ρ w) nz ∧
      FlOk ρ s ⟨rd, w, .val (addSubE op ea eb), addSubF op ea eb⟩ nz := by
  subst ha hb
  cases h : op.setsFlags
  · obtain ⟨h1, h2⟩ := addSub_plain op h w _ _ ρ ea eb rfl rfl
    rw [h1, h2]
    exact ⟨s.nzcv, done_keep s rd w _ _ _ (mask_zx w _), rfl⟩
  · obtain ⟨nz, h1, h2⟩ := addSub_flags op h w _ _ ρ ea eb rfl rfl rd s
    rw [h1]
    exact ⟨nz, rfl, h2⟩

def logRaw (op : LogicOp) {n : Nat} (a b : BitVec n) : BitVec n :=
  match op with
  | .and_ | .ands => a &&& b
  | .orr => a ||| b
  | .eor => a ^^^ b
  | .bic | .bics => a &&& ~~~b
  | .orn => a ||| ~~~b
  | .eon => a ^^^ ~~~b

theorem logicE_ev (ρ : Env) (op : LogicOp) (a b : E) (w : Width) :
    (logicE op a b).ev ρ w = logRaw op (a.ev ρ w) (b.ev ρ w) := by
  cases op <;> rfl

theorem logRaw_of (op : LogicOp) (w : Width) (a b : BitVec 64) :
    of64 w (logRaw op a b) = logRaw op (of64 w a) (of64 w b) := by
  cases op <;> simp only [logRaw, of64_and, of64_or, of64_xor, of64_not]

theorem evalLogic_eq (op : LogicOp) (w : Width) (a b : BitVec 64) :
    (priv_step% evalLogic) op w a b =
      (zx w (logRaw op (of64 w a) (of64 w b)),
        if op.setsFlags then some (logFlags (logRaw op (of64 w a) (of64 w b))) else none) := by
  rw [← logRaw_of]
  have h1 : (priv_step% evalLogic) op w a b = (State.maskWidth w (logRaw op a b),
      if op.setsFlags then some { n := match w with
        | .w => ((State.maskWidth w (logRaw op a b)).setWidth 32).msb
        | .x => (State.maskWidth w (logRaw op a b)).msb, z := State.maskWidth w (logRaw op a b) == 0#64, c := false, v := false }
      else none) := by
    cases op <;> rfl
  rw [h1, maskWidth_eq]
  generalize of64 w (logRaw op a b) = v
  split
  · congr 2
    simp only [logFlags, Nzcv.mk.injEq, and_true]
    constructor
    · cases w
      · exact congrArg BitVec.msb (of64_zx .w v)
      · rfl
    · rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      constructor
      · intro h
        apply zx_inj w
        rw [h]
        cases w <;> rfl
      · intro h
        rw [h]
        cases w <;> rfl
  · rfl

theorem logic_ok {ρ : Env} {s : State} (op : LogicOp) (w : Width) (a b : BitVec 64) (e : E)
    (he : logRaw op (of64 w a) (of64 w b) = e.ev ρ w) (rd : Reg) :
    ∃ nz, advance (match ((priv_step% evalLogic) op w a b).2 with
        | some f => (s.writeGpr rd w ((priv_step% evalLogic) op w a b).1).setNzcv f
        | none => s.writeGpr rd w ((priv_step% evalLogic) op w a b).1) =
          done s ⟨rd, w, .val e, if op.setsFlags then .log else .keep⟩ (e.ev ρ w) nz ∧
      FlOk ρ s ⟨rd, w, .val e, if op.setsFlags then .log else .keep⟩ nz := by
  rw [evalLogic_eq, he]
  cases h : op.setsFlags
  · exact ⟨s.nzcv, done_keep s rd w _ _ _ (mask_zx w _), rfl⟩
  · exact ⟨logFlags (e.ev ρ w), rfl, rfl⟩

theorem ext_ok {ρ : Env} {s0 : State} {bt : BitVec 64} {rbase : Nat → BitVec 64} {st : St} {s : State}
    (hr : RegsOk ρ s0 bt st.regs s rbase)
    {r : Reg} {x : ExtendKind} {k : Nat} {e : E} (h : extE st r x k = some e) :
    (priv_step% applyExtend) (s.readGpr r .x) x k = e.ev ρ .x := by
  have hw {e' : E} (he : rdE st r .w = some e') : (s.readGpr r .x).setWidth 32 = e'.ev ρ .w := by
    have h1 := rdE_ok hr he
    rw [readGpr_eq] at h1 ⊢
    have := congrArg (of64 .w) h1
    rwa [of64_zx, of64_zx] at this
  have z (v : BitVec 64) : v <<< 0 = v := by simp
  priv_delta applyExtend
  dsimp only
  cases x <;> simp only [extE, Option.map_eq_some_iff, reduceCtorEq] at h
  · obtain ⟨e', he, rfl⟩ := h
    have h1 := mkLow_ev ρ e'
    dsimp only
    rw [hw he]
    split
    · rename_i hk
      rw [hk, z, h1]; rfl
    · show _ = (e'.mkLow.ev ρ .x) <<< k
      rw [h1]; rfl
  · obtain ⟨e', he, rfl⟩ := h
    dsimp only
    rw [rdE_ok hr he]
    split
    · rename_i hk
      rw [hk, z]; rfl
    · rfl
  · obtain ⟨e', he, rfl⟩ := h
    dsimp only
    rw [hw he]
    split
    · rename_i hk
      rw [hk, z]; rfl
    · rfl
  · obtain ⟨e', he, rfl⟩ := h
    dsimp only
    rw [rdE_ok hr he]
    split
    · rename_i hk
      rw [hk, z]; rfl
    · rfl

end A64Run
