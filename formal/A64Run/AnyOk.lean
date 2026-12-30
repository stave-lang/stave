import A64Run.Any
import A64Run.FloatSound

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64
open Arm64 (Dst)

theorem only_none (s : State) : Only .none s (advance s) :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ h => (by cases h), fun _ _ => rfl, fun _ => rfl⟩

theorem only_flags (s : State) (f : Nzcv) : Only .flags s (advance (s.setNzcv f)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ h => (by cases h), fun _ _ => rfl, fun h => (by cases h)⟩

theorem only_vec (s : State) (r : Reg) (v : BitVec 128) : Only (.vec r) s (advance (putQ s r v)) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ h => (by cases h), fun i h => ite_eq_right fun c => h ?_, fun _ => rfl⟩
  show some r = _
  rw [c, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem mask_low (v : BitVec 64) : ((State.maskWidth .w v).setWidth 32).setWidth 64 = State.maskWidth .w v := by
  show (((v.setWidth 32).setWidth 64).setWidth 32).setWidth 64 = (v.setWidth 32).setWidth 64
  have : ((v.setWidth 32).setWidth 64).setWidth 32 = v.setWidth 32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
  rw [this]

theorem only_gprF (s : State) (r : Reg) (wd : Width) (v : BitVec 64) (f : Nzcv) (d : Dst) (hd : d.gprOf = some (r, is64 wd))
    (_ : d.vecOf = none) (hf : d.setsFlags = false → f = s.nzcv) : Only d s (advance ((s.writeGpr r wd v).setNzcv f)) := by
  unfold State.writeGpr
  split
  · refine ⟨rfl, rfl, rfl, rfl, rfl, fun i h => ite_eq_right fun c => h (is64 wd) ?_, fun i h => ?_, fun _ _ => rfl, hf⟩
    · rw [hd, c, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · rw [hd] at h
      obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj h)
      have hi : i.val = r.toNat := by
        have := congrArg BitVec.toNat h1
        rw [BitVec.toNat_ofNat] at this
        omega
      cases wd with
      | x => cases h2
      | w =>
        show ((if i.val = r.toNat then State.maskWidth .w v else _ : BitVec 64).setWidth 32).setWidth 64 = (if i.val = r.toNat then _ else _)
        rw [ite_eq_left hi]
        exact mask_low v
  · rename_i hr
    refine ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun i h => absurd ?_ hr, fun _ _ => rfl, hf⟩
    rw [hd] at h
    rw [(Prod.mk.inj (Option.some.inj h)).1, BitVec.toNat_ofNat]
    omega

theorem only_gpr (s : State) (r : Reg) (wd : Width) (v : BitVec 64) : Only (.gpr r (is64 wd)) s (advance (s.writeGpr r wd v)) := by
  have h : (s.writeGpr r wd v).setNzcv s.nzcv = s.writeGpr r wd v := by
    unfold State.writeGpr State.setNzcv
    split <;> rfl
  have := only_gprF s r wd v s.nzcv (.gpr r (is64 wd)) rfl rfl fun _ => rfl
  rwa [h] at this

theorem only_both (s : State) (r : Reg) (wd : Width) (v : BitVec 64) (f : Nzcv) :
    Only (.both r (is64 wd)) s (advance ((s.writeGpr r wd v).setNzcv f)) :=
  only_gprF s r wd v f _ rfl rfl fun h => by cases h

theorem only_arch {d : Dst} {s : State} {a : Arm64.ArchState} (h : Arm64.Only d (toArch s) a) (hp : a.pc = s.pc + 4#64) : Only d s (ofArch s a) := by
  refine ⟨hp, rfl, rfl, rfl, rfl, h.gprs, h.low, h.vregs, fun hf => ?_⟩
  have := h.flags hf
  have e := this
  unfold Arm64.getNzcv at e
  obtain ⟨h1, h2, h3, h4⟩ := (Arm64.Nzcv.mk.injEq ..).mp e
  show (⟨a.pstate.n, a.pstate.z, a.pstate.c, a.pstate.v⟩ : Nzcv) = s.nzcv
  rw [h1, h2, h3, h4]
  rfl

theorem fp_only {i : Arm64.SimdFpInst} (hv : Arm64.isSveInst i = false) (s : State) : ∃ t, execFp s i = some t ∧ Only (Arm64.simdDst i) s t := by
  obtain ⟨a, h, hp, ho⟩ := Arm64.simd_only (s := toArch s) hv (trap_none s)
  exact ⟨_, exec_of h, only_arch ho hp⟩

theorem scalar_sve {i : Arm64.SimdFpInst} (h : isScalarFp i = true) : Arm64.isSveInst i = false := by
  cases i <;> first | rfl | cases h

theorem decodeFp_sve {w : BitVec 32} {i : Arm64.SimdFpInst} (h : decodeFp w = some i) : Arm64.isSveInst i = false := by
  unfold decodeFp at h
  split at h
  · split at h
    · rename_i hs
      cases h
      exact scalar_sve hs
    · cases h
  · cases h

theorem only_put (s : State) (x : BitVec 128) (d : Dst) : Only d s (advance (putDst s x d)) := by
  cases d with
  | none => exact only_none s
  | vec r => exact only_vec s r x
  | flags => exact only_flags s _
  | gpr r b => cases b <;> first | exact only_gpr s r .w _ | exact only_gpr s r .x _
  | both r b => cases b <;> first | exact only_both s r .w _ _ | exact only_both s r .x _ _

theorem any_only {w : BitVec 32} {a : Any} (h : decodeAny w = some a) (s : State) : ∃ t, execAny s w a = some t ∧ Only a.dst s t := by
  unfold decodeAny at h
  split at h
  · cases h
    exact ⟨_, rfl, only_none s⟩
  · split at h
    · split at h
      · cases h
      · rename_i hv
        cases h
        exact fp_only (Bool.eq_false_iff.2 hv) s
    · rename_i i _
      cases hd : Arm64.regDst i with
      | none => rw [hd] at h; cases h
      | some d =>
        rw [hd] at h
        cases h
        obtain ⟨t, h1, h2, h3⟩ := Arm64.reg_only hd (toArch s)
        refine ⟨advance (ofArch s t), ?_, ?_⟩
        · show (match Arm64.execDataProcReg i (toArch s) with | .ok a => some (advance (ofArch s a)) | .error _ => none) = _
          rw [h1]
        · have := only_arch (s := s) (a := { t with pc := t.pc + 4#64 }) (h3.with t.fpsr _) (by rw [h2]; rfl)
          exact this
    · cases h
    · cases ht : tabDst w with
      | none => rw [ht] at h; cases h
      | some d =>
        rw [ht] at h
        cases h
        unfold execAny
        cases hw : Wide.wide w with
        | none => exact ⟨_, rfl, only_put s _ d⟩
        | some f => exact ⟨_, rfl, only_put s _ d⟩

theorem v_only {v : V} {d : Dst} (h : vDst v = some d) (s : State) : ∃ t, execV s v = some t ∧ Only d s t := by
  cases v <;> cases h <;> exact ⟨_, rfl, only_vec s _ _⟩

theorem spDst_ok {fl : Bool} {wd : Width} {rd : Reg} {d : Dst} (h : spDst fl wd rd = some d) (s : State) (v : BitVec 64) (f : Nzcv) :
    (fl = true → Only d s (advance ((s.writeGpr rd wd v).setNzcv f))) ∧ (fl = false → Only d s (advance (s.writeGprSp rd wd v))) := by
  unfold spDst at h
  split at h
  · rename_i hf
    cases h
    exact ⟨fun _ => only_both s rd wd v f, fun c => by rw [hf] at c; cases c⟩
  · rename_i hf
    split at h
    · rename_i hr
      cases h
      refine ⟨fun c => absurd c hf, fun _ => ?_⟩
      have : s.writeGprSp rd wd v = s.writeGpr rd wd v := by
        unfold State.writeGprSp State.writeGpr
        rw [ite_eq_left hr, ite_eq_left hr]
      rw [this]
      exact only_gpr s rd wd v
    · cases h

theorem dst_if (fl : Bool) (rd : Reg) (wd : Width) (s : State) (v : BitVec 64) (f : Option Nzcv) : fl = f.isSome →
    Only (if fl then .both rd (is64 wd) else .gpr rd (is64 wd)) s
      (advance (match f with | some f => (s.writeGpr rd wd v).setNzcv f | none => s.writeGpr rd wd v)) := by
  intro hf
  cases f with
  | none =>
    have hf : fl = false := hf
    subst hf
    exact only_gpr s rd wd v
  | some f =>
    have hf : fl = true := hf
    subst hf
    exact only_both s rd wd v f

theorem addSub_fl (op : AddSubOp) (wd : Width) (a b : BitVec 64) : op.setsFlags = (evalAddSub op wd a b).2.isSome := by cases op <;> rfl

theorem logic_fl (op : LogicOp) (wd : Width) (a b : BitVec 64) : op.setsFlags = (evalLogic op wd a b).2.isSome := by cases op <;> rfl

theorem sp_if {fl : Bool} {wd : Width} {rd : Reg} {d : Dst} (h : spDst fl wd rd = some d) (s : State) (v : BitVec 64) (f : Option Nzcv) :
    fl = f.isSome → Only d s (advance (match f with
      | some f => (if fl then s.writeGpr rd wd v else s.writeGprSp rd wd v).setNzcv f
      | none => if fl then s.writeGpr rd wd v else s.writeGprSp rd wd v)) := by
  intro hf
  cases f with
  | none =>
    have hf : fl = false := hf
    subst hf
    exact (spDst_ok h s v s.nzcv).2 rfl
  | some f =>
    have hf : fl = true := hf
    subst hf
    exact (spDst_ok h s v f).1 rfl

def Passes (s t : State) (w : BitVec 32) (i : Instr) : Prop :=
  execInstr s w i = .next t ∨ ∃ q, execInstr s w i = .ask q s ∧ t = advance s ∧
    ((∃ k, q = .barrier k) ∨ (∃ k, q = .hint k) ∨ (∃ o a, q = .prefetch o a) ∨ (∃ k, q = .pac (.bti k)) ∨ q = .pac .paciasp ∨ q = .pac .autiasp ∨ ∃ k, q = .clrex k)

theorem instr_only {i : Instr} {d : Dst} (h : instrDst i = some d) (s : State) (w : BitVec 32) : ∃ t, Passes s t w i ∧ Only d s t := by
  cases i
  case movWide op wd rd imm hw => cases h; exact ⟨_, .inl rfl, only_gpr s _ _ _⟩
  case extr | madd | msub | condSel => cases h; exact ⟨_, .inl rfl, only_gpr s _ _ _⟩
  case shiftReg op _ _ _ _ => cases op <;> cases h; exact ⟨_, .inl rfl, only_gpr s _ _ _⟩
  case smaddl | smsubl | umaddl | umsubl | smulh | umulh => cases h; exact ⟨_, .inl rfl, only_gpr s _ .x _⟩
  case condCmpReg | condCmpImm => cases h; exact ⟨_, .inl rfl, only_flags s _⟩
  case barrier k => cases h; exact ⟨_, .inr ⟨_, rfl, rfl, .inl ⟨k, rfl⟩⟩, only_none s⟩
  case clrex k => cases h; exact ⟨_, .inr ⟨_, rfl, rfl, .inr (.inr (.inr (.inr (.inr (.inr ⟨k, rfl⟩)))))⟩, only_none s⟩
  case hint k =>
    cases h
    cases k
    case nop => exact ⟨_, .inl rfl, only_none s⟩
    all_goals exact ⟨_, .inr ⟨_, rfl, rfl, .inr (.inl ⟨_, rfl⟩)⟩, only_none s⟩
  case pac k =>
    cases k <;> cases h
    · exact ⟨_, .inr ⟨_, rfl, rfl, .inr (.inr (.inr (.inl ⟨_, rfl⟩)))⟩, only_none s⟩
    · exact ⟨_, .inr ⟨_, rfl, rfl, .inr (.inr (.inr (.inr (.inl rfl))))⟩, only_none s⟩
    · exact ⟨_, .inr ⟨_, rfl, rfl, .inr (.inr (.inr (.inr (.inr (.inl rfl)))))⟩, only_none s⟩
  case prfm op a =>
    cases h
    have : ∃ q, execInstr s w (.prfm op a) = .ask q s ∧ ∃ o a, q = .prefetch o a := by
      cases a <;> exact ⟨_, rfl, _, _, rfl⟩
    obtain ⟨q, h1, h2⟩ := this
    exact ⟨_, .inr ⟨q, h1, rfl, .inr (.inr (.inl h2))⟩, only_none s⟩
  case mrs rt sr =>
    cases sr <;> first | (cases h; done) | (cases h; exact ⟨_, .inl rfl, only_gpr s _ .x _⟩)
  case bitOp op wd rd rn =>
    unfold instrDst at h
    dsimp only at h
    split at h
    · cases h
    · rename_i hn
      cases h
      refine ⟨advance (s.writeGpr rd wd (evalBitOp op wd (s.readGpr rn wd))), .inl ?_, only_gpr s _ _ _⟩
      cases op <;> cases wd <;> first | rfl | exact absurd ⟨rfl, rfl⟩ hn
  case bitfield op wd rd rn n immr imms =>
    unfold instrDst at h
    dsimp only at h
    split at h
    · cases h
    · rename_i h1
      split at h
      · rename_i h2
        cases h
        obtain ⟨⟨m1, m2⟩, hm⟩ := Option.isSome_iff_exists.1 h2
        unfold Passes execInstr
        dsimp only
        rw [ite_eq_right h1, hm]
        exact ⟨_, .inl rfl, only_gpr s _ _ _⟩
      · cases h
  case addSubReg op wd rd rn rm sh k =>
    cases h
    exact ⟨_, .inl rfl, dst_if _ rd wd s _ _ (addSub_fl op wd _ _)⟩
  case logicReg op wd rd rn rm sh k =>
    cases h
    exact ⟨_, .inl rfl, dst_if _ rd wd s _ _ (logic_fl op wd _ _)⟩
  case addSubImm op wd rd rn imm sh => exact ⟨_, .inl rfl, sp_if h s _ _ (addSub_fl op wd _ _)⟩
  case addSubExt op wd rd rn rm e k => exact ⟨_, .inl rfl, sp_if h s _ _ (addSub_fl op wd _ _)⟩
  case logicImm op wd rd rn n immr imms =>
    unfold instrDst at h
    dsimp only at h
    split at h
    · rename_i h2
      obtain ⟨⟨m1, m2⟩, hm⟩ := Option.isSome_iff_exists.1 h2
      unfold Passes execInstr
      dsimp only
      rw [hm]
      exact ⟨_, .inl rfl, sp_if h s _ _ (logic_fl op wd _ _)⟩
    · cases h
  all_goals cases h

theorem effOf_ok {w : BitVec 32} {d : Dst} (h : effOf w = some d) {s : State} (ha : s.pc.toNat % 4 = 0) (hw : s.readU32 s.pc = some w) :
    ∃ t, runN 1 s = some t ∧ Only d s t := by
  unfold effOf at h
  split at h
  · rename_i i hd
    obtain ⟨t, h1, h2⟩ := instr_only h s w
    refine ⟨t, ?_, h2⟩
    rcases h1 with h1 | ⟨q, h1, rfl, h3⟩
    · exact one ((next1_word ha hw hd).trans h1)
    · have hs := (next1_word ha hw hd).trans h1
      show (next1 s).bind (runN 0) = _
      have : next1 s = some (advance s) := by
        unfold next1
        rw [hs]
        rcases h3 with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨o, a, rfl⟩ | ⟨k, rfl⟩ | rfl | rfl | ⟨k, rfl⟩ <;> rfl
      rw [this]
      rfl
  · rename_i hd
    split at h
    · cases h
    · rename_i hm
      split at h
      · rename_i v hv
        obtain ⟨t, h1, h2⟩ := v_only h s
        exact ⟨t, next1_vec ha hw hd hm hv h1, h2⟩
      · rename_i hv
        have hs : ∀ t, execX w s = some t → runN 1 s = some t := fun t ht => by
          have h1 : step s = .unmodeled w s := by
            unfold step
            rw [hw]
            simp only [isAligned, beq_iff_eq.2 ha, Bool.not_true, Bool.false_eq_true, ite_false, hd]
          show (next1 s).bind (runN 0) = _
          have : next1 s = some t := by
            unfold next1
            rw [h1]
            exact execY_of ht
          rw [this]
          rfl
        split at h
        · rename_i i hf
          cases h
          obtain ⟨t, h1, h2⟩ := fp_only (decodeFp_sve hf) s
          refine ⟨t, hs t ?_, h2⟩
          unfold execX
          rw [hm, hv, hf]
          exact h1
        · rename_i hf
          cases hq : decodeAny w with
          | none => rw [hq] at h; cases h
          | some a =>
            rw [hq] at h
            cases h
            obtain ⟨t, h1, h2⟩ := any_only hq s
            refine ⟨t, hs t ?_, h2⟩
            unfold execX
            rw [hm, hv, hf, hq]
            exact h1

theorem gpr_only {d : Dst} {s t : State} (h : Only d s t) {k : Nat} (hk : ∀ b, d.gprOf ≠ some (BitVec.ofNat 5 k, b)) : gpr t k = gpr s k := by
  unfold gpr
  split
  · exact h.gprs ⟨k, by assumption⟩ hk
  · rfl

theorem vreg_only {d : Dst} {s t : State} (h : Only d s t) {r : Reg} (hk : d.vecOf ≠ some r) : vreg t r = vreg s r :=
  h.vregs ⟨r.toNat, r.isLt⟩ (by rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq])

theorem vregs_only {d : Dst} {s t : State} (h : Only d s t) (hk : d.vecOf = none) : t.vregs = s.vregs :=
  funext fun i => h.vregs i (by rw [hk]; nofun)

theorem fl_junk (ρ : Env) (nz : Nzcv) : FlagsNz ρ .junk nz := flags_of (fun h => (by cases h)) nofun

theorem fl_only {d : Dst} {s t : State} (h : Only d s t) (hd : d.setsFlags = false) {ρ : Env} {f : Fl} (hf : FlagsOk ρ f s) : FlagsOk ρ f t := by
  unfold FlagsOk
  rw [h.nzcv hd]
  exact hf

theorem regs_only {ρ : Env} {s0 : State} {bt : BitVec 64} {rbase : Nat → BitVec 64} {regs : List (Nat × RV)} {s t : State} {d : Dst} {r : Reg}
    {b : Bool} (h : RegsOk ρ s0 bt regs s rbase) (ho : Only d s t) (hd : d.gprOf = some (r, b)) : RegsOk ρ s0 bt (putR regs r.toNat .junk) t rbase := by
  refine regs_put (x := gpr t r.toNat) h (fun _ => trivial) fun k => ?_
  by_cases hk : k = r.toNat ∧ k < 31
  · rw [ite_eq_left hk, hk.1]
  · rw [ite_eq_right hk]
    by_cases h31 : k < 31
    · refine gpr_only ho fun b' c => hk ⟨?_, h31⟩
      rw [hd] at c
      have := congrArg BitVec.toNat (Prod.mk.inj (Option.some.inj c)).1
      rw [BitVec.toNat_ofNat] at this
      omega
    · unfold gpr
      rw [dite_eq_right h31, dite_eq_right h31]

theorem core_only {u : Fn} {ρ : Env} {s0 : State} {rbase : Nat → BitVec 64} {st : St} {s t : State} {d : Dst} (h : Core u ρ s0 st s rbase)
    (ho : Only d s t) : Core u ρ s0 (setDst st d) t rbase := by
  have regs (hd : d.gprOf = none) : RegsOk ρ s0 (bot u s0) st.regs t rbase := by
    intro k hk
    have := h.regs k hk
    rwa [← gpr_only ho (k := k) (by rw [hd]; nofun)] at this
  cases d with
  | none =>
    refine h.of_same (regs rfl) (fl_only ho rfl h.fl) (h.vec.keep (vregs_only ho rfl) fun r => ⟨rfl, id, fun _ => id⟩) (ho.sp.trans h.sp) h.spLe ho.mem rfl
  | flags =>
    refine h.of_same (regs rfl) (fl_junk _ _) (h.vec.keep (vregs_only ho rfl) fun r => ⟨rfl, id, fun _ => id⟩) (ho.sp.trans h.sp) h.spLe ho.mem rfl
  | gpr r b =>
    exact h.of_same (regs_only h.regs ho rfl) (fl_only ho rfl h.fl) (h.vec.put (vregs_only ho rfl) _ _) (ho.sp.trans h.sp) h.spLe ho.mem rfl
  | both r b =>
    exact h.of_same (regs_only h.regs ho rfl) (fl_junk _ _) (h.vec.put (vregs_only ho rfl) _ _) (ho.sp.trans h.sp) h.spLe ho.mem rfl
  | vec r =>
    refine h.of_same (regs_vec h.regs r fun k => gpr_only ho nofun) (fl_only ho rfl h.fl)
      (h.vec.set (v := vreg t r) r (fun r' => ?_) trivial) (ho.sp.trans h.sp) h.spLe ho.mem rfl
    split
    · rename_i hk
      rw [BitVec.eq_of_toNat_eq hk]
    · rename_i hk
      exact vreg_only ho fun c => hk (by rw [Option.some.inj c])

theorem setDst_n (st : St) (d : Dst) : (setDst st d).n = st.n := by cases d <;> rfl

theorem effOf_rel {u : Fn} {s0 : State} {rbase : Nat → BitVec 64} {ρ : Env} {st st' : St} {m : Mem} {s : State} {w : BitVec 32}
    (h : (effOf w).map (setDst st) = some st') (hr : Rel u s0 ρ st m s rbase) (ha : s.pc.toNat % 4 = 0) (hw : s.readU32 s.pc = some w) :
    ∃ t, runN 1 s = some t ∧ t.pc = s.pc + 4#64 ∧ st'.n = st.n ∧ Rel u s0 ρ st' m t rbase := by
  rw [Option.map_eq_some_iff] at h
  obtain ⟨d, hd, rfl⟩ := h
  obtain ⟨t, h1, h2⟩ := effOf_ok hd ha hw
  exact ⟨t, h1, h2.pc, setDst_n st d, fun ρ' hρ => core_only (hr.core ρ' (by rwa [setDst_n] at hρ)) h2, hr.zone.of_mem h2.mem⟩

theorem effAt_ok {u : Fn} {s0 : State} {rbase : Nat → BitVec 64} {ρ : Env} {st st' : St} {m : Mem} {s : State} {depth : Nat} {w : BitVec 32}
    (h : effAt depth st w = some st') (hr : Rel u s0 ρ st m s rbase) (ha : s.pc.toNat % 4 = 0) (hw : s.readU32 s.pc = some w) :
    ∃ t, runN 1 s = some t ∧ t.pc = s.pc + 4#64 ∧ st'.n = st.n ∧ Rel u s0 ρ st' m t rbase := by
  unfold effAt at h
  split at h
  · cases h
  · exact effOf_rel h hr ha hw

theorem effAny_ok {u : Fn} {s0 : State} {rbase : Nat → BitVec 64} {ρ : Env} {st st' : St} {m : Mem} {s : State} {w : BitVec 32}
    (h : effAny st w = some st') (hr : Rel u s0 ρ st m s rbase) (ha : s.pc.toNat % 4 = 0) (hw : s.readU32 s.pc = some w) :
    ∃ t, runN 1 s = some t ∧ t.pc = s.pc + 4#64 ∧ st'.n = st.n ∧ Rel u s0 ρ st' m t rbase := by
  unfold effAny at h
  split at h
  · exact effOf_rel h hr ha hw
  · cases h

end A64Run

#print axioms A64Run.effAt_ok
#print axioms A64Run.effAny_ok
#print axioms A64Run.effOf_ok
