import A64Run.Block
import A64Run.Forms

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

theorem mkPtr_ok (ρ : Env) (s0 : State) (bt : BitVec 64) (k s : Nat) (e : E) :
    RVok ρ s0 bt (mkPtr k s e) (bt + BitVec.ofNat 64 k + ev64 ρ e <<< s) := by
  unfold mkPtr
  split
  · rename_i h
    subst h
    show _ = bt + BitVec.ofNat 64 k
    rw [lit0_shl, BitVec.add_zero]
  · rfl

theorem ptrAdd_eq (bt : BitVec 64) (ρ : Env) (p : Nat × Nat × E) (d : BitVec 64) :
    bt + BitVec.ofNat 64 (ptrAdd p d) + ev64 ρ p.2.2 <<< p.2.1 = ptrV bt ρ p + d := by
  unfold ptrAdd ptrV
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, ← BitVec.add_assoc, BitVec.add_assoc _ d, BitVec.add_comm d, ← BitVec.add_assoc]

theorem mkPtr_add (s0 : State) (bt : BitVec 64) (ρ : Env) (p : Nat × Nat × E) (d : BitVec 64) :
    RVok ρ s0 bt (mkPtr (ptrAdd p d) p.2.1 p.2.2) (ptrV bt ρ p + d) := by
  rw [← ptrAdd_eq]
  exact mkPtr_ok _ _ _ _ _ _

theorem ptrIdx_ok {p : Nat × Nat × E} {i : E} {s : Nat} {v : RV} (h : ptrIdx p i s = some v) (s0 : State) (bt : BitVec 64)
    (ρ : Env) : RVok ρ s0 bt v (ptrV bt ρ p + ev64 ρ i <<< s) := by
  unfold ptrIdx at h
  split at h
  · cases h
    exact mkPtr_add _ _ _ _ _
  · split at h
    · rename_i hz
      cases h
      show ptrV bt ρ p + _ = bt + BitVec.ofNat 64 p.1 + _
      unfold ptrV
      rw [hz, lit0_shl, BitVec.add_zero]
    · cases h

theorem ptrBack_ok {p : Nat × Nat × E} {i : E} {s : Nat} {v : RV} (h : ptrBack p i s = some v) (s0 : State) (bt : BitVec 64)
    (ρ : Env) : RVok ρ s0 bt v (ptrV bt ρ p + (0#64 - ev64 ρ i <<< s)) := by
  unfold ptrBack at h
  split at h
  · cases h
    exact mkPtr_add _ _ _ _ _
  · split at h
    · rename_i hz
      cases h
      show ptrV bt ρ p + _ = bt + BitVec.ofNat 64 p.1 + (0#64 - ev64 ρ i) <<< s
      unfold ptrV
      rw [hz, lit0_shl, BitVec.add_zero]
      congr 1
      rw [BitVec.zero_sub, BitVec.zero_sub, BitVec.shiftLeft_eq_mul_twoPow, BitVec.shiftLeft_eq_mul_twoPow, BitVec.neg_mul]
    · cases h

theorem ptrWhere_ok (u : Fn) (s0 : State) (ρ : Env) (k s : Nat) (e : E) :
    bot u s0 + BitVec.ofNat 64 k + ev64 ρ e <<< s = whereA u s0 ρ (ptrWhere k s e) := by
  unfold ptrWhere
  split
  · rename_i h
    subst h
    rw [lit0_shl, BitVec.add_zero]
    rfl
  · show _ = bot u s0 + BitVec.ofNat 64 k + ev64 ρ (shlE e s)
    rw [shlE_x]

theorem ptrOf_ok {u : Fn} {ρ : Env} {s0 : State} {st : St} {s : State} (h : Core u ρ s0 st s) {r : Reg} {p : Nat × Nat × E}
    (hp : ptrOf st r = some p) : r ≠ 31#5 ∧ s.readGpr r .x = ptrV (bot u s0) ρ p := ptrRead h.regs hp

theorem ptrSp_ok {u : Fn} {ρ : Env} {s0 : State} {st : St} {s : State} (h : Core u ρ s0 st s) {r : Reg} {p : Nat × Nat × E}
    (hp : ptrSp st r = some p) : s.readGprSp r .x = ptrV (bot u s0) ρ p := by
  unfold ptrSp at hp
  split at hp
  · rename_i h31
    subst h31
    cases hp
    show s.sp = bot u s0 + BitVec.ofNat 64 st.sp + ev64 ρ (.lit 0) <<< 0
    rw [lit0_shl, BitVec.add_zero]
    exact h.sp
  · obtain ⟨h1, h2⟩ := ptrOf_ok h hp
    rw [readGprSp_eq _ _ _ h1, h2]

theorem putReg_ok {u : Fn} {s0 : State} {ρ : Env} {st : St} {m : Mem} {s : State} (hr : Rel u s0 ρ st m s) (rd : Reg) {rv : RV}
    {x : BitVec 64} (hx : ∀ ρ', Agree st.n ρ' ρ → RVok ρ' s0 (bot u s0) rv x) :
    Rel u s0 ρ { st with regs := putR st.regs rd.toNat rv } m (s.writeGpr rd .x x) :=
  ⟨fun ρ' hρ => reg_write (hr.core ρ' hρ) (hx ρ' hρ) st.n, hr.zone.of_mem (write_mem _ _ _ _)⟩

theorem sum_x (a b : BitVec 64) : ((priv_step% addWithCarry) .x a b false).1 = a + b := congrArg Prod.fst (awc_add .x a b)

theorem diff_x (a b : BitVec 64) : ((priv_step% addWithCarry) .x a (~~~b) true).1 = a + (0#64 - b) := by
  rw [BitVec.zero_sub, ← BitVec.sub_eq_add_neg]
  exact congrArg Prod.fst (awc_sub .x a b)

theorem ptrI_ok {u : Fn} {s0 : State} {ρ : Env} {st st' : St} {m : Mem} {s : State} {i : Instr}
    (h : ptrI st i = some st') (hr : Rel u s0 ρ st m s) (raw : BitVec 32) :
    ∃ s', execInstr s raw i = .next (advance s') ∧ s'.pc = s.pc ∧ Rel u s0 ρ st' m s' ∧ st'.n = st.n := by
  have h0 := hr.core ρ (Agree.refl _ _)
  unfold ptrI at h
  split at h
  · rename_i op rd rn imm sh
    dsimp only at h
    split at h
    · cases h
    · rename_i hrd
      split at h
      · rename_i p hp
        cases h
        have hrn := (ptrOf_ok h0 hp).1
        refine ⟨s.writeGpr rd .x (s.readGpr rn .x + if sh = true then imm.setWidth 64 <<< 12 else imm.setWidth 64), ?_,
          write_pc _ _ _ _, putReg_ok hr rd fun ρ' hρ => ?_, rfl⟩
        · refine Eq.trans ?_ (congrArg (fun x => StepOut.next (advance (s.writeGpr rd .x x))) (sum_x _ _))
          show StepOut.next (advance (s.writeGprSp rd .x ((priv_step% addWithCarry) .x (s.readGprSp rn .x) _ false).1)) = _
          rw [writeGprSp_eq _ _ _ _ hrd, readGprSp_eq _ _ _ hrn]
        · rw [(ptrOf_ok (hr.core ρ' hρ) hp).2]
          exact mkPtr_add _ _ _ _ _
      · rename_i p hp
        cases h
        have hrn := (ptrOf_ok h0 hp).1
        refine ⟨s.writeGpr rd .x (s.readGpr rn .x + (0#64 - if sh = true then imm.setWidth 64 <<< 12 else imm.setWidth 64)), ?_,
          write_pc _ _ _ _, putReg_ok hr rd fun ρ' hρ => ?_, rfl⟩
        · refine Eq.trans ?_ (congrArg (fun x => StepOut.next (advance (s.writeGpr rd .x x))) (diff_x _ _))
          show StepOut.next (advance (s.writeGprSp rd .x ((priv_step% addWithCarry) .x (s.readGprSp rn .x) (~~~_) true).1)) = _
          rw [writeGprSp_eq _ _ _ _ hrd, readGprSp_eq _ _ _ hrn]
        · rw [(ptrOf_ok (hr.core ρ' hρ) hp).2]
          exact mkPtr_add _ _ _ _ _
      · cases h
  · rename_i rd rn rm k
    split at h
    · cases h
    · have ex : execInstr s raw (.addSubReg .add .x rd rn rm .lsl k) =
          .next (advance (s.writeGpr rd .x (s.readGpr rn .x + s.readGpr rm .x <<< (k.toNat % 64)))) :=
        congrArg (fun x => StepOut.next (advance (s.writeGpr rd .x x))) (sum_x _ _)
      split at h
      · rename_i p i hp hi
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨v, hv, rfl⟩ := h
        refine ⟨_, ex, write_pc _ _ _ _, putReg_ok hr rd fun ρ' hρ => ?_, rfl⟩
        have hc := hr.core ρ' hρ
        rw [(ptrOf_ok hc hp).2, rdE_ok hc.regs hi]
        exact ptrIdx_ok hv _ _ _
      · split at h
        · rename_i p i hp hi
          split at h
          · rename_i hk
            simp only [Option.map_eq_some_iff] at h
            obtain ⟨v, hv, rfl⟩ := h
            subst hk
            refine ⟨_, ex, write_pc _ _ _ _, putReg_ok hr rd fun ρ' hρ => ?_, rfl⟩
            have hc := hr.core ρ' hρ
            rw [(ptrOf_ok hc hp).2, rdE_ok hc.regs hi]
            have h1 := ptrIdx_ok hv s0 (bot u s0) ρ'
            rw [BitVec.shiftLeft_zero, BitVec.add_comm] at h1
            show RVok ρ' s0 (bot u s0) v (ev64 ρ' i + ptrV (bot u s0) ρ' p <<< 0)
            rw [BitVec.shiftLeft_zero]
            exact h1
          · cases h
        · cases h
  · rename_i rd rn rm k
    split at h
    · cases h
    · split at h
      · rename_i p i hp hi
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨v, hv, rfl⟩ := h
        refine ⟨s.writeGpr rd .x (s.readGpr rn .x + (0#64 - s.readGpr rm .x <<< (k.toNat % 64))),
          congrArg (fun x => StepOut.next (advance (s.writeGpr rd .x x))) (diff_x _ _), write_pc _ _ _ _,
          putReg_ok hr rd fun ρ' hρ => ?_, rfl⟩
        have hc := hr.core ρ' hρ
        rw [(ptrOf_ok hc hp).2, rdE_ok hc.regs hi]
        exact ptrBack_ok hv _ _ _
      · cases h
  · rename_i rd rn rm k
    split at h
    · rename_i p q hp hq
      split at h
      · rename_i hc
        obtain ⟨h1, h2⟩ := hc
        subst h1 h2
        cases h
        refine ⟨s.setNzcv (subFlags (n := 64) (s.readGpr rn .x) (s.readGpr rm .x)), ?_, rfl, ⟨fun ρ' hρ => ?_, hr.zone⟩, rfl⟩
        · have h3 := congrArg Prod.snd (awc_sub .x (s.readGpr rn .x) (s.readGpr rm .x))
          refine congrArg (fun x => StepOut.next (advance (s.setNzcv x))) (Eq.trans ?_ h3)
          have h4 : (priv_step% applyShift) .x .lsl (s.readGpr rm .x) 0 = s.readGpr rm .x := BitVec.shiftLeft_zero _
          exact congrArg (fun x => ((priv_step% addWithCarry) .x (s.readGpr rn .x) (~~~x) true).2) h4
        · have hc := hr.core ρ' hρ
          refine hc.of_same hc.regs (fun c g hg => ?_) (hc.vec.keep rfl fun _ => ⟨rfl, id, fun _ => id⟩) hc.sp hc.spLe rfl rfl
          have hz : (s.readGpr rn .x == s.readGpr rm .x) = (ev64 ρ' (ptrE p) == ev64 ρ' (ptrE q)) := by
            rw [(ptrOf_ok hc hp).2, (ptrOf_ok hc hq).2, ptrE_ev, ptrE_ev, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
            exact ⟨fun h => (BitVec.add_right_inj _).1 h, fun h => by rw [h]⟩
          cases c <;> cases hg
          · exact hz.symm
          · exact congrArg not hz.symm
      · cases h
    · cases h
  · rename_i rd rn rm ext k
    split at h
    · cases h
    · rename_i hrd
      split at h
      · rename_i p i hp hi
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨v, hv, rfl⟩ := h
        refine ⟨s.writeGpr rd .x (s.readGprSp rn .x + (priv_step% applyExtend) (s.readGpr rm .x) ext k.toNat), ?_,
          write_pc _ _ _ _, putReg_ok hr rd fun ρ' hρ => ?_, rfl⟩
        · refine Eq.trans ?_ (congrArg (fun x => StepOut.next (advance (s.writeGpr rd .x x))) (sum_x _ _))
          show StepOut.next (advance (s.writeGprSp rd .x ((priv_step% addWithCarry) .x (s.readGprSp rn .x) _ false).1)) = _
          rw [writeGprSp_eq _ _ _ _ hrd]
        · have hc := hr.core ρ' hρ
          rw [ptrSp_ok hc hp, ext_ok hc.regs hi]
          have h1 := ptrIdx_ok hv s0 (bot u s0) ρ'
          rwa [BitVec.shiftLeft_zero] at h1
      · cases h
  · cases h

structure PtrAddr (u : Fn) (s0 : State) (ρ : Env) (st st1 : St) (m : Mem) (s : State) (a : Where) (rt : Reg)
    (r : Except FaultKind (BitVec 64 × Option (Reg × BitVec 64))) (eff : BitVec 64) (wb : Option (Reg × BitVec 64)) : Prop where
  eq : r = .ok (eff, wb)
  alias : wbHasAlias rt wb = false
  addr : ∀ ρ', Agree st1.n ρ' ρ → eff = whereA u s0 ρ' a
  rel : Rel u s0 ρ st1 m (applyWb s wb)
  mem : (applyWb s wb).mem = s.mem
  n : st1.n = st.n

theorem ptrAddr_ok {u : Fn} {s0 : State} {ρ : Env} {st st1 : St} {m : Mem} {s : State} {w : Width} {rt : Reg}
    {addr : AddrMode} {a : Where} (h : ptrAddr st w rt addr = some (a, st1)) (hr : Rel u s0 ρ st m s) :
    ∃ eff wb, PtrAddr u s0 ρ st st1 m s a rt (evalAddr s (mwOf w) addr) eff wb := by
  have h0 := hr.core ρ (Agree.refl _ _)
  have hsc : (if (w == .w) = true then 2 else 3) = (mwOf w).scale := by cases w <;> rfl
  have al (b : Reg) (hb : b ≠ 31#5) : (true && b == Reg.sp && !isAligned (s.readGprSp b .x) 16) = false := by
    have : (b == Reg.sp) = false := beq_eq_false_iff_ne.2 hb
    rw [this]
    rfl
  have wb_ok {p : Nat × Nat × E} (d : BitVec 64) {b : Reg} (hb : ptrOf st b = some p) :
      Rel u s0 ρ { st with regs := putR st.regs b.toNat (mkPtr (ptrAdd p d) p.2.1 p.2.2) } m
        (applyWb s (some (b, s.readGpr b .x + d))) := by
    have h1 := (ptrOf_ok h0 hb).1
    show Rel _ _ _ _ _ (s.writeGprSp b .x _)
    rw [writeGprSp_eq _ _ _ _ h1]
    refine putReg_ok hr b fun ρ' hρ => ?_
    rw [(ptrOf_ok (hr.core ρ' hρ) hb).2]
    exact mkPtr_add _ _ _ _ _
  have at_ok {p : Nat × Nat × E} (d : BitVec 64) {b : Reg} (hb : ptrOf st b = some p) (ρ' : Env) (hρ : Agree st.n ρ' ρ) :
      s.readGpr b .x + d = whereA u s0 ρ' (ptrWhere (ptrAdd p d) p.2.1 p.2.2) := by
    rw [(ptrOf_ok (hr.core ρ' hρ) hb).2, ← ptrAdd_eq]
    exact ptrWhere_ok _ _ _ _ _ _
  have noA (b : Reg) (x : BitVec 64) (hne : rt ≠ b) : wbHasAlias rt (some (b, x)) = false := by
    have : (rt == b) = false := beq_eq_false_iff_ne.2 hne
    show (_ && rt == b) = false
    rw [this, Bool.and_false]
  cases addr with
  | unsignedOff b imm =>
    simp only [ptrAddr, Option.map_eq_some_iff] at h
    obtain ⟨p, hp, h⟩ := h
    cases h
    have h1 := (ptrOf_ok h0 hp).1
    refine ⟨_, none, ?_, rfl, at_ok _ hp, hr, rfl, rfl⟩
    unfold evalAddr
    dsimp only
    rw [al b h1, readGprSp_eq _ _ _ h1, ← hsc]
    rfl
  | unscaledOff b imm =>
    simp only [ptrAddr, Option.map_eq_some_iff] at h
    obtain ⟨p, hp, h⟩ := h
    cases h
    have h1 := (ptrOf_ok h0 hp).1
    refine ⟨_, none, ?_, rfl, at_ok _ hp, hr, rfl, rfl⟩
    unfold evalAddr
    dsimp only
    rw [al b h1, readGprSp_eq _ _ _ h1]
    rfl
  | preIdx b imm =>
    simp only [ptrAddr] at h
    split at h
    · cases h
    · rename_i hne
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨p, hp, h⟩ := h
      cases h
      have h1 := (ptrOf_ok h0 hp).1
      refine ⟨_, some (b, s.readGpr b .x + imm.signExtend 64), ?_, noA b _ hne, at_ok _ hp, wb_ok _ hp, applyWb_mem _ _, rfl⟩
      unfold evalAddr
      dsimp only
      rw [al b h1, readGprSp_eq _ _ _ h1]
      rfl
  | postIdx b imm =>
    simp only [ptrAddr] at h
    split at h
    · cases h
    · rename_i hne
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨p, hp, h⟩ := h
      cases h
      have h1 := (ptrOf_ok h0 hp).1
      refine ⟨s.readGpr b .x, some (b, s.readGpr b .x + imm.signExtend 64), ?_, noA b _ hne, fun ρ' hρ => ?_, wb_ok _ hp,
        applyWb_mem _ _, rfl⟩
      · unfold evalAddr
        dsimp only
        rw [al b h1, readGprSp_eq _ _ _ h1]
        rfl
      · rw [(ptrOf_ok (hr.core ρ' hρ) hp).2]
        exact ptrWhere_ok _ _ _ _ _ _
  | regOff b i ext sc =>
    simp only [ptrAddr, Option.bind_eq_some_iff] at h
    obtain ⟨p, hp, h⟩ := h
    split at h
    · cases h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨e, he, h⟩ := h
      cases h
      have h1 := (ptrOf_ok h0 hp).1
      refine ⟨s.readGpr b .x + (priv_step% applyExtend) (s.readGpr i .x) ext (if sc = true then (mwOf w).scale else 0), none, ?_, rfl,
        fun ρ' hρ => ?_, hr, rfl, rfl⟩
      · unfold evalAddr
        dsimp only
        rw [al b h1, readGprSp_eq _ _ _ h1]
        rfl
      · have hc := hr.core ρ' hρ
        have he' := ext_ok hc.regs he
        rw [hsc] at he'
        rw [he', (ptrOf_ok hc hp).2]
        show _ = bot u s0 + BitVec.ofNat 64 p.1 + ev64 ρ' (E.trim (.bin .add (shlE p.2.2 p.2.1) e))
        rw [show ev64 ρ' (E.trim (.bin .add (shlE p.2.2 p.2.1) e)) = ev64 ρ' (shlE p.2.2 p.2.1) + ev64 ρ' e from trim_ev ρ' _ .x,
          shlE_x]
        unfold ptrV
        exact BitVec.add_assoc _ _ _

theorem ptrMem_ok {u : Fn} {s0 : State} (hw : World u s0) {ρ : Env} {st : St} {m : Mem} {s : State} {i : Instr} {pc : Nat}
    {k : St → Res} {p : Prog} (h : ptrMem u.zone pc st i k = some (.ok p)) (hr : Rel u s0 ρ st m s) (raw : BitVec 32) :
    (∃ s', execInstr s raw i = .next (advance s') ∧ s'.pc = s.pc ∧ Goes u s0 k ρ st m p s') ∨ NoneAt u ρ st.n m p := by
  unfold ptrMem at h
  split at h
  · rename_i mw rt addr
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨w, hwd, ⟨a, st1⟩, ha, h⟩ := h
    have := widthOf_eq hwd
    subst this
    obtain ⟨eff, wb, hok⟩ := ptrAddr_ok ha hr
    have hn := hok.n
    rcases putCell_ok (x := s.readGpr rt w) (eff := eff) hw h hok.rel
      (fun ρ' hρ => rvOf_ok (hr.core ρ' (by rwa [hn] at hρ)).regs rt w) hok.addr with
      ⟨st', p', m', h1, h2, h3, h4, h5⟩ | h1
    · left
      have hc := str_exec hok.eq hok.alias
        (by rw [mw_bytes]; exact frame_mapped hw (hr.core ρ (Agree.refl _ _)) h3) raw
      rw [mw_width] at hc
      exact ⟨_, hc, by rw [writeMem_pc, applyWb_pc], st', ρ, p', m', h1, h2, fun C F => by rw [← hn]; exact h5 C F⟩
    · right
      rw [hn] at h1
      exact h1
  · rename_i mw rt addr
    split at h
    · cases h
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨w, hwd, ⟨a, st1⟩, ha, h⟩ := h
      have := widthOf_eq hwd
      subst this
      obtain ⟨eff, wb, hok⟩ := ptrAddr_ok ha hr
      have hn := hok.n
      rcases getCell_ok (eff := eff) h hok.rel hok.addr with ⟨v, st', ρ', p', h1, h2, h3, h4⟩ | h1
      · left
        rw [readMem_congr hok.mem] at h1
        have hc := ldr_exec hok.eq hok.alias h1 raw
        rw [mw_width] at hc
        exact ⟨_, hc, by rw [write_pc, applyWb_pc], st', ρ', p', m, h2, h3, fun C F => by rw [← hn]; exact h4 C F⟩
      · right
        rw [hn] at h1
        exact h1
  · cases h

theorem ptrRes_ok {u : Fn} {s0 : State} (hw : World u s0) {ρ : Env} {st : St} {m : Mem} {s : State} {i : Instr} {pc : Nat}
    {k : St → Res} {p : Prog} (h : ptrRes u.zone pc st i k = some (.ok p)) (hr : Rel u s0 ρ st m s) (raw : BitVec 32) :
    (∃ s', execInstr s raw i = .next (advance s') ∧ s'.pc = s.pc ∧ Goes u s0 k ρ st m p s') ∨ NoneAt u ρ st.n m p := by
  unfold ptrRes at h
  split at h
  · rename_i st' hs
    obtain ⟨s', h1, h2, h3, h4⟩ := ptrI_ok hs hr raw
    exact .inl ⟨s', h1, h2, st', ρ, p, m, Option.some.inj h, h3, fun _ _ => by rw [h4]⟩
  · exact ptrMem_ok hw h hr raw

end A64Run
