import A64Run.Block
import A64Run.Forms

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

theorem mkPtr_ok {rbase : Nat → BitVec 64} (ρ : Env) (s0 : State) (bt : BitVec 64) (k s : Nat) (e : E) :
    RVok ρ s0 bt (mkPtr k s e) (bt + BitVec.ofNat 64 k + ev64 ρ e <<< s) rbase := by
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

theorem mkPtr_add {rbase : Nat → BitVec 64} (s0 : State) (bt : BitVec 64) (ρ : Env) (p : Nat × Nat × E) (d : BitVec 64) :
    RVok ρ s0 bt (mkPtr (ptrAdd p d) p.2.1 p.2.2) (ptrV bt ρ p + d) rbase := by
  rw [← ptrAdd_eq]
  exact mkPtr_ok _ _ _ _ _ _

theorem shl_mix (a b : BitVec 64) {x y m : Nat} (hx : m ≤ x) (hy : m ≤ y) :
    (a <<< (x - m) + b <<< (y - m)) <<< m = a <<< x + b <<< y := by
  have h (c : BitVec 64) {z : Nat} (hz : m ≤ z) : c <<< z = (c <<< (z - m)) <<< m := by
    rw [← BitVec.shiftLeft_add, Nat.sub_add_cancel hz]
  rw [h a hx, h b hy, BitVec.shiftLeft_eq_mul_twoPow, BitVec.shiftLeft_eq_mul_twoPow (x := a <<< _), BitVec.shiftLeft_eq_mul_twoPow (x := b <<< _),
    BitVec.add_mul]

theorem ptrMix_ok {rbase : Nat → BitVec 64} (p : Nat × Nat × E) (i : E) (s : Nat) (s0 : State) (bt : BitVec 64) (ρ : Env) :
    RVok ρ s0 bt (ptrMix p i s) (ptrV bt ρ p + ev64 ρ i <<< s) rbase := by
  show _ = bt + BitVec.ofNat 64 p.1 + ev64 ρ (E.trim _) <<< min p.2.1 s
  rw [show ev64 ρ (E.trim (.bin .add (shlE p.2.2 (p.2.1 - min p.2.1 s)) (shlE i (s - min p.2.1 s)))) =
    ev64 ρ (shlE p.2.2 (p.2.1 - min p.2.1 s)) + ev64 ρ (shlE i (s - min p.2.1 s)) from trim_ev ρ _ .x, shlE_x, shlE_x,
    shl_mix _ _ (Nat.min_le_left _ _) (Nat.min_le_right _ _)]
  unfold ptrV
  exact BitVec.add_assoc _ _ _

theorem ptrIdx_ok {rbase : Nat → BitVec 64} {p : Nat × Nat × E} {i : E} {s : Nat} {v : RV} (h : ptrIdx p i s = some v) (s0 : State) (bt : BitVec 64)
    (ρ : Env) : RVok ρ s0 bt v (ptrV bt ρ p + ev64 ρ i <<< s) rbase := by
  unfold ptrIdx at h
  split at h
  · cases h
    exact mkPtr_add _ _ _ _ _
  · cases h
    split
    · rename_i hz
      show ptrV bt ρ p + _ = bt + BitVec.ofNat 64 p.1 + _
      unfold ptrV
      rw [hz, lit0_shl, BitVec.add_zero]
    · exact ptrMix_ok _ _ _ _ _ _

theorem ptrBack_ok {rbase : Nat → BitVec 64} {p : Nat × Nat × E} {i : E} {s : Nat} {v : RV} (h : ptrBack p i s = some v) (s0 : State) (bt : BitVec 64)
    (ρ : Env) : RVok ρ s0 bt v (ptrV bt ρ p + (0#64 - ev64 ρ i <<< s)) rbase := by
  unfold ptrBack at h
  have hn : 0#64 - ev64 ρ i <<< s = (0#64 - ev64 ρ i) <<< s := by
    rw [BitVec.zero_sub, BitVec.zero_sub, BitVec.shiftLeft_eq_mul_twoPow, BitVec.shiftLeft_eq_mul_twoPow, BitVec.neg_mul]
  split at h
  · cases h
    exact mkPtr_add _ _ _ _ _
  · cases h
    rw [hn]
    split
    · rename_i hz
      show ptrV bt ρ p + _ = bt + BitVec.ofNat 64 p.1 + (0#64 - ev64 ρ i) <<< s
      unfold ptrV
      rw [hz, lit0_shl, BitVec.add_zero]
    · exact ptrMix_ok p (.bin .sub (.lit 0) i) s s0 bt ρ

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

theorem ptrOf_ok {rbase : Nat → BitVec 64} {u : Fn} {ρ : Env} {s0 : State} {st : St} {s : State} (h : Core u ρ s0 st s rbase) {r : Reg} {p : Nat × Nat × E}
    (hp : ptrOf st r = some p) : r ≠ 31#5 ∧ s.readGpr r .x = ptrV (bot u s0) ρ p := ptrRead h.regs hp

theorem ptrSp_ok {rbase : Nat → BitVec 64} {u : Fn} {ρ : Env} {s0 : State} {st : St} {s : State} (h : Core u ρ s0 st s rbase) {r : Reg} {p : Nat × Nat × E}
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

theorem putReg_ok {rbase : Nat → BitVec 64} {u : Fn} {s0 : State} {ρ : Env} {st : St} {m : Mem} {s : State} (hr : Rel u s0 ρ st m s rbase) (rd : Reg) {rv : RV}
    {x : BitVec 64} (hx : ∀ ρ', Agree st.n ρ' ρ → RVok ρ' s0 (bot u s0) rv x rbase) :
    Rel u s0 ρ { st with regs := putR st.regs rd.toNat rv } m (s.writeGpr rd .x x) rbase :=
  ⟨fun ρ' hρ => reg_write (hr.core ρ' hρ) (hx ρ' hρ) st.n, hr.zone.of_mem (write_mem _ _ _ _)⟩

theorem sum_x (a b : BitVec 64) : ((priv_step% addWithCarry) .x a b false).1 = a + b := congrArg Prod.fst (awc_add .x a b)

theorem diff_x (a b : BitVec 64) : ((priv_step% addWithCarry) .x a (~~~b) true).1 = a + (0#64 - b) := by
  rw [BitVec.zero_sub, ← BitVec.sub_eq_add_neg]
  exact congrArg Prod.fst (awc_sub .x a b)

theorem ptrI_ok {rbase : Nat → BitVec 64} {u : Fn} {s0 : State} {ρ : Env} {st st' : St} {m : Mem} {s : State} {i : Instr}
    (h : ptrI st i = some st') (hr : Rel u s0 ρ st m s rbase) (raw : BitVec 32) :
    ∃ s', execInstr s raw i = .next (advance s') ∧ s'.pc = s.pc ∧ Rel u s0 ρ st' m s' rbase ∧ st'.n = st.n := by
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
            have h1 := ptrIdx_ok (rbase := rbase) hv s0 (bot u s0) ρ'
            rw [BitVec.shiftLeft_zero, BitVec.add_comm] at h1
            show RVok ρ' s0 (bot u s0) v (ev64 ρ' i + ptrV (bot u s0) ρ' p <<< 0) rbase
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
          have h1 := ptrIdx_ok (rbase := rbase) hv s0 (bot u s0) ρ'
          rwa [BitVec.shiftLeft_zero] at h1
      · cases h
  · cases h

structure PtrAddr (u : Fn) (s0 : State) (ρ : Env) (st st1 : St) (m : Mem) (s : State) (a : Where) (rt : Reg)
    (r : Except FaultKind (BitVec 64 × Option (Reg × BitVec 64))) (eff : BitVec 64) (wb : Option (Reg × BitVec 64))
    (rbase : Nat → BitVec 64 := fun _ => 0#64) : Prop where
  eq : r = .ok (eff, wb)
  alias : wbHasAlias rt wb = false
  addr : ∀ ρ', Agree st1.n ρ' ρ → eff = whereA u s0 ρ' a
  rel : Rel u s0 ρ st1 m (applyWb s wb) rbase
  mem : (applyWb s wb).mem = s.mem
  n : st1.n = st.n

theorem ptrAddr_ok {rbase : Nat → BitVec 64} {u : Fn} {s0 : State} {ρ : Env} {st st1 : St} {m : Mem} {s : State} {w : MemWidth} {rt : Reg}
    {addr : AddrMode} {a : Where} (h : ptrAddr st w rt addr = some (a, st1)) (hr : Rel u s0 ρ st m s rbase) :
    ∃ eff wb, PtrAddr u s0 ρ st st1 m s a rt (evalAddr s w addr) eff wb rbase := by
  have h0 := hr.core ρ (Agree.refl _ _)
  have al (b : Reg) (hb : b ≠ 31#5) : (true && b == Reg.sp && !isAligned (s.readGprSp b .x) 16) = false := by
    have : (b == Reg.sp) = false := beq_eq_false_iff_ne.2 hb
    rw [this]
    rfl
  have wb_ok {p : Nat × Nat × E} (d : BitVec 64) {b : Reg} (hb : ptrOf st b = some p) :
      Rel u s0 ρ { st with regs := putR st.regs b.toNat (mkPtr (ptrAdd p d) p.2.1 p.2.2) } m
        (applyWb s (some (b, s.readGpr b .x + d))) rbase := by
    have h1 := (ptrOf_ok h0 hb).1
    show Rel _ _ _ _ _ (s.writeGprSp b .x _) rbase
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
    rw [al b h1, readGprSp_eq _ _ _ h1]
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
    unfold ptrAddr at h
    dsimp only at h
    split at h
    · rename_i p hp
      split at h
      · cases h
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨e, he, h⟩ := h
        cases h
        have h1 := (ptrOf_ok h0 hp).1
        refine ⟨s.readGpr b .x + (priv_step% applyExtend) (s.readGpr i .x) ext (if sc = true then w.scale else 0), none, ?_, rfl,
          fun ρ' hρ => ?_, hr, rfl, rfl⟩
        · unfold evalAddr
          dsimp only
          rw [al b h1, readGprSp_eq _ _ _ h1]
          rfl
        · have hc := hr.core ρ' hρ
          have he' := ext_ok hc.regs he
          rw [he', (ptrOf_ok hc hp).2]
          show _ = bot u s0 + BitVec.ofNat 64 p.1 + ev64 ρ' (E.trim (.bin .add (shlE p.2.2 p.2.1) e))
          rw [show ev64 ρ' (E.trim (.bin .add (shlE p.2.2 p.2.1) e)) = ev64 ρ' (shlE p.2.2 p.2.1) + ev64 ρ' e from trim_ev ρ' _ .x,
            shlE_x]
          unfold ptrV
          exact BitVec.add_assoc _ _ _
    · by_cases hcond : b = 31#5 ∨ (ext ≠ .uxtx ∧ ext ≠ .sxtx) ∨ (if sc then w.scale else 0) ≠ 0
      · rw [ite_eq_left hcond] at h
        cases h
      · rw [ite_eq_right hcond] at h
        rw [not_or, not_or, Decidable.not_not] at hcond
        obtain ⟨h1, hext, hsc⟩ := hcond
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨p, hp, e, he, h⟩ := h
        cases h
        have hx (x : BitVec 64) : (priv_step% applyExtend) x ext 0 = x := by
          have : ext = .uxtx ∨ ext = .sxtx := by
            cases ext <;> first | exact .inl rfl | exact .inr rfl | exact absurd ⟨nofun, nofun⟩ hext
          rcases this with rfl | rfl
          · exact BitVec.shiftLeft_zero _
          · exact BitVec.shiftLeft_zero _
        refine ⟨s.readGpr b .x + s.readGpr i .x, none, ?_, rfl, fun ρ' hρ => ?_, hr, rfl, rfl⟩
        · unfold evalAddr
          dsimp only
          rw [al b h1, readGprSp_eq _ _ _ h1]
          show Except.ok (s.readGpr b .x + (priv_step% applyExtend) (s.readGpr i .x) ext (if sc = true then w.scale else 0), none) = _
          rw [hsc, hx]
        · have hc := hr.core ρ' hρ
          rw [rdE_ok hc.regs he, (ptrOf_ok hc hp).2]
          show _ = bot u s0 + BitVec.ofNat 64 p.1 + ev64 ρ' (E.trim (.bin .add (shlE p.2.2 p.2.1) e))
          rw [show ev64 ρ' (E.trim (.bin .add (shlE p.2.2 p.2.1) e)) = ev64 ρ' (shlE p.2.2 p.2.1) + ev64 ρ' e from trim_ev ρ' _ .x,
            shlE_x]
          unfold ptrV
          rw [BitVec.add_comm]
          exact BitVec.add_assoc _ _ _

theorem ptrPair_ok {rbase : Nat → BitVec 64} {u : Fn} {s0 : State} {ρ : Env} {st st1 : St} {m : Mem} {s : State} {w : Width} {r1 r2 : Reg}
    {addr : PairAddrMode} {a b : Where} (h : ptrPair st w r1 r2 addr = some (a, b, st1)) (hr : Rel u s0 ρ st m s rbase) :
    ∃ eff wb, PtrAddr u s0 ρ st st1 m s a r1 (evalPairAddr s w addr) eff wb rbase ∧ wbHasAlias r2 wb = false ∧
      ∀ ρ', Agree st1.n ρ' ρ → eff + BitVec.ofNat 64 (bytesOf w) = whereA u s0 ρ' b := by
  have h0 := hr.core ρ (Agree.refl _ _)
  have al (b : Reg) (hb : b ≠ 31#5) : (b == Reg.sp && !isAligned (s.readGprSp b .x) 16) = false := by
    have : (b == Reg.sp) = false := beq_eq_false_iff_ne.2 hb
    rw [this]
    rfl
  have wb_ok {p : Nat × Nat × E} (d : BitVec 64) {b : Reg} (hb : ptrOf st b = some p) :
      Rel u s0 ρ { st with regs := putR st.regs b.toNat (mkPtr (ptrAdd p d) p.2.1 p.2.2) } m
        (applyWb s (some (b, s.readGpr b .x + d))) rbase := by
    have h1 := (ptrOf_ok h0 hb).1
    show Rel _ _ _ _ _ (s.writeGprSp b .x _) rbase
    rw [writeGprSp_eq _ _ _ _ h1]
    refine putReg_ok hr b fun ρ' hρ => ?_
    rw [(ptrOf_ok (hr.core ρ' hρ) hb).2]
    exact mkPtr_add _ _ _ _ _
  have at_ok {p : Nat × Nat × E} (d : BitVec 64) {b : Reg} (hb : ptrOf st b = some p) (ρ' : Env) (hρ : Agree st.n ρ' ρ) :
      s.readGpr b .x + d = whereA u s0 ρ' (ptrWhere (ptrAdd p d) p.2.1 p.2.2) := by
    rw [(ptrOf_ok (hr.core ρ' hρ) hb).2, ← ptrAdd_eq]
    exact ptrWhere_ok _ _ _ _ _ _
  have next (k n t : Nat) (e : E) (ρ' : Env) :
      whereA u s0 ρ' (ptrWhere k t e) + BitVec.ofNat 64 n = whereA u s0 ρ' (ptrWhere (k + n) t e) := by
    rw [← ptrWhere_ok, ← ptrWhere_ok]
    rw [← add_off, BitVec.add_assoc, BitVec.add_comm _ (BitVec.ofNat 64 n), ← BitVec.add_assoc]
  have noA (r b : Reg) (x : BitVec 64) (hne : ¬ r = b) : wbHasAlias r (some (b, x)) = false := by
    have : (r == b) = false := beq_eq_false_iff_ne.2 hne
    show (_ && r == b) = false
    rw [this, Bool.and_false]
  cases addr with
  | off b imm =>
    simp only [ptrPair, ptrPair.two, Option.map_eq_some_iff] at h
    obtain ⟨p, hp, h⟩ := h
    cases h
    have h1 := (ptrOf_ok h0 hp).1
    have h2 := at_ok (imm.signExtend 64 <<< (if w == .w then 2 else 3)) hp
    refine ⟨_, none, ⟨?_, rfl, h2, hr, rfl, rfl⟩, rfl, fun ρ' hρ => by rw [h2 ρ' hρ]; exact next _ _ _ _ _⟩
    unfold evalPairAddr
    dsimp only
    rw [al b h1, readGprSp_eq _ _ _ h1]
    cases w <;> rfl
  | preIdx b imm =>
    simp only [ptrPair, ptrPair.two] at h
    split at h
    · cases h
    · rename_i hne
      rw [not_or] at hne
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨p, hp, h⟩ := h
      cases h
      have h1 := (ptrOf_ok h0 hp).1
      have h2 := at_ok (imm.signExtend 64 <<< (if w == .w then 2 else 3)) hp
      refine ⟨_, some (b, s.readGpr b .x + imm.signExtend 64 <<< (if w == .w then 2 else 3)),
        ⟨?_, noA r1 b _ hne.1, h2, wb_ok _ hp, applyWb_mem _ _, rfl⟩, noA r2 b _ hne.2,
        fun ρ' hρ => by rw [h2 ρ' hρ]; exact next _ _ _ _ _⟩
      unfold evalPairAddr
      dsimp only
      rw [al b h1, readGprSp_eq _ _ _ h1]
      cases w <;> rfl
  | postIdx b imm =>
    simp only [ptrPair, ptrPair.two] at h
    split at h
    · cases h
    · rename_i hne
      rw [not_or] at hne
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨p, hp, h⟩ := h
      cases h
      have h1 := (ptrOf_ok h0 hp).1
      have h2 (ρ' : Env) (hρ : Agree st.n ρ' ρ) : s.readGpr b .x = whereA u s0 ρ' (ptrWhere p.1 p.2.1 p.2.2) := by
        rw [(ptrOf_ok (hr.core ρ' hρ) hp).2]
        exact ptrWhere_ok _ _ _ _ _ _
      refine ⟨s.readGpr b .x, some (b, s.readGpr b .x + imm.signExtend 64 <<< (if w == .w then 2 else 3)),
        ⟨?_, noA r1 b _ hne.1, h2, wb_ok _ hp, applyWb_mem _ _, rfl⟩, noA r2 b _ hne.2,
        fun ρ' hρ => by rw [h2 ρ' hρ]; exact next _ _ _ _ _⟩
      unfold evalPairAddr
      dsimp only
      rw [al b h1, readGprSp_eq _ _ _ h1]
      cases w <;> rfl

theorem ptrMem_ok {rbase : Nat → BitVec 64} {u : Fn} {s0 : State} (hw : World u s0) {ρ : Env} {st : St} {m : Mem} {s : State} {i : Instr} {pc : Nat}
    {k : St → Res} {p : Prog} (h : ptrMem u.zone pc st i k = some (.ok p)) (hr : Rel u s0 ρ st m s rbase) (raw : BitVec 32) :
    (∃ s', execInstr s raw i = .next (advance s') ∧ s'.pc = s.pc ∧ Goes u s0 k ρ st m p s' rbase) ∨ NoneAt u ρ st.n m p := by
  unfold ptrMem at h
  split at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨a, st1⟩, ha, h⟩ := h
    obtain ⟨eff, wb, hok⟩ := ptrAddr_ok ha hr
    exact str_go hw h hr hok.eq hok.alias hok.addr hok.rel hok.n raw
  · split at h
    · cases h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨a, st1⟩, ha, h⟩ := h
      obtain ⟨eff, wb, hok⟩ := ptrAddr_ok ha hr
      exact ldr_go h hok.eq hok.alias hok.addr hok.rel hok.n raw
  · split at h
    · cases h
    · rename_i hc
      rw [not_or] at hc
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨a, st1⟩, ha, h⟩ := h
      obtain ⟨eff, wb, hok⟩ := ptrAddr_ok ha hr
      exact ldrs_go hc.1 hc.2 h hok.eq hok.alias hok.addr hok.rel hok.n raw
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨a, b, st1⟩, ha, h⟩ := h
    obtain ⟨eff, wb, hok, h2, h3⟩ := ptrPair_ok ha hr
    exact stp_go hw h hr hok.eq hok.alias h2 hok.addr h3 hok.rel hok.n raw
  · split at h
    · cases h
    · rename_i hc
      simp only [not_or] at hc
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨a, b, st1⟩, ha, h⟩ := h
      obtain ⟨eff, wb, hok, h2, h3⟩ := ptrPair_ok ha hr
      exact ldp_go hc.2.2 h hok.eq hok.alias h2 hok.addr h3 hok.rel hok.n raw
  · cases h

theorem capE_ok (e : E) : ∀ (ρ : Env) (w : Width), (e.ev ρ w).toNat ≤ capE e := by
  have any (ρ : Env) (w : Width) (e : E) : (e.ev ρ w).toNat ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.le_of_lt (e.ev ρ w).isLt) (by cases w <;> decide)
  induction e with
  | lit n => intro ρ w; exact Nat.le_trans (Nat.le_of_eq (BitVec.toNat_ofNat _ _)) (Nat.mod_le _ _)
  | low a ih =>
    intro ρ w
    refine Nat.le_trans ?_ (ih ρ .w)
    cases w
    · exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_of_eq (BitVec.toNat_setWidth _ _)) (Nat.mod_le _ _)
  | bin o a b iha ihb =>
    intro ρ w
    cases o <;> first
      | exact any ρ w _
      | exact Nat.le_min.2 ⟨Nat.le_trans (Nat.le_of_eq (BitVec.toNat_and _ _)) (Nat.le_trans Nat.and_le_left (iha ρ w)),
          Nat.le_trans (Nat.le_of_eq (BitVec.toNat_and _ _)) (Nat.le_trans Nat.and_le_right (ihb ρ w))⟩
  | _ => intro ρ w; exact any ρ w _

theorem or_low {a b : BitVec 64} {t : Nat} (ha : a.toNat % 2 ^ t = 0) (hb : b.toNat < 2 ^ t) : a ||| b = a + b := by
  apply BitVec.eq_of_toNat_eq
  have h1 := Nat.two_pow_add_eq_or_of_lt (i := t) hb (a.toNat / 2 ^ t)
  rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero ha), ← BitVec.toNat_or] at h1
  rw [BitVec.toNat_add, h1, Nat.mod_eq_of_lt (a ||| b).isLt]

theorem shl_div (x : BitVec 64) {s t : Nat} (ht : t ≤ s) (h4 : t ≤ 4) : (x <<< s).toNat % 2 ^ t = 0 := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : t ≤ 64))]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 ht) (Nat.dvd_mul_left _ _))

theorem add_low {a b : BitVec 64} {t : Nat} (h4 : t ≤ 4) (ha : a.toNat % 2 ^ t = 0) (hb : b.toNat % 2 ^ t = 0) : (a + b).toNat % 2 ^ t = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : t ≤ 64)), Nat.add_mod, ha, hb]
  exact Nat.zero_mod _

theorem bot_low {u : Fn} {s0 : State} (hw : World u s0) {t : Nat} (h4 : t ≤ 4) : (bot u s0).toNat % 2 ^ t = 0 := by
  have h : (bot u s0).toNat % 2 ^ 4 = 0 := by
    have e1 := hw.spAl
    have e2 := hw.depthAl
    have e3 := hw.depthLt
    unfold bot bottom
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 h4) (Nat.dvd_of_mod_eq_zero h))

theorem ptrLow_le (p : Nat × Nat × E) : ptrLow p ≤ 4 := by
  unfold ptrLow
  split
  · exact Nat.le_refl _
  · exact Nat.min_le_left _ _

theorem orLow_ok {u : Fn} {s0 : State} (hw : World u s0) {ρ : Env} {p : Nat × Nat × E} {n : Nat} (h : orLow p n = true) :
    (ptrV (bot u s0) ρ p).toNat % 2 ^ ptrLow p = 0 ∧ n < 2 ^ ptrLow p := by
  unfold orLow at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have h4 := ptrLow_le p
  refine ⟨?_, h.2⟩
  unfold ptrV
  refine add_low h4 (add_low h4 (bot_low hw h4) ?_) ?_
  · rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : ptrLow p ≤ 64))]
    exact h.1
  · by_cases hz : p.2.2 = .lit 0
    · rw [hz, lit0_shl]
      exact Nat.zero_mod _
    · have h5 : ptrLow p ≤ p.2.1 := by
        unfold ptrLow
        rw [ite_eq_right hz]
        exact Nat.min_le_right _ _
      exact shl_div _ h5 h4

theorem orI_ok {rbase : Nat → BitVec 64} {u : Fn} {s0 : State} (hw : World u s0) {ρ : Env} {st st' : St} {m : Mem} {s : State} {i : Instr}
    (h : orI st i = some st') (hr : Rel u s0 ρ st m s rbase) (raw : BitVec 32) :
    ∃ s', execInstr s raw i = .next (advance s') ∧ s'.pc = s.pc ∧ Rel u s0 ρ st' m s' rbase ∧ st'.n = st.n := by
  have h0 := hr.core ρ (Agree.refl _ _)
  have shl (x : BitVec 64) (k c t : Nat) (h1 : x.toNat ≤ c) (h2 : c * 2 ^ k < 2 ^ t) : (x <<< k).toNat < 2 ^ t := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ h1) h2)
  unfold orI at h
  split at h
  · rename_i rd rn rm k
    split at h
    · cases h
    · split at h
      · rename_i p i hp hi
        split at h
        · rename_i hc
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨v, hv, rfl⟩ := h
          refine ⟨s.writeGpr rd .x (s.readGpr rn .x ||| s.readGpr rm .x <<< (k.toNat % 64)), rfl, write_pc _ _ _ _,
            putReg_ok hr rd fun ρ' hρ => ?_, rfl⟩
          have hc' := hr.core ρ' hρ
          obtain ⟨g1, g2⟩ := orLow_ok hw (ρ := ρ') hc
          have g3 : s.readGpr rm .x = i.ev ρ' .x := rdE_ok hc'.regs hi
          rw [(ptrOf_ok hc' hp).2, g3, or_low g1 (shl _ _ _ _ (capE_ok i ρ' .x) g2)]
          exact ptrIdx_ok hv _ _ _
        · cases h
      · cases h
  · rename_i rd rn n immr imms
    split at h
    · cases h
    · rename_i hrd
      split at h
      · rename_i p mk tm hp hm
        split at h
        · rename_i hc
          cases h
          refine ⟨s.writeGpr rd .x (s.readGpr rn .x ||| mk), ?_, write_pc _ _ _ _, putReg_ok hr rd fun ρ' hρ => ?_, rfl⟩
          · unfold execInstr
            rw [hm]
            show StepOut.next (advance (s.writeGprSp rd .x (s.readGpr rn .x ||| mk))) = _
            rw [writeGprSp_eq _ _ _ _ hrd]
          · obtain ⟨g1, g2⟩ := orLow_ok hw (ρ := ρ') hc
            rw [(ptrOf_ok (hr.core ρ' hρ) hp).2, or_low g1 g2]
            exact mkPtr_add _ _ _ _ _
        · cases h
      · cases h
  · cases h

theorem orT_ok {rbase : Nat → BitVec 64} {u : Fn} {s0 : State} (hw : World u s0) {ρ : Env} {st st' : St} {m : Mem} {s : State} {i : Instr} {c : Cnd}
    (h : orT u.zone st i = some (c, st')) (hr : Rel u s0 ρ st m s rbase) (raw : BitVec 32) :
    u.size ≠ 0 ∧ st'.n = st.n ∧ (c.ev ρ = true → ∃ s', execInstr s raw i = .next (advance s') ∧ s'.pc = s.pc ∧ Rel u s0 ρ st' m s' rbase) := by
  unfold orT at h
  split at h
  · rename_i rd rn rm k
    split at h
    · cases h
    · rename_i hz
      split at h
      · rename_i p i hp hi
        split at h
        · rename_i hc
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨v, hv, h⟩ := h
          cases h
          refine ⟨(not_or.1 hz).2, rfl, fun hb => ?_⟩
          have g3 (ρ' : Env) (hρ : Agree st.n ρ' ρ) : s.readGpr rm .x = i.ev ρ' .x := rdE_ok (hr.core ρ' hρ).regs hi
          have hlt : (i.ev ρ .x).toNat < 2 ^ (ptrLow p - k.toNat % 64) := by
            have h4 := ptrLow_le p
            have h5 : (i.ev ρ .x).toNat < (BitVec.ofNat 64 (2 ^ (ptrLow p - k.toNat % 64))).toNat := of_decide_eq_true hb
            rw [BitVec.toNat_ofNat] at h5
            exact Nat.lt_of_lt_of_le h5 (Nat.mod_le _ _)
          refine ⟨s.writeGpr rd .x (s.readGpr rn .x ||| s.readGpr rm .x <<< (k.toNat % 64)), rfl, write_pc _ _ _ _,
            putReg_ok hr rd fun ρ' hρ => ?_⟩
          have hc' := hr.core ρ' hρ
          have h6 : orLow p 0 = true := by
            unfold orLow
            rw [hc.1, decide_eq_true (Nat.two_pow_pos _)]
            rfl
          have g1 := (orLow_ok hw (ρ := ρ') h6).1
          have g2 : (i.ev ρ' .x <<< (k.toNat % 64)).toNat < 2 ^ ptrLow p := by
            rw [← g3 ρ' hρ, g3 ρ (Agree.refl _ _), BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
            refine Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos _)) ?_)
            rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hc.2)]
          have g4 : s.readGpr rn .x ||| s.readGpr rm .x <<< (k.toNat % 64) = ptrV (bot u s0) ρ' p + ev64 ρ' i <<< (k.toNat % 64) := by
            rw [(ptrOf_ok hc' hp).2, g3 ρ' hρ]
            exact or_low g1 g2
          exact Eq.mpr (congrArg (fun x => RVok ρ' s0 (bot u s0) v x _) g4) (ptrIdx_ok hv _ _ _)
        · cases h
      · cases h
  · cases h

theorem stuckP_none {rw : Width} (C : Calls) (F : Blocks rw) (n : Nat) (ρ : Env) (m : Mem) : stuckP.run C F n ρ m = none := rfl

theorem orRes_ok {rbase : Nat → BitVec 64} {u : Fn} {s0 : State} (hw : World u s0) {ρ : Env} {st : St} {m : Mem} {s : State} {i : Instr} {pc : Nat}
    {k : St → Res} {p : Prog} (h : orRes u.zone pc st i k = some (.ok p)) (hr : Rel u s0 ρ st m s rbase) (raw : BitVec 32) :
    (∃ s', execInstr s raw i = .next (advance s') ∧ s'.pc = s.pc ∧ Goes u s0 k ρ st m p s' rbase) ∨ NoneAt u ρ st.n m p := by
  unfold orRes at h
  split at h
  · rename_i c st' hs
    obtain ⟨h1, h2, h3⟩ := orT_ok hw hs hr raw
    have h := Option.some.inj h
    unfold Res.map at h
    split at h
    · rename_i q hq
      cases h
      cases hb : c.ev ρ with
      | true =>
        obtain ⟨s', g1, g2, g3⟩ := h3 hb
        refine .inl ⟨s', g1, g2, st', ρ, q, m, hq, g3, fun C F => ?_⟩
        rw [h2]
        simp only [Prog.run, hb, ite_true]
      | false =>
        refine .inr ⟨fun C F => ?_, h1⟩
        simp only [Prog.run, hb, Bool.false_eq_true, ite_false]
        exact stuckP_none C F _ _ _
    · cases h
  · exact ptrMem_ok hw h hr raw

theorem ptrRes_ok {rbase : Nat → BitVec 64} {u : Fn} {s0 : State} (hw : World u s0) {ρ : Env} {st : St} {m : Mem} {s : State} {i : Instr} {pc : Nat}
    {k : St → Res} {p : Prog} (h : ptrRes u.zone pc st i k = some (.ok p)) (hr : Rel u s0 ρ st m s rbase) (raw : BitVec 32) :
    (∃ s', execInstr s raw i = .next (advance s') ∧ s'.pc = s.pc ∧ Goes u s0 k ρ st m p s' rbase) ∨ NoneAt u ρ st.n m p := by
  unfold ptrRes at h
  split at h
  · rename_i st' hs
    obtain ⟨s', h1, h2, h3, h4⟩ := ptrI_ok hs hr raw
    exact .inl ⟨s', h1, h2, st', ρ, p, m, Option.some.inj h, h3, fun _ _ => by rw [h4]⟩
  · split at h
    · rename_i st' hs
      obtain ⟨s', h1, h2, h3, h4⟩ := orI_ok hw hs hr raw
      exact .inl ⟨s', h1, h2, st', ρ, p, m, Option.some.inj h, h3, fun _ _ => by rw [h4]⟩
    · exact orRes_ok hw h hr raw

end A64Run
