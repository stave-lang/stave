import A64Run.Rel

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

theorem depth_wrap {u : Fn} {s0 : State} {k : Nat} (h : k < 2 ^ 64) :
    (bot u s0 + BitVec.ofNat 64 k - bottom s0.sp u.sig.depth).toNat = k := by
  rw [show bottom s0.sp u.sig.depth = bot u s0 from rfl, sub_self_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem inStack {u : Fn} {s0 : State} (hw : World u s0) {k : Nat} (h : k < u.sig.depth) :
    InStack s0.sp u.sig.depth (bot u s0 + BitVec.ofNat 64 k) := by
  have := hw.depthLt
  unfold InStack
  rw [depth_wrap (by omega)]
  exact h

theorem move_ok {depth k t : Nat} {d : BitVec 64} (h : moveOff depth k d = some t) (b : BitVec 64) :
    b + BitVec.ofNat 64 k + d = b + BitVec.ofNat 64 t ∧ t ≤ depth := by
  unfold moveOff at h
  dsimp only at h
  split at h
  · rename_i hle
    cases h
    refine ⟨?_, hle⟩
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc]
  · cases h

theorem base_ok {u : Fn} {ρ : Env} {s0 : State} {st : St} {s : State} (h : Core u ρ s0 st s) {r : Reg} {k : Nat}
    (hb : frameBase st r = some k) : s.readGprSp r .x = bot u s0 + BitVec.ofNat 64 k := by
  unfold frameBase at hb
  split at hb
  · rename_i h31
    subst h31
    cases hb
    exact h.sp
  · rename_i h31
    rw [readGprSp_eq _ _ _ h31, readGpr_eq]
    have hv := (h.regs r.toNat (toNat_lt h31)).1
    split at hb
    · rename_i k' heq
      cases hb
      rw [heq] at hv
      exact hv
    · cases hb

theorem setBase_ok {u : Fn} {ρ : Env} {s0 : State} {st : St} {s : State} (h : Core u ρ s0 st s) (r : Reg) {k : Nat}
    (hk : k ≤ u.sig.depth) : Core u ρ s0 (setBase st r k) (s.writeGprSp r .x (bot u s0 + BitVec.ofNat 64 k)) := by
  unfold setBase
  split
  · rename_i h31
    subst h31
    exact h.of_same h.regs h.fl h.vec rfl hk rfl rfl
  · rename_i h31
    rw [writeGprSp_eq _ _ _ _ h31]
    refine h.of_same ?_ ?_ (h.vec.put (write_vregs _ _ _ _) _ _) ?_ h.spLe (write_mem _ _ _ _) rfl
    · refine regs_put (x := bot u s0 + BitVec.ofNat 64 k) h.regs (fun _ => rfl) (fun j => ?_)
      rw [gpr_write]
      rfl
    · intro c g hf
      rw [write_nzcv]
      exact h.fl c g hf
    · rw [write_sp]
      exact h.sp

theorem setBase_n (st : St) (r : Reg) (k : Nat) : (setBase st r k).n = st.n := by
  unfold setBase
  split <;> rfl

theorem frameI_ok {u : Fn} {s0 : State} {ρ : Env} {st st' : St} {m : Mem} {s : State} {i : Instr}
    (h : frameI u.sig.depth st i = some st') (hr : Rel u s0 ρ st m s) (raw : BitVec 32) :
    ∃ s', execInstr s raw i = .next (advance s') ∧ s'.pc = s.pc ∧ Rel u s0 ρ st' m s' ∧ st'.n = st.n := by
  unfold frameI at h
  split at h
  · rename_i op rd rn imm sh
    dsimp only at h
    have key (k t : Nat) (d : BitVec 64) (hb : frameBase st rn = some k) (hm : moveOff u.sig.depth k d = some t) :
        s.readGprSp rn .x + d = bot u s0 + BitVec.ofNat 64 t ∧
        Rel u s0 ρ (setBase st rd t) m (s.writeGprSp rd .x (s.readGprSp rn .x + d)) := by
      have h0 := base_ok (hr.core ρ (Agree.refl _ _)) hb
      obtain ⟨h1, h2⟩ := move_ok hm (bot u s0)
      have h3 : s.readGprSp rn .x + d = bot u s0 + BitVec.ofNat 64 t := by rw [h0, h1]
      refine ⟨h3, ?_⟩
      rw [h3]
      refine ⟨fun ρ' hρ => setBase_ok (hr.core ρ' (by rwa [setBase_n] at hρ)) rd h2, hr.zone.of_mem ?_⟩
      unfold State.writeGprSp
      split <;> rfl
    have hpc (v : BitVec 64) : (s.writeGprSp rd .x v).pc = s.pc := by
      unfold State.writeGprSp
      split <;> rfl
    split at h
    · rename_i k hb
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨t, hm, rfl⟩ := h
      obtain ⟨h1, h2⟩ := key k t _ hb hm
      refine ⟨_, ?_, hpc _, h2, setBase_n _ _ _⟩
      have hs (a b : BitVec 64) : ((priv_step% addWithCarry) .x a b false).1 = a + b := congrArg Prod.fst (awc_add .x a b)
      exact congrArg (fun x => StepOut.next (advance (s.writeGprSp rd .x x))) (hs _ _)
    · rename_i k hb
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨t, hm, rfl⟩ := h
      obtain ⟨h1, h2⟩ := key k t _ hb hm
      refine ⟨_, ?_, hpc _, h2, setBase_n _ _ _⟩
      have hs (a b : BitVec 64) : ((priv_step% addWithCarry) .x a (~~~b) true).1 = a + (0#64 - b) := by
        rw [BitVec.zero_sub, ← BitVec.sub_eq_add_neg]
        exact congrArg Prod.fst (awc_sub .x a b)
      exact congrArg (fun x => StepOut.next (advance (s.writeGprSp rd .x x))) (hs _ _)
    · cases h
  · rename_i rd rn rm k
    split at h
    · rename_i hc
      obtain ⟨h31, hm31, hk⟩ := hc
      cases h
      subst h31 hk
      have hx : ((priv_step% evalLogic) .orr .x (s.readGpr 31#5 .x) ((priv_step% applyShift) .x .lsl (s.readGpr rm .x) 0)).1 =
          gpr s rm.toNat := by
        have h1 : s.readGpr 31#5 .x = 0#64 := by unfold State.readGpr; rfl
        have h2 : s.readGpr rm .x = gpr s rm.toNat := readGpr_eq s rm .x
        rw [evalLogic_eq, h1, h2]
        show zx .x (0#64 ||| gpr s rm.toNat <<< 0) = _
        rw [BitVec.shiftLeft_zero, BitVec.zero_or]
        rfl
      refine ⟨s.writeGpr rd .x (gpr s rm.toNat), congrArg (fun x => StepOut.next (advance (s.writeGpr rd .x x))) hx,
        write_pc _ _ _ _, ⟨fun ρ' hρ => ?_, hr.zone.of_mem (write_mem _ _ _ _)⟩, rfl⟩
      have hcore := hr.core ρ' hρ
      refine hcore.of_same ?_ ?_ (hcore.vec.put (write_vregs _ _ _ _) _ _) ?_ hcore.spLe (write_mem _ _ _ _) rfl
      · refine regs_put (x := gpr s rm.toNat) hcore.regs (fun _ => (hcore.regs _ (toNat_lt hm31)).1) (fun j => ?_)
        rw [gpr_write]
        rfl
      · intro c g hf
        rw [write_nzcv]
        exact hcore.fl c g hf
      · rw [write_sp]
        exact hcore.sp
    · cases h
  · cases h

def whereA (u : Fn) (s0 : State) (ρ : Env) : Where → BitVec 64
  | .at o => bot u s0 + BitVec.ofNat 64 o
  | .dyn b i => bot u s0 + BitVec.ofNat 64 b + ev64 ρ i

def mwOf : Width → MemWidth
  | .w => .w
  | .x => .x

theorem widthOf_eq {mw : MemWidth} {w : Width} (h : widthOf mw = some w) : mw = mwOf w := by
  cases mw <;> cases h <;> rfl

theorem sp_aligned {u : Fn} {s0 : State} (hw : World u s0) {ρ : Env} {st : St} {s : State} (h : Core u ρ s0 st s)
    (hs : st.sp % 16 = 0) (r : Reg) (b : Bool) :
    (b && r == Reg.sp && !isAligned (s.readGprSp r .x) 16) = false := by
  by_cases hr : r = 31#5
  · subst hr
    have h1 : s.readGprSp 31#5 .x = s.sp := rfl
    have h2 : isAligned (s.readGprSp 31#5 .x) 16 = true := by
      have ha := hw.spAl
      have hd := hw.depthAl
      have hl := hw.depthLt
      rw [h1, h.sp]
      unfold bot bottom isAligned
      rw [beq_iff_eq, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    rw [h2]
    simp
  · have : (r == Reg.sp) = false := beq_eq_false_iff_ne.2 hr
    rw [this]
    simp

theorem noAlias (rt b : Reg) (v : BitVec 64) (h : b = 31#5) : wbHasAlias rt (some (b, v)) = false := by
  subst h
  rfl

structure AddrOk (u : Fn) (s0 : State) (ρ : Env) (st1 : St) (m : Mem) (s : State) (a : Where)
    (r : Except FaultKind (BitVec 64 × Option (Reg × BitVec 64))) (eff : BitVec 64) (wb : Option (Reg × BitVec 64)) : Prop where
  eq : r = .ok (eff, wb)
  alias : ∀ rt, wbHasAlias rt wb = false
  addr : ∀ ρ', Agree st1.n ρ' ρ → eff = whereA u s0 ρ' a
  rel : Rel u s0 ρ st1 m (applyWb s wb)
  mem : (applyWb s wb).mem = s.mem

theorem applyWb_mem (s : State) (wb : Option (Reg × BitVec 64)) : (applyWb s wb).mem = s.mem := by
  unfold applyWb
  split
  · unfold State.writeGprSp
    split <;> rfl
  · rfl

theorem applyWb_pc (s : State) (wb : Option (Reg × BitVec 64)) : (applyWb s wb).pc = s.pc := by
  unfold applyWb
  split
  · unfold State.writeGprSp
    split <;> rfl
  · rfl

theorem writeBase {u : Fn} {s0 : State} {ρ : Env} {st : St} {m : Mem} {s : State} (hr : Rel u s0 ρ st m s) (b : Reg) {o : Nat}
    (ho : o ≤ u.sig.depth) : Rel u s0 ρ (setBase st b o) m (applyWb s (some (b, bot u s0 + BitVec.ofNat 64 o))) := by
  refine ⟨fun ρ' hρ => setBase_ok (hr.core ρ' (by rwa [setBase_n] at hρ)) b ho, hr.zone.of_mem ?_⟩
  exact applyWb_mem _ _

theorem spOnly_some {r : Reg} {α : Type} {a : Option α} {x : α} (h : spOnly r a = some x) : r = 31#5 ∧ a = some x := by
  unfold spOnly at h
  split at h
  · rename_i hr; exact ⟨hr, h⟩
  · cases h

theorem addrI_ok {u : Fn} {s0 : State} (hw : World u s0) {ρ : Env} {st st1 : St} {m : Mem} {s : State} {w : Width}
    {addr : AddrMode} {a : Where} (h : addrI u.sig.depth st w addr = some (a, st1)) (hr : Rel u s0 ρ st m s)
    (hs : st.sp % 16 = 0) : ∃ eff wb, AddrOk u s0 ρ st1 m s a (evalAddr s (mwOf w) addr) eff wb := by
  have hcore := hr.core ρ (Agree.refl _ _)
  have hsc : (if (w == .w) = true then 2 else 3) = (mwOf w).scale := by cases w <;> rfl
  have hsc' : (if w == .w then 2 else 3) = (mwOf w).scale := hsc
  have al (b : Reg) := sp_aligned hw hcore hs b true
  cases addr with
  | unsignedOff b imm =>
    simp only [addrI, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨k, hb, o, ho, h⟩ := h
    cases h
    obtain ⟨h1, h2⟩ := move_ok ho (bot u s0)
    refine ⟨bot u s0 + BitVec.ofNat 64 o, none, ?_, fun _ => rfl, fun _ _ => rfl, hr, rfl⟩
    unfold evalAddr
    dsimp only
    rw [al b, base_ok hcore hb, ← hsc, ← h1]
    rfl
  | unscaledOff b imm =>
    simp only [addrI, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨k, hb, o, ho, h⟩ := h
    cases h
    obtain ⟨h1, h2⟩ := move_ok ho (bot u s0)
    refine ⟨bot u s0 + BitVec.ofNat 64 o, none, ?_, fun _ => rfl, fun _ _ => rfl, hr, rfl⟩
    unfold evalAddr
    dsimp only
    rw [al b, base_ok hcore hb, ← h1]
    rfl
  | preIdx b imm =>
    simp only [addrI] at h
    obtain ⟨h31, h⟩ := spOnly_some h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨k, hb, o, ho, h⟩ := h
    cases h
    obtain ⟨h1, h2⟩ := move_ok ho (bot u s0)
    refine ⟨bot u s0 + BitVec.ofNat 64 o, some (b, bot u s0 + BitVec.ofNat 64 o), ?_, fun rt => noAlias rt b _ h31,
      fun _ _ => rfl, writeBase hr b h2, applyWb_mem _ _⟩
    unfold evalAddr
    dsimp only
    rw [al b, base_ok hcore hb, ← h1]
    rfl
  | postIdx b imm =>
    simp only [addrI] at h
    obtain ⟨h31, h⟩ := spOnly_some h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨k, hb, o, ho, h⟩ := h
    cases h
    obtain ⟨h1, h2⟩ := move_ok ho (bot u s0)
    refine ⟨bot u s0 + BitVec.ofNat 64 k, some (b, bot u s0 + BitVec.ofNat 64 o), ?_, fun rt => noAlias rt b _ h31,
      fun _ _ => rfl, writeBase hr b h2, applyWb_mem _ _⟩
    unfold evalAddr
    dsimp only
    rw [al b, base_ok hcore hb, ← h1]
    rfl
  | regOff b i ext sc =>
    simp only [addrI, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨k, hb, e, he, h⟩ := h
    cases h
    refine ⟨bot u s0 + BitVec.ofNat 64 k + (priv_step% applyExtend) (s.readGpr i .x) ext (if sc = true then (mwOf w).scale else 0),
      none, ?_, fun _ => rfl, fun ρ' hρ => ?_, hr, rfl⟩
    · unfold evalAddr
      dsimp only
      rw [al b, base_ok hcore hb]
      rfl
    · have he' := ext_ok (hr.core ρ' hρ).regs he
      rw [hsc] at he'
      exact congrArg (fun x => bot u s0 + BitVec.ofNat 64 k + x) he'

theorem pairI_ok {u : Fn} {s0 : State} (hw : World u s0) {ρ : Env} {st st1 : St} {m : Mem} {s : State} {w : Width}
    {addr : PairAddrMode} {o : Nat} (h : pairI u.sig.depth st w addr = some (o, st1)) (hr : Rel u s0 ρ st m s)
    (hs : st.sp % 16 = 0) : ∃ eff wb, AddrOk u s0 ρ st1 m s (.at o) (evalPairAddr s w addr) eff wb := by
  have hcore := hr.core ρ (Agree.refl _ _)
  have al (b : Reg) : (b == Reg.sp && !isAligned (s.readGprSp b .x) 16) = false := sp_aligned hw hcore hs b true
  cases addr with
  | off b imm =>
    simp only [pairI, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨k, hb, o', ho, h⟩ := h
    cases h
    obtain ⟨h1, h2⟩ := move_ok ho (bot u s0)
    refine ⟨bot u s0 + BitVec.ofNat 64 o, none, ?_, fun _ => rfl, fun _ _ => rfl, hr, rfl⟩
    unfold evalPairAddr
    dsimp only
    rw [al b, base_ok hcore hb, ← h1]
    cases w <;> rfl
  | preIdx b imm =>
    simp only [pairI] at h
    obtain ⟨h31, h⟩ := spOnly_some h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨k, hb, o', ho, h⟩ := h
    cases h
    obtain ⟨h1, h2⟩ := move_ok ho (bot u s0)
    refine ⟨bot u s0 + BitVec.ofNat 64 o, some (b, bot u s0 + BitVec.ofNat 64 o), ?_, fun rt => noAlias rt b _ h31,
      fun _ _ => rfl, writeBase hr b h2, applyWb_mem _ _⟩
    unfold evalPairAddr
    dsimp only
    rw [al b, base_ok hcore hb, ← h1]
    cases w <;> rfl
  | postIdx b imm =>
    simp only [pairI] at h
    obtain ⟨h31, h⟩ := spOnly_some h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨k, hb, o', ho, h⟩ := h
    cases h
    obtain ⟨h1, h2⟩ := move_ok ho (bot u s0)
    refine ⟨bot u s0 + BitVec.ofNat 64 o, some (b, bot u s0 + BitVec.ofNat 64 o'), ?_, fun rt => noAlias rt b _ h31,
      fun _ _ => rfl, writeBase hr b h2, applyWb_mem _ _⟩
    unfold evalPairAddr
    dsimp only
    rw [al b, base_ok hcore hb, ← h1]
    cases w <;> rfl

end A64Run
