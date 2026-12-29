import A64.Syntax
import A64.State
import A64.Decode
import A64.Step
import Ir.Syntax
import Ir.Value

set_option autoImplicit false

namespace A64Leaf

structure Code where
  base : BitVec 64
  bytes : ByteArray

def Code.size (c : Code) : Nat := c.bytes.size

def Code.inBounds (c : Code) (addr : BitVec 64) (len : Nat) : Bool :=
  decide (c.base.toNat ≤ addr.toNat) &&
  decide (addr.toNat + len ≤ c.base.toNat + c.bytes.size) &&
  decide (c.base.toNat + c.bytes.size ≤ 2 ^ 64)

def Code.readU8 (c : Code) (addr : BitVec 64) : Option (BitVec 8) :=
  if h : c.base.toNat ≤ addr.toNat ∧ addr.toNat - c.base.toNat < c.bytes.size then
    some (BitVec.ofNat 8 (c.bytes[addr.toNat - c.base.toNat]'h.2).toNat)
  else
    none

def Code.readU32 (c : Code) (addr : BitVec 64) : Option (BitVec 32) :=
  if addr.toNat % 4 != 0 then none
  else do
    let b0 ← c.readU8 addr
    let b1 ← c.readU8 (addr + 1#64)
    let b2 ← c.readU8 (addr + 2#64)
    let b3 ← c.readU8 (addr + 3#64)
    pure ((b3.setWidth 32 <<< 24) ||| (b2.setWidth 32 <<< 16) |||
          (b1.setWidth 32 <<< 8) ||| b0.setWidth 32)

def Code.decodeAt (c : Code) (addr : BitVec 64) : Option (BitVec 32 × A64.Instr) := do
  let w ← c.readU32 addr
  let ins ← A64.decode w
  pure (w, ins)

inductive A64StepsUntil (Stop : A64.State → Prop) : Nat → A64.State → A64.State → Prop where
  | zero {s : A64.State} : A64StepsUntil Stop 0 s s
  | succ {n : Nat} {s s' s'' : A64.State} :
      ¬ Stop s →
      A64.step s = .next s' →
      A64StepsUntil Stop n s' s'' →
      A64StepsUntil Stop (n + 1) s s''

def A64ReachStop (Stop : A64.State → Prop) (s s' : A64.State) : Prop :=
  ∃ n : Nat, A64StepsUntil Stop n s s'

def A64ForeverStop (Stop : A64.State → Prop) (s : A64.State) : Prop :=
  ∃ f : Nat → A64.State, f 0 = s ∧ ∀ i, ¬ Stop (f i) ∧ A64.step (f i) = .next (f (i + 1))

theorem A64StepsUntil.trans {Stop : A64.State → Prop} {n m : Nat} {a b c : A64.State}
    (h1 : A64StepsUntil Stop n a b) (h2 : A64StepsUntil Stop m b c) :
    A64StepsUntil Stop (n + m) a c := by
  induction h1 with
  | zero =>
    rw [Nat.zero_add]
    exact h2
  | succ hns hs _ ih =>
    rw [Nat.succ_add]
    exact .succ hns hs (ih h2)

theorem A64ReachStop.refl {Stop : A64.State → Prop} (s : A64.State) : A64ReachStop Stop s s :=
  ⟨0, .zero⟩

theorem A64ReachStop.trans {Stop : A64.State → Prop} {a b c : A64.State}
    (h1 : A64ReachStop Stop a b) (h2 : A64ReachStop Stop b c) : A64ReachStop Stop a c := by
  obtain ⟨n, hn⟩ := h1
  obtain ⟨m, hm⟩ := h2
  exact ⟨n + m, hn.trans hm⟩

theorem A64StepsUntil.det {Stop : A64.State → Prop} {n : Nat} {s a b : A64.State}
    (ha : A64StepsUntil Stop n s a) (hStopA : Stop a)
    (hb : A64StepsUntil Stop n s b) : a = b := by
  induction ha generalizing b with
  | zero =>
    cases hb
    rfl
  | succ _ hs _ ih =>
    cases hb with
    | succ _ hs' hb' =>
      rw [hs] at hs'
      cases hs'
      exact ih hStopA hb'

inductive A64Term where
  | ret (s : A64.State)
  | brk (imm : BitVec 16) (s : A64.State)
  | udf (imm : BitVec 16) (s : A64.State)
  | callTrap (handlerPc : BitVec 64) (kind : BitVec 32) (site : BitVec 32) (s : A64.State)

def threadVar : Nat := 10003

def inX28 (target : String) : Bool := target == "aarch64-macos"

def isLeafTarget (target : String) : Bool :=
  target == "aarch64-none" || target.startsWith "aarch64-linux" || inX28 target

def isScalarTy (T : Ir.Types) (t : Ir.Ty) : Bool :=
  match T.key t with
  | .int _ _ | .bool | .char => true
  | .ref _ u | .ptr _ u => !T.wide u
  | _ => false

def isLeafArith : Ir.Arith → Bool
  | .add | .sub | .mul | .div | .rem | .neg | .shl | .shr => true

def isLeafTotal : Ir.Total → Bool
  | .addWrap | .subWrap | .mulWrap | .shlWrap | .shrWrap
  | .addSat | .subSat | .mulSat
  | .and | .or | .xor | .not
  | .rotl | .rotr | .popcount | .clz | .ctz | .bswap | .reverseBits
  | .eq | .ne | .lt | .le | .gt | .ge | .mulWide => true
  | .checkedAdd | .checkedSub | .checkedMul => false

def isLeafOp : Ir.Op → Bool
  | .arith o => isLeafArith o
  | .total o => isLeafTotal o
  | .cast .exact | .cast .wrap | .cast .sat => true
  | .select | .get => true
  | .load | .store => true
  | .addrField _ | .addrEnumField _ _ | .addrElem => true
  | .checkBounds | .panic _ => true
  | .threadBlock => true
  | _ => false

def isLeafA64Instr : A64.Instr → Bool
  | .movWide _ _ _ _ _ => true
  | .addSubImm _ _ _ _ _ _ => true
  | .addSubReg _ _ _ _ _ _ _ => true
  | .addSubExt _ _ _ _ _ _ _ => true
  | .logicImm _ _ _ _ _ _ _ => true
  | .logicReg _ _ _ _ _ _ _ => true
  | .bitfield _ _ _ _ _ _ _ => true
  | .extr _ _ _ _ _ _ => true
  | .shiftReg _ _ _ _ _ => true
  | .madd _ _ _ _ _ | .msub _ _ _ _ _ => true
  | .smaddl _ _ _ _ | .smsubl _ _ _ _ | .umaddl _ _ _ _ | .umsubl _ _ _ _ => true
  | .smulh _ _ _ | .umulh _ _ _ => true
  | .udiv _ _ _ _ | .sdiv _ _ _ _ => true
  | .bitOp _ _ _ _ => true
  | .condSel _ _ _ _ _ _ => true
  | .condCmpReg _ _ _ _ _ _ | .condCmpImm _ _ _ _ _ _ => true
  | .b _ | .bCond _ _ | .cbz _ _ _ | .cbnz _ _ _ | .tbz _ _ _ | .tbnz _ _ _ => true
  | .ret rn => rn == A64.Reg.lr
  | .ldrLit _ _ _ | .ldrswLit _ _ => true
  | .ldr _ _ _ | .ldrs _ _ _ _ | .str _ _ _ => true
  | .ldp _ _ _ _ | .stp _ _ _ _ => true
  | .hint .nop => true
  | .mrs _ .tpidr_el0 => true
  | _ => false

def trapKindCode : Ir.TrapKind → Nat
  | .bounds => 0
  | .overflow => 1
  | .divByZero => 2
  | .assert => 3
  | .outOfMemory => 4
  | .stackOverflow => 5
  | .unwrap => 6
  | .unsupportedCpu => 7
  | .deadlock => 8
  | .contract => 9

def trapKindOfCode : Nat → Option Ir.TrapKind
  | 0 => some .bounds
  | 1 => some .overflow
  | 2 => some .divByZero
  | 3 => some .assert
  | 4 => some .outOfMemory
  | 5 => some .stackOverflow
  | 6 => some .unwrap
  | 7 => some .unsupportedCpu
  | 8 => some .deadlock
  | 9 => some .contract
  | _ => none

structure TrapEnv where
  handlerPc : Option (BitVec 64)
  siteAt : BitVec 64 → Option (Ir.TrapKind × Option Nat)

def TrapEnv.bytesOnly : TrapEnv :=
  { handlerPc := none
    siteAt := fun _ => none }

inductive TrapStub where
  | brkSite (imm : BitVec 16) (kind : Ir.TrapKind) (site : Option Nat)
  | udfSite (imm : BitVec 16) (kind : Ir.TrapKind) (site : Option Nat)
  | callHandler (handlerPc : BitVec 64) (kind : Ir.TrapKind) (site : Nat)
  deriving DecidableEq, Repr

def TrapStub.kind : TrapStub → Ir.TrapKind
  | .brkSite _ k _ => k
  | .udfSite _ k _ => k
  | .callHandler _ k _ => k

def TrapStub.site : TrapStub → Option Nat
  | .brkSite _ _ s => s
  | .udfSite _ _ s => s
  | .callHandler _ _ s => some s

def maxStubMovs : Nat := 8

def applyMovImmW (cur : Option (BitVec 32)) (instr : A64.Instr) : Option (A64.Reg × BitVec 32) :=
  match instr with
  | .movWide op .w rd imm16 hw =>
    if rd != 0#5 && rd != 1#5 then none
    else
      let sh := hw.toNat * 16
      let shifted : BitVec 32 := imm16.setWidth 32 <<< sh
      match op with
      | .movz => some (rd, shifted)
      | .movn => some (rd, ~~~shifted)
      | .movk =>
        match cur with
        | none => none
        | some prev =>
          let mask := ~~~(0xffff#32 <<< sh)
          some (rd, (prev &&& mask) ||| shifted)
  | .logicImm .orr .w rd rn n immr imms =>
    if (rd != 0#5 && rd != 1#5) || rn != A64.Reg.zr then none
    else
      match A64.decodeBitMasks n imms immr true .w with
      | none => none
      | some (wmask, _) => some (rd, wmask.setWidth 32)
  | _ => none

def isMovImmW01 (instr : A64.Instr) : Bool :=
  match instr with
  | .movWide _ .w rd _ _ => rd == 0#5 || rd == 1#5
  | .logicImm .orr .w rd rn n immr imms =>
    (rd == 0#5 || rd == 1#5) && rn == A64.Reg.zr &&
    (A64.decodeBitMasks n imms immr true .w).isSome
  | _ => false

def decodeCallHandlerLoop (c : Code) (hpc : BitVec 64) :
    Nat → BitVec 64 → Option (BitVec 32) → Option (BitVec 32) → Option TrapStub
  | 0, _, _, _ => none
  | fuel + 1, pc, w0, w1 =>
    if !c.inBounds pc 4 then none
    else
      match c.decodeAt pc with
      | none => none
      | some (_, .bl imm26) =>
        let target := pc + (imm26.signExtend 64 <<< 2)
        if target != hpc then none
        else
          match w0, w1 with
          | some kBv, some sBv =>
            match trapKindOfCode kBv.toNat with
            | some k => some (.callHandler hpc k sBv.toNat)
            | none => none
          | _, _ => none
      | some (_, instr) =>
        let rd? := match instr with
          | .movWide _ .w rd _ _ => some rd
          | .logicImm .orr .w rd _ _ _ _ => some rd
          | _ => none
        match rd? with
        | none => none
        | some rd =>
          let cur := if rd == 0#5 then w0 else if rd == 1#5 then w1 else none
          match applyMovImmW cur instr with
          | none => none
          | some (rd', nv) =>
            let w0' := if rd' == 0#5 then some nv else w0
            let w1' := if rd' == 1#5 then some nv else w1
            decodeCallHandlerLoop c hpc fuel (pc + 4#64) w0' w1'

def decodeTrapStub (c : Code) (tenv : TrapEnv) (stubPc : BitVec 64) : Option TrapStub :=
  if stubPc.toNat % 4 != 0 || !c.inBounds stubPc 4 then none
  else
    match c.decodeAt stubPc with
    | none => none
    | some (_, .brk imm) =>
      if imm.toNat < 0x100 then none
      else
        match trapKindOfCode (imm.toNat - 0x100) with
        | none => none
        | some k =>
          match tenv.siteAt stubPc with
          | some (k', site) =>
            if k' == k then some (.brkSite imm k site) else none
          | none => none
    | some (_, .udf imm) =>
      if imm != 0#16 then none
      else
        match tenv.siteAt stubPc with
        | some (k, site) => some (.udfSite imm k site)
        | none => none
    | some _ =>
      match tenv.handlerPc with
      | none => none
      | some hpc =>
        if c.inBounds hpc 1 then none
        else decodeCallHandlerLoop c hpc maxStubMovs stubPc none none

def runMovsAndBl : Nat → A64.State → Option A64.State
  | 0, _ => none
  | fuel + 1, s =>
    if !A64.isAligned s.pc 4 then none
    else
      match s.readU32 s.pc with
      | none => none
      | some w =>
        match A64.decode w with
        | none => none
        | some (.bl imm26) =>
          match A64.execInstr s w (.bl imm26) with
          | .next s' => some s'
          | _ => none
        | some instr =>
          if isMovImmW01 instr then
            match A64.execInstr s w instr with
            | .next s' => runMovsAndBl fuel s'
            | _ => none
          else none

def runTrapStub (c : Code) (tenv : TrapEnv) (stubPc : BitVec 64)
    (a : A64.State) : Option A64Term :=
  if a.pc != stubPc then none
  else
    match decodeTrapStub c tenv stubPc with
    | some (.brkSite imm _ _) =>
      match A64.step a with
      | .trap (.brk imm') s => if imm' == imm then some (.brk imm s) else none
      | _ => none
    | some (.udfSite imm _ _) =>
      match A64.step a with
      | .fault (.udf imm') s => if imm' == imm then some (.udf imm s) else none
      | _ => none
    | some (.callHandler hpc _ _) =>
      match runMovsAndBl maxStubMovs a with
      | some s' =>
        if s'.pc == hpc then
          some (.callTrap hpc
            ((s'.readGpr 0#5 .w).setWidth 32)
            ((s'.readGpr 1#5 .w).setWidth 32) s')
        else none
      | none => none
    | none => none

def leafStop (c : Code) (tenv : TrapEnv) (exitLr : BitVec 64) (s : A64.State) : Prop :=
  (s.pc = exitLr ∧ c.inBounds exitLr 1 = false) ∨ (decodeTrapStub c tenv s.pc).isSome = true

private theorem isMovImmW01_spec {instr : A64.Instr} (h : isMovImmW01 instr = true) :
    (∃ op rd imm16 hw, instr = .movWide op .w rd imm16 hw ∧ (rd = 0#5 ∨ rd = 1#5)) ∨
    (∃ rd n immr imms wmask tmask, instr = .logicImm .orr .w rd A64.Reg.zr n immr imms ∧
      (rd = 0#5 ∨ rd = 1#5) ∧ A64.decodeBitMasks n imms immr true .w = some (wmask, tmask)) := by
  cases instr with
  | movWide op wd rd imm16 hw =>
    cases wd <;> simp [isMovImmW01] at h
    exact .inl ⟨op, rd, imm16, hw, rfl, h⟩
  | logicImm op wd rd rn n immr imms =>
    cases op <;> cases wd <;> simp [isMovImmW01] at h
    rcases h with ⟨⟨h01, hzr⟩, hdm⟩
    cases hd : A64.decodeBitMasks n imms immr true .w with
    | none => simp [hd] at hdm
    | some p => exact .inr ⟨rd, n, immr, imms, p.1, p.2, by rw [hzr], h01, hd⟩
  | _ => simp [isMovImmW01] at h

theorem decodeCallHandlerLoop_eq_some {c : Code} {hpc : BitVec 64} {fuel : Nat}
    {pc : BitVec 64} {w0 w1 : Option (BitVec 32)} {stub : TrapStub}
    (h : decodeCallHandlerLoop c hpc fuel pc w0 w1 = some stub) :
    ∃ k s, stub = .callHandler hpc k s := by
  induction fuel generalizing pc w0 w1 with
  | zero => cases h
  | succ n ih =>
    unfold decodeCallHandlerLoop at h
    split at h
    · cases h
    · split at h
      · cases h
      · dsimp only at h
        split at h
        · cases h
        · split at h
          · split at h
            · simp only [Option.some.injEq] at h; exact ⟨_, _, h.symm⟩
            · cases h
          · cases h
      · dsimp only at h
        split at h
        · cases h
        · split at h
          · cases h
          · exact ih h

theorem runMovsAndBl_preserves_sp (fuel : Nat) (s s' : A64.State)
    (h : runMovsAndBl fuel s = some s') : s'.sp = s.sp := by
  induction fuel generalizing s with
  | zero => simp [runMovsAndBl] at h
  | succ n ih =>
    unfold runMovsAndBl at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · rename_i imm26 _
          unfold A64.execInstr at h
          simp only [Option.some.injEq] at h
          subst h
          unfold A64.State.setPc A64.State.writeGpr
          split <;> rfl
        · rename_i instr _ _
          split at h
          · rename_i his
            rcases isMovImmW01_spec his with ⟨op, rd, imm16, hw, rfl, _⟩ | ⟨rd, nb, immr, imms, wmask, tmask, rfl, _, hdm⟩
            · unfold A64.execInstr at h
              have := ih _ h
              rw [this]
              unfold A64.advance A64.State.setPc A64.State.writeGpr
              split <;> rfl
            · rcases ‹rd = 0#5 ∨ rd = 1#5› with rfl | rfl <;>
              · simp only [A64.execInstr, hdm] at h
                have := ih _ h
                rw [this]
                unfold A64.advance A64.State.setPc A64.State.writeGprSp A64.State.writeGpr A64.State.setNzcv
                split <;> simp [A64.LogicOp.setsFlags]
          · simp at h

theorem runMovsAndBl_preserves_mem (fuel : Nat) (s s' : A64.State)
    (h : runMovsAndBl fuel s = some s') : s'.mem = s.mem := by
  induction fuel generalizing s with
  | zero => simp [runMovsAndBl] at h
  | succ n ih =>
    unfold runMovsAndBl at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · rename_i imm26 _
          unfold A64.execInstr at h
          simp only [Option.some.injEq] at h
          subst h
          unfold A64.State.setPc A64.State.writeGpr
          split <;> rfl
        · rename_i instr _ _
          split at h
          · rename_i his
            rcases isMovImmW01_spec his with ⟨op, rd, imm16, hw, rfl, _⟩ | ⟨rd, nb, immr, imms, wmask, tmask, rfl, h01, hdm⟩
            · unfold A64.execInstr at h
              have := ih _ h
              rw [this]
              unfold A64.advance A64.State.setPc A64.State.writeGpr
              split <;> rfl
            · rcases h01 with rfl | rfl <;>
              · simp only [A64.execInstr, hdm] at h
                have := ih _ h
                rw [this]
                unfold A64.advance A64.State.setPc A64.State.writeGprSp A64.State.writeGpr A64.State.setNzcv
                split <;> simp [A64.LogicOp.setsFlags]
          · simp at h

theorem runMovsAndBl_preserves_sysregs (fuel : Nat) (s s' : A64.State)
    (h : runMovsAndBl fuel s = some s') : s'.sysregs = s.sysregs := by
  induction fuel generalizing s with
  | zero => simp [runMovsAndBl] at h
  | succ n ih =>
    unfold runMovsAndBl at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · rename_i imm26 _
          unfold A64.execInstr at h
          simp only [Option.some.injEq] at h
          subst h
          unfold A64.State.setPc A64.State.writeGpr
          split <;> rfl
        · rename_i instr _ _
          split at h
          · rename_i his
            rcases isMovImmW01_spec his with ⟨op, rd, imm16, hw, rfl, _⟩ | ⟨rd, nb, immr, imms, wmask, tmask, rfl, h01, hdm⟩
            · unfold A64.execInstr at h
              have := ih _ h
              rw [this]
              unfold A64.advance A64.State.setPc A64.State.writeGpr
              split <;> rfl
            · rcases h01 with rfl | rfl <;>
              · simp only [A64.execInstr, hdm] at h
                have := ih _ h
                rw [this]
                unfold A64.advance A64.State.setPc A64.State.writeGprSp A64.State.writeGpr A64.State.setNzcv
                split <;> simp [A64.LogicOp.setsFlags]
          · simp at h

theorem runMovsAndBl_preserves_other_gpr (fuel : Nat) (s s' : A64.State)
    (i : Fin 31) (h0 : i.val ≠ 0) (h1 : i.val ≠ 1) (h30 : i.val ≠ 30)
    (h : runMovsAndBl fuel s = some s') : s'.gprs i = s.gprs i := by
  induction fuel generalizing s with
  | zero => simp [runMovsAndBl] at h
  | succ n ih =>
    unfold runMovsAndBl at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · rename_i imm26 _
          unfold A64.execInstr at h
          simp only [Option.some.injEq] at h
          subst h
          have hlr : (A64.Reg.lr).toNat = 30 := by decide
          unfold A64.State.setPc A64.State.writeGpr
          simp [hlr, h30]
        · rename_i instr _ _
          split at h
          · rename_i his
            rcases isMovImmW01_spec his with ⟨op, rd, imm16, hw, rfl, h01⟩ | ⟨rd, nb, immr, imms, wmask, tmask, rfl, h01, hdm⟩
            · have hne : i.val ≠ rd.toNat := by
                rcases h01 with rfl | rfl <;> simp_all
              unfold A64.execInstr at h
              have := ih _ h
              rw [this]
              unfold A64.advance A64.State.setPc A64.State.writeGpr
              split <;> simp [hne]
            · rcases h01 with rfl | rfl
              · simp only [A64.execInstr, hdm] at h
                have := ih _ h
                rw [this]
                unfold A64.advance A64.State.setPc A64.State.writeGprSp A64.State.writeGpr A64.State.setNzcv
                split <;> simp [A64.LogicOp.setsFlags] <;> intro hi <;> exact absurd (congrArg Fin.val hi) h0
              · simp only [A64.execInstr, hdm] at h
                have := ih _ h
                rw [this]
                unfold A64.advance A64.State.setPc A64.State.writeGprSp A64.State.writeGpr A64.State.setNzcv
                split <;> simp [A64.LogicOp.setsFlags] <;> intro hi <;> exact absurd hi h1
          · simp at h

end A64Leaf
