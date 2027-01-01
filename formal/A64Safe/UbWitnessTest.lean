import A64Safe.UbDrop

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace A64Safe.Ub.WitnessTest

open A64 A64Run A64Safe.Ub

private def witMem (bs : List (Nat × Nat)) (hs : List (Nat × Nat)) (a : BitVec 64) : Option (BitVec 8) :=
  if 0x7ffec000 ≤ a.toNat ∧ a.toNat < 0x7fff0000 then some 0#8
  else if hs.any (fun h => decide (h.1 ≤ a.toNat ∧ a.toNat < h.1 + h.2)) then some 0#8
  else (bs.find? (fun p => p.1 == a.toNat)).map (fun p => BitVec.ofNat 8 p.2)

private def witGprs (rs : List (Nat × Nat)) (i : Fin 31) : BitVec 64 :=
  match rs.find? (fun p => p.1 == i.val) with
  | some p => BitVec.ofNat 64 p.2
  | none => 0#64

private def mkBytes (base : Nat) (ws : List (BitVec 32)) : List (Nat × Nat) :=
  (ws.zipIdx).flatMap fun (w, i) =>
    let a := base + 4 * i
    let n := w.toNat
    [(a, n % 256), (a + 1, (n / 256) % 256), (a + 2, (n / 65536) % 256), (a + 3, (n / 16777216) % 256)]

private def mkState (ws : List (BitVec 32)) (rs : List (Nat × Nat)) (hs : List (Nat × Nat)) : State :=
  { gprs := witGprs rs
    sp := 0x7fff0000#64
    pc := 0x100000#64
    nzcv := Nzcv.zero
    mem := witMem (mkBytes 0x100000 ws) hs
    sysregs := fun _ => 0#64
    vregs := fun _ => 0#128 }

private inductive CallEv where
  | mallocOk (steps : Nat) (pc : BitVec 64) (cw : BitVec 32) (rpc : BitVec 64) (base : BitVec 64) (size : Nat)
  | mallocNull (steps : Nat) (pc : BitVec 64) (cw : BitVec 32) (rpc : BitVec 64)
  | freeCall (steps : Nat) (pc : BitVec 64) (cw : BitVec 32) (rpc : BitVec 64) (base : BitVec 64)
  | extQuiet (steps : Nat) (pc : BitVec 64) (cw : BitVec 32) (rpc : BitVec 64)

private def afterCall (s : State) (rpc : BitVec 64) (ret0 : Option (BitVec 64)) : State :=
  { s with
    gprs := fun i =>
      if i.val == 0 then ret0.getD 0#64
      else if 19 ≤ i.val && i.val < 30 then s.gprs i
      else 0#64
    vregs := fun _ => 0#128
    nzcv := Nzcv.zero
    pc := rpc }

private def runCalls : List CallEv → State → Option State
  | [], s => some s
  | .mallocOk k cpc cw rpc base _ :: rest, s =>
    match runN k s with
    | some t => if t.pc == cpc && t.readU32 t.pc == some cw then runCalls rest (afterCall t rpc (some base)) else none
    | none => none
  | .mallocNull k cpc cw rpc :: rest, s =>
    match runN k s with
    | some t => if t.pc == cpc && t.readU32 t.pc == some cw then runCalls rest (afterCall t rpc (some 0#64)) else none
    | none => none
  | .freeCall k cpc cw rpc base :: rest, s =>
    match runN k s with
    | some t => if t.pc == cpc && t.readU32 t.pc == some cw && gpr t 0 == base then runCalls rest (afterCall t rpc none) else none
    | none => none
  | .extQuiet k cpc cw rpc :: rest, s =>
    match runN k s with
    | some t => if t.pc == cpc && t.readU32 t.pc == some cw then runCalls rest (afterCall t rpc none) else none
    | none => none

private def markBits (m base size a len : Nat) : Nat :=
  if base ≤ a ∧ a < base + size then
    let lo := a - base
    let hi := min size (a + len - base)
    m ||| (((1 <<< (hi - lo)) - 1) <<< lo)
  else if a < base ∧ base < a + len then
    let hi := min size (a + len - base)
    m ||| ((1 <<< hi) - 1)
  else m

private def updMasks (bs : List (Nat × Nat × Nat)) (t : State) : List (Nat × Nat × Nat) :=
  (touches t).foldl (fun acc x =>
    if x.st then acc.map (fun b => (b.1, b.2.1, markBits b.2.2 b.1 b.2.1 x.a.toNat x.len))
    else acc) bs

private def runMasks : Nat → State → List (Nat × Nat × Nat) → Option (State × List (Nat × Nat × Nat))
  | 0, s, bs => some (s, bs)
  | n + 1, s, bs => (next1 s).bind (fun u => runMasks n u (updMasks bs s))

private def runCallsM : List CallEv → State → List (Nat × Nat × Nat) → Option (State × List (Nat × Nat × Nat))
  | [], s, bs => some (s, bs)
  | .mallocOk k cpc cw rpc base size :: rest, s, bs =>
    match runMasks k s bs with
    | some (t, bs') =>
      if t.pc == cpc && t.readU32 t.pc == some cw then
        runCallsM rest (afterCall t rpc (some base)) (bs' ++ [(base.toNat, size, 0)])
      else none
    | none => none
  | .freeCall k cpc cw rpc base :: rest, s, bs =>
    match runMasks k s bs with
    | some (t, bs') =>
      if t.pc == cpc && t.readU32 t.pc == some cw && gpr t 0 == base then
        runCallsM rest (afterCall t rpc none) (bs'.filter (fun b => b.1 != base.toNat))
      else none
    | none => none
  | .extQuiet k cpc cw rpc :: rest, s, bs =>
    match runMasks k s bs with
    | some (t, bs') =>
      if t.pc == cpc && t.readU32 t.pc == some cw then runCallsM rest (afterCall t rpc none) bs' else none
    | none => none
  | .mallocNull k cpc cw rpc :: rest, s, bs =>
    match runMasks k s bs with
    | some (t, bs') =>
      if t.pc == cpc && t.readU32 t.pc == some cw then runCallsM rest (afterCall t rpc (some 0#64)) bs' else none
    | none => none

private def hasUnwritten (bs : List (Nat × Nat × Nat)) (t : State) : Bool :=
  (touches t).any (fun x =>
    !x.st && bs.any (fun b =>
      (List.range x.len).any (fun k =>
        let a := x.a.toNat + k
        decide (b.1 ≤ a ∧ a < b.1 + b.2.1) && !b.2.2.testBit (a - b.1))))

private def ftCode : List (BitVec 32) :=
  [0x52800200#32, 0x94000000#32, 0xaa0003f3#32, 0xaa1303e0#32,
   0x94000000#32, 0xaa1303e0#32, 0x94000000#32, 0xd65f03c0#32]

private def ftChk (evs : List CallEv) (k : Nat) (s0 : State) (pc : BitVec 64) (cw : BitVec 32) (base : BitVec 64) : Bool :=
  match runCalls evs s0 with
  | some s1 =>
    match runN k s1 with
    | some t => t.pc == pc && t.readU32 t.pc == some cw && gpr t 0 == base
    | none => false
  | none => false

theorem freed_twice_witness :
    ftChk [.mallocOk 1 0x100004#64 0x94000000#32 0x100008#64 0x400000#64 16,
           .freeCall 2 0x100010#64 0x94000000#32 0x100014#64 0x400000#64]
          1 (mkState ftCode [] [(0x400000, 16)]) 0x100018#64 0x94000000#32 0x400000#64 = true := by
  kernel_rfl

private def nlCode : List (BitVec 32) :=
  [0x52800200#32, 0x94000000#32, 0xb9400008#32, 0xd65f03c0#32]

private def nlChk (evs : List CallEv) (k : Nat) (s0 : State) (pc : BitVec 64) : Bool :=
  match runCalls evs s0 with
  | some s1 =>
    match runN k s1 with
    | some t => t.pc == pc && (touches t).any (fun x => x.a == 0#64)
    | none => false
  | none => false

theorem null_witness :
    nlChk [.mallocNull 1 0x100004#64 0x94000000#32 0x100008#64]
          0 (mkState nlCode [] []) 0x100008#64 = true := by
  kernel_rfl

private def alCode : List (BitVec 32) :=
  [0x78614808#32, 0xd65f03c0#32]

private def alChk (k : Nat) (s0 : State) (pc : BitVec 64) : Bool :=
  match runN k s0 with
  | some t => t.pc == pc && (touches t).any (fun x => decide (1 < x.n ∧ x.n ≤ 8 ∧ x.a.toNat % x.n ≠ 0))
  | none => false

theorem align_witness :
    alChk 0 (mkState alCode [(0, 0x300000), (1, 1)] []) 0x100000#64 = true := by
  kernel_rfl

example : alChk 0 (mkState alCode [(0, 0x300000), (1, 2)] []) 0x100000#64 = false := by
  kernel_rfl

private def frCode : List (BitVec 32) :=
  [0x52800200#32, 0x94000000#32, 0xaa0003f3#32, 0x94000000#32,
   0xb9400268#32, 0xd65f03c0#32]

private def frChk (evs : List CallEv) (k : Nat) (s0 : State) (pc : BitVec 64) (base bsize : Nat) : Bool :=
  match runCalls evs s0 with
  | some s1 =>
    match runN k s1 with
    | some t => t.pc == pc && (touches t).any (fun x => decide (x.a.toNat < base + bsize ∧ base < x.a.toNat + x.len))
    | none => false
  | none => false

theorem freed_witness :
    frChk [.mallocOk 1 0x100004#64 0x94000000#32 0x100008#64 0x400000#64 16,
           .freeCall 1 0x10000c#64 0x94000000#32 0x100010#64 0x400000#64]
          0 (mkState frCode [] [(0x400000, 16)]) 0x100010#64 0x400000 16 = true := by
  kernel_rfl

private def huBadCode : List (BitVec 32) :=
  [0x52800200#32, 0x94000000#32, 0xaa0003f3#32, 0xaa0003f4#32, 0x52800049#32,
   0xb9000409#32, 0x52800028#32, 0xf8008e68#32, 0x94000000#32, 0x29402a89#32, 0xd65f03c0#32]

private def huOkCode : List (BitVec 32) :=
  [0x52800200#32, 0x94000000#32, 0xaa0003f3#32, 0xaa0003f4#32, 0x52800028#32,
   0x9e670100#32, 0xfd000000#32, 0xf8008e68#32, 0x94000000#32, 0x29402a89#32, 0xd65f03c0#32]

private def huChk (evs : List CallEv) (k : Nat) (s0 : State) (pc : BitVec 64) : Bool :=
  match runCallsM evs s0 [] with
  | some (s1, bs1) =>
    match runMasks k s1 bs1 with
    | some (t, bs) => t.pc == pc && hasUnwritten bs t
    | none => false
  | none => false

theorem heap_unwritten_witness :
    huChk [.mallocOk 1 0x100004#64 0x94000000#32 0x100008#64 0x400000#64 16,
           .extQuiet 6 0x100020#64 0x94000000#32 0x100024#64]
          0 (mkState huBadCode [] [(0x400000, 16)]) 0x100024#64 = true := by
  kernel_rfl

-- str d0, [x0] marks bytes 0..7 written alongside str x8, [x19, #8]! (bytes 8..15)
example :
    huChk [.mallocOk 1 0x100004#64 0x94000000#32 0x100008#64 0x400000#64 16,
           .extQuiet 6 0x100020#64 0x94000000#32 0x100024#64]
          0 (mkState huOkCode [] [(0x400000, 16)]) 0x100024#64 = false := by
  kernel_rfl

-- Unbounded self-recursion parity-step induction check
private def stackWords : List (BitVec 32) :=
  [0xa9be7bfd#32, 0xa9014ff4#32, 0x910003fd#32, 0x2a0003f3#32, 0xaa0103e0#32,
   0x34000093#32, 0x8b000401#32, 0x51000a60#32, 0x97fffff8#32]

private def imgOk (m : BitVec 64 → Option (BitVec 8)) : Prop :=
  ∀ j w, stackWords[j]? = some w → wordAt m (pcOf 0x100000#64 j) = some w

private def stkOk (lo hi : Nat) (m : BitVec 64 → Option (BitVec 8)) : Prop :=
  ∀ a : BitVec 64, lo ≤ a.toNat → a.toNat < hi → (m a).isSome = true

private theorem writeByte_imgOk {lo : Nat} (hlo : 0x100000 + 4 * stackWords.length ≤ lo)
    {s : State} (hi : imgOk s.mem) {addr : BitVec 64} (ha : lo ≤ addr.toNat) (b : BitVec 8) :
    imgOk (s.writeByte addr b).mem := by
  intro j w hj
  have hlt : j < stackWords.length := (List.getElem?_eq_some_iff.mp hj).1
  have hw := hi j w hj
  have hbyte (q : Nat) (hq : q < 4) : (pcOf 0x100000#64 j + BitVec.ofNat 64 q) ≠ addr := by
    have := addr.isLt
    intro heq
    have := congrArg BitVec.toNat heq
    unfold pcOf at this
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
    omega
  unfold wordAt State.readU32 at hw ⊢
  simp only [State.writeByte, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hw ⊢
  obtain ⟨b0, e0, b1, e1, b2, e2, b3, e3, rfl⟩ := hw
  refine ⟨b0, ?_, b1, ?_, b2, ?_, b3, ?_, rfl⟩
  · have h0 : pcOf 0x100000#64 j ≠ addr := by simpa [BitVec.add_zero] using hbyte 0 (by omega)
    simpa [h0] using e0
  · simpa [hbyte 1 (by omega)] using e1
  · simpa [hbyte 2 (by omega)] using e2
  · simpa [hbyte 3 (by omega)] using e3

private theorem writeByte_stkOk {lo hi : Nat} {s : State} (hs : stkOk lo hi s.mem)
    (addr : BitVec 64) (b : BitVec 8) : stkOk lo hi (s.writeByte addr b).mem := by
  intro a h1 h2
  show (if a = addr then some b else s.mem a).isSome = true
  split
  · rfl
  · exact hs a h1 h2

private theorem writeU32_imgOk {lo : Nat} (hlo : 0x100000 + 4 * stackWords.length ≤ lo)
    {s : State} (hi : imgOk s.mem) {addr : BitVec 64} (h1 : lo ≤ addr.toNat) (h2 : addr.toNat + 4 ≤ 2 ^ 64) (v : BitVec 32) :
    imgOk (s.writeU32 addr v).mem := by
  have ag (q : Nat) (hq : q < 4) : lo ≤ (addr + BitVec.ofNat 64 q).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  unfold State.writeU32
  exact writeByte_imgOk hlo (writeByte_imgOk hlo (writeByte_imgOk hlo (writeByte_imgOk hlo hi h1 _) (ag 1 (by omega)) _) (ag 2 (by omega)) _) (ag 3 (by omega)) _

private theorem writeU32_stkOk {lo hi : Nat} {s : State} (hs : stkOk lo hi s.mem) (addr : BitVec 64) (v : BitVec 32) :
    stkOk lo hi (s.writeU32 addr v).mem := by
  unfold State.writeU32
  exact writeByte_stkOk (writeByte_stkOk (writeByte_stkOk (writeByte_stkOk hs _ _) _ _) _ _) _ _

private theorem writeU64_imgOk {lo : Nat} (hlo : 0x100000 + 4 * stackWords.length ≤ lo)
    {s : State} (hi : imgOk s.mem) {addr : BitVec 64} (h1 : lo ≤ addr.toNat) (h2 : addr.toNat + 8 ≤ 2 ^ 64) (v : BitVec 64) :
    imgOk (s.writeU64 addr v).mem := by
  have hm : lo ≤ (addr + 4#64).toNat ∧ (addr + 4#64).toNat + 4 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  unfold State.writeU64
  exact writeU32_imgOk hlo (writeU32_imgOk hlo hi h1 (by omega) _) hm.1 hm.2 _

private theorem writeU64_stkOk {lo hi : Nat} {s : State} (hs : stkOk lo hi s.mem) (addr : BitVec 64) (v : BitVec 64) :
    stkOk lo hi (s.writeU64 addr v).mem := by
  unfold State.writeU64
  exact writeU32_stkOk (writeU32_stkOk hs _ _) _ _

private theorem checkMapped_stkOk {lo hi : Nat} {s : State} (hs : stkOk lo hi s.mem)
    (addr : BitVec 64) (n : Nat) (h1 : lo ≤ addr.toNat) (h2 : addr.toNat + n ≤ hi) (h3 : hi ≤ 2 ^ 64) :
    checkMapped s addr n = true := by
  induction n generalizing addr with
  | zero => rfl
  | succ n ih =>
    unfold checkMapped
    rw [Bool.and_eq_true]
    refine ⟨hs addr h1 (by omega), ?_⟩
    cases n with
    | zero => rfl
    | succ m =>
      exact ih (addr + 1#64) (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

private theorem maskWidth_odd {wd : Width} {v : BitVec 64} (h : v.toNat % 2 = 1) :
    (State.maskWidth wd v).toNat % 2 = 1 := by
  cases wd
  · show (v.setWidth 32).toNat % 2 = 1
    rw [BitVec.toNat_setWidth, Nat.mod_mod_of_dvd _ (by decide)]
    exact h
  · exact h

private theorem sub_odd (wd : Width) (a b : BitVec 64) (ha : a.toNat % 2 = 1) (hb : b.toNat % 2 = 0) :
    (evalAddSub .sub wd a b).1.toNat % 2 = 1 := by
  have hltA := a.isLt
  have hltB := b.isLt
  cases wd <;>
    simp only [evalAddSub, addWithCarry, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_not, ite_true] <;>
    repeat (rw [Nat.mod_mod_of_dvd _ (by decide)])
  · omega
  · omega

private theorem readGpr_odd {s : State} {r : Reg} (wd : Width) (hr : r.toNat < 31) (h : (gpr s r.toNat).toNat % 2 = 1) :
    (s.readGpr r wd).toNat % 2 = 1 := by
  unfold gpr at h; rw [dite_eq_left hr] at h
  unfold State.readGpr; rw [dite_eq_left hr]
  exact maskWidth_odd h

private theorem readGpr_ne_zero {s : State} {r : Reg} (wd : Width) (hr : r.toNat < 31) (h : (gpr s r.toNat).toNat % 2 = 1) :
    (s.readGpr r wd == 0#64) = false := by
  have h1 := readGpr_odd wd hr h
  rw [beq_eq_false_iff_ne]
  intro heq; rw [heq] at h1; simp at h1

private theorem writeGpr_self {s : State} {r : Reg} (wd : Width) (hr : r.toNat < 31) (v : BitVec 64) :
    gpr (s.writeGpr r wd v) r.toNat = State.maskWidth wd v := by
  unfold gpr State.writeGpr
  rw [ite_eq_left hr, dite_eq_left hr]
  simp only [ite_true]

private theorem writeGpr_other {s : State} {rd : Reg} {r : Nat} (wd : Width) (h : r ≠ rd.toNat) (v : BitVec 64) :
    gpr (s.writeGpr rd wd v) r = gpr s r := by
  unfold gpr State.writeGpr
  by_cases hrd : rd.toNat < 31 <;> by_cases hr : r < 31 <;> simp [hrd, hr, h]

private theorem evalPairAddr_pre_sp (s : State) (imm7 : BitVec 7) (h : isAligned s.sp 16 = true) :
    evalPairAddr s .x (.preIdx Reg.sp imm7) = .ok (s.sp + (imm7.signExtend 64 <<< 3), some (Reg.sp, s.sp + (imm7.signExtend 64 <<< 3))) := by
  simp [evalPairAddr, State.readGprSp, Reg.sp, State.maskWidth, h]

private theorem evalPairAddr_off_sp (s : State) (imm7 : BitVec 7) (h : isAligned s.sp 16 = true) :
    evalPairAddr s .x (.off Reg.sp imm7) = .ok (s.sp + (imm7.signExtend 64 <<< 3), none) := by
  simp [evalPairAddr, State.readGprSp, Reg.sp, State.maskWidth, h]

private theorem mov_reg_exec (s : State) (w : BitVec 32) (wd : Width) (rd rm : Reg) :
    execInstr s w (.logicReg .orr wd rd Reg.zr rm .lsl 0#6) = .next (advance (s.writeGpr rd wd (s.readGpr rm wd))) := by
  cases wd <;> simp [execInstr, evalLogic, LogicOp.setsFlags, applyShift, State.readGpr, Reg.zr, State.maskWidth] <;> split <;> simp [BitVec.setWidth_setWidth_of_le]

private theorem writeMem_x_imgOk {lo : Nat} (hlo : 0x100000 + 4 * stackWords.length ≤ lo)
    {s : State} (hi : imgOk s.mem) {addr : BitVec 64} (h1 : lo ≤ addr.toNat) (h2 : addr.toNat + 8 ≤ 2 ^ 64) (v : BitVec 64) :
    imgOk (writeMem s .x addr v).mem :=
  writeU64_imgOk hlo hi h1 h2 v

private theorem writeMem_x_stkOk {lo hi : Nat} {s : State} (hs : stkOk lo hi s.mem) (addr : BitVec 64) (v : BitVec 64) :
    stkOk lo hi (writeMem s .x addr v).mem :=
  writeU64_stkOk hs addr v

private theorem stp_x_exec {s : State} {r1 r2 : Reg} {addr : PairAddrMode} {eff : BitVec 64} {wb : Option (Reg × BitVec 64)}
    (h : evalPairAddr s .x addr = .ok (eff, wb)) (h1 : wbHasAlias r1 wb = false) (h2 : wbHasAlias r2 wb = false)
    (m1 : checkMapped s eff 8 = true) (m2 : checkMapped s (eff + 8#64) 8 = true)
    (raw : BitVec 32) : execInstr s raw (.stp .x r1 r2 addr) =
      .next (advance (writeMem (writeMem (applyWb s wb) .x eff (s.readGpr r1 .x)) .x (eff + 8#64) (s.readGpr r2 .x))) :=
  stp_exec h h1 h2 m1 m2 raw

private theorem writeMem_x_sp (s : State) (addr v : BitVec 64) : (writeMem s .x addr v).sp = s.sp := by
  unfold writeMem State.writeU64 State.writeU32 State.writeByte; rfl

private theorem writeMem_x_pc (s : State) (addr v : BitVec 64) : (writeMem s .x addr v).pc = s.pc := by
  unfold writeMem State.writeU64 State.writeU32 State.writeByte; rfl

private theorem writeMem_x_gprs (s : State) (addr v : BitVec 64) : (writeMem s .x addr v).gprs = s.gprs := by
  unfold writeMem State.writeU64 State.writeU32 State.writeByte; rfl

private theorem writeGpr_pc (s : State) (r : Reg) (wd : Width) (v : BitVec 64) : (s.writeGpr r wd v).pc = s.pc := by
  unfold State.writeGpr; split <;> rfl

private theorem writeGpr_sp (s : State) (r : Reg) (wd : Width) (v : BitVec 64) : (s.writeGpr r wd v).sp = s.sp := by
  unfold State.writeGpr; split <;> rfl

private theorem writeGpr_mem (s : State) (r : Reg) (wd : Width) (v : BitVec 64) : (s.writeGpr r wd v).mem = s.mem := by
  unfold State.writeGpr; split <;> rfl

private theorem writeGprSp_eq_writeGpr (s : State) (r : Reg) (hr : r.toNat < 31) (wd : Width) (v : BitVec 64) :
    s.writeGprSp r wd v = s.writeGpr r wd v := by
  unfold State.writeGprSp State.writeGpr
  rw [ite_eq_left hr, ite_eq_left hr]

private theorem setPc_pc (s : State) (p : BitVec 64) : (s.setPc p).pc = p := rfl
private theorem setPc_sp (s : State) (p : BitVec 64) : (s.setPc p).sp = s.sp := rfl
private theorem setPc_mem (s : State) (p : BitVec 64) : (s.setPc p).mem = s.mem := rfl
private theorem setPc_gprs (s : State) (p : BitVec 64) : (s.setPc p).gprs = s.gprs := rfl

private theorem advance_pc (s : State) : (advance s).pc = s.pc + 4#64 := rfl
private theorem advance_sp (s : State) : (advance s).sp = s.sp := rfl
private theorem advance_mem (s : State) : (advance s).mem = s.mem := rfl
private theorem advance_gprs (s : State) : (advance s).gprs = s.gprs := rfl

private theorem gpr_advance (s : State) (r : Nat) : gpr (advance s) r = gpr s r := rfl
private theorem gpr_setPc (s : State) (p : BitVec 64) (r : Nat) : gpr (s.setPc p) r = gpr s r := rfl

private theorem applyWb_sp_some (s : State) (v : BitVec 64) : (applyWb s (some (Reg.sp, v))).sp = v := by
  unfold applyWb State.writeGprSp Reg.sp State.maskWidth
  simp

private theorem applyWb_sp_pc (s : State) (v : BitVec 64) : (applyWb s (some (Reg.sp, v))).pc = s.pc := by
  unfold applyWb State.writeGprSp Reg.sp
  simp

private theorem applyWb_sp_gprs (s : State) (v : BitVec 64) : (applyWb s (some (Reg.sp, v))).gprs = s.gprs := by
  unfold applyWb State.writeGprSp Reg.sp
  simp

private theorem applyWb_sp_mem (s : State) (v : BitVec 64) : (applyWb s (some (Reg.sp, v))).mem = s.mem := by
  unfold applyWb State.writeGprSp Reg.sp
  simp

private theorem hlo_ok : 0x100000 + 4 * stackWords.length ≤ 0x7f7effe0 := by decide

private theorem step0_ok (s0 : State)
    (hpc0 : s0.pc = pcOf 0x100000#64 0)
    (himg0 : imgOk s0.mem)
    (hstk0 : stkOk 0x7f7effe0 0x7fff0000 s0.mem)
    (hodd0 : (gpr s0 0).toNat % 2 = 1)
    (hsp16 : s0.sp.toNat % 16 = 0)
    (hlo0 : 0x7f7effe0 + 32 ≤ s0.sp.toNat)
    (hhi0 : s0.sp.toNat ≤ 0x7fff0000) :
    ∃ s1, runN 1 s0 = some s1 ∧
      s1.pc = pcOf 0x100000#64 1 ∧
      s1.sp = s0.sp - 0x20#64 ∧
      imgOk s1.mem ∧
      stkOk 0x7f7effe0 0x7fff0000 s1.mem ∧
      (gpr s1 0).toNat % 2 = 1 := by
  have hrw0 : s0.readU32 s0.pc = some 0xa9be7bfd#32 := by rw [hpc0]; exact himg0 0 0xa9be7bfd#32 rfl
  have ha0 : s0.pc.toNat % 4 = 0 := by rw [hpc0]; exact pc_aligned (by decide) 0
  have hdec0 : decode 0xa9be7bfd#32 = some (.stp .x 29#5 30#5 (.preIdx Reg.sp 0x7c#7)) := by kernel_rfl
  have heff0 : s0.sp + (0x7c#7).signExtend 64 <<< 3 = s0.sp - 0x20#64 := by
    have himm : (0x7c#7).signExtend 64 <<< 3 = -(0x20#64) := by decide
    rw [himm, ← BitVec.sub_eq_add_neg]
  have hal0 : isAligned s0.sp 16 = true := by unfold isAligned; rw [beq_iff_eq]; omega
  have heva0 : evalPairAddr s0 .x (.preIdx Reg.sp 0x7c#7) = .ok (s0.sp - 0x20#64, some (Reg.sp, s0.sp - 0x20#64)) := by
    rw [evalPairAddr_pre_sp s0 0x7c#7 hal0, heff0]
  have hefn0 : (s0.sp - 0x20#64).toNat = s0.sp.toNat - 0x20 := by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hm1 : checkMapped s0 (s0.sp - 0x20#64) 8 = true := checkMapped_stkOk hstk0 _ 8 (by omega) (by omega) (by decide)
  have hm2 : checkMapped s0 ((s0.sp - 0x20#64) + 8#64) 8 = true :=
    checkMapped_stkOk hstk0 _ 8 (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by decide)
  have h1 := one ((next1_word ha0 hrw0 hdec0).trans (stp_x_exec heva0 rfl rfl hm1 hm2 _))
  refine ⟨_, h1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [advance_pc, writeMem_x_pc, writeMem_x_pc, applyWb_sp_pc, hpc0, pc_next]
  · rw [advance_sp, writeMem_x_sp, writeMem_x_sp, applyWb_sp_some]
  · rw [advance_mem]
    have hmem0 : imgOk (applyWb s0 (some (Reg.sp, s0.sp - 0x20#64))).mem := by rw [applyWb_sp_mem]; exact himg0
    exact writeMem_x_imgOk hlo_ok (writeMem_x_imgOk hlo_ok hmem0 (by omega) (by omega) _) (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) _
  · rw [advance_mem]
    have hmem0 : stkOk 0x7f7effe0 0x7fff0000 (applyWb s0 (some (Reg.sp, s0.sp - 0x20#64))).mem := by rw [applyWb_sp_mem]; exact hstk0
    exact writeMem_x_stkOk (writeMem_x_stkOk hmem0 _ _) _ _
  · rw [gpr_advance]; unfold gpr; rw [writeMem_x_gprs, writeMem_x_gprs, applyWb_sp_gprs]; exact hodd0

private theorem step1_ok (s1 : State) (sp0 : BitVec 64)
    (hpc1 : s1.pc = pcOf 0x100000#64 1)
    (hsp1 : s1.sp = sp0 - 0x20#64)
    (himg1 : imgOk s1.mem)
    (hstk1 : stkOk 0x7f7effe0 0x7fff0000 s1.mem)
    (hodd1 : (gpr s1 0).toNat % 2 = 1)
    (hsp16 : sp0.toNat % 16 = 0)
    (hlo0 : 0x7f7effe0 + 32 ≤ sp0.toNat)
    (hhi0 : sp0.toNat ≤ 0x7fff0000) :
    ∃ s2, runN 1 s1 = some s2 ∧
      s2.pc = pcOf 0x100000#64 2 ∧
      s2.sp = sp0 - 0x20#64 ∧
      imgOk s2.mem ∧
      stkOk 0x7f7effe0 0x7fff0000 s2.mem ∧
      (gpr s2 0).toNat % 2 = 1 := by
  have hrw1 : s1.readU32 s1.pc = some 0xa9014ff4#32 := by rw [hpc1]; exact himg1 1 0xa9014ff4#32 rfl
  have ha1 : s1.pc.toNat % 4 = 0 := by rw [hpc1]; exact pc_aligned (by decide) 1
  have hdec1 : decode 0xa9014ff4#32 = some (.stp .x 20#5 19#5 (.off Reg.sp 0x2#7)) := by kernel_rfl
  have hspn1 : s1.sp.toNat = sp0.toNat - 0x20 := by rw [hsp1, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have heff1 : s1.sp + (0x2#7).signExtend 64 <<< 3 = sp0 - 0x10#64 := by
    have himm : (0x2#7).signExtend 64 <<< 3 = 0x10#64 := by decide
    rw [himm, hsp1, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, show (-(0x20#64) + 0x10#64 : BitVec 64) = -(0x10#64) by decide]
  have hal1 : isAligned s1.sp 16 = true := by unfold isAligned; rw [beq_iff_eq]; omega
  have heva1 : evalPairAddr s1 .x (.off Reg.sp 0x2#7) = .ok (sp0 - 0x10#64, none) := by
    rw [evalPairAddr_off_sp s1 0x2#7 hal1, heff1]
  have hefn1 : (sp0 - 0x10#64).toNat = sp0.toNat - 0x10 := by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hm1 : checkMapped s1 (sp0 - 0x10#64) 8 = true := checkMapped_stkOk hstk1 _ 8 (by omega) (by omega) (by decide)
  have hm2 : checkMapped s1 ((sp0 - 0x10#64) + 8#64) 8 = true :=
    checkMapped_stkOk hstk1 _ 8 (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by decide)
  have h2 := one ((next1_word ha1 hrw1 hdec1).trans (stp_x_exec heva1 rfl rfl hm1 hm2 _))
  refine ⟨_, h2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [advance_pc, writeMem_x_pc, writeMem_x_pc]; change (applyWb s1 none).pc + 4#64 = _; exact hpc1 ▸ pc_next 0x100000#64 1
  · rw [advance_sp, writeMem_x_sp, writeMem_x_sp]; exact hsp1
  · rw [advance_mem]
    exact writeMem_x_imgOk hlo_ok (writeMem_x_imgOk hlo_ok himg1 (by omega) (by omega) _) (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) _
  · rw [advance_mem]
    exact writeMem_x_stkOk (writeMem_x_stkOk hstk1 _ _) _ _
  · rw [gpr_advance]; unfold gpr; rw [writeMem_x_gprs, writeMem_x_gprs]; exact hodd1

private theorem step2_to_8_ok (s2 : State) (sp0 : BitVec 64)
    (hpc2 : s2.pc = pcOf 0x100000#64 2)
    (hsp2 : s2.sp = sp0 - 0x20#64)
    (himg2 : imgOk s2.mem)
    (hstk2 : stkOk 0x7f7effe0 0x7fff0000 s2.mem)
    (hodd2 : (gpr s2 0).toNat % 2 = 1) :
    ∃ s9, runN 7 s2 = some s9 ∧
      s9.pc = pcOf 0x100000#64 0 ∧
      s9.sp = sp0 - 0x20#64 ∧
      imgOk s9.mem ∧
      stkOk 0x7f7effe0 0x7fff0000 s9.mem ∧
      (gpr s9 0).toNat % 2 = 1 := by
  -- 2: mov x29, sp (add x29, sp, #0)
  have hrw2 : s2.readU32 s2.pc = some 0x910003fd#32 := by rw [hpc2]; exact himg2 2 0x910003fd#32 rfl
  have ha2 : s2.pc.toNat % 4 = 0 := by rw [hpc2]; exact pc_aligned (by decide) 2
  have hdec2 : decode 0x910003fd#32 = some (.addSubImm .add .x 29#5 31#5 0x0#12 false) := by kernel_rfl
  let s3 : State := advance (s2.writeGpr 29#5 .x (evalAddSub .add .x (s2.readGprSp 31#5 .x) ((0x0#12 : BitVec 12).setWidth 64)).1)
  have hrun2 : runN 1 s2 = some s3 := one ((next1_word ha2 hrw2 hdec2).trans (by simp only [execInstr, evalAddSub, AddSubOp.setsFlags, Bool.false_eq_true, ite_false, writeGprSp_eq_writeGpr s2 29#5 (by decide)]; rfl))
  have hpc3 : s3.pc = pcOf 0x100000#64 3 := by dsimp only [s3]; rw [advance_pc, writeGpr_pc, hpc2, pc_next]
  have hsp3 : s3.sp = sp0 - 0x20#64 := by dsimp only [s3]; rw [advance_sp, writeGpr_sp, hsp2]
  have himg3 : imgOk s3.mem := by dsimp only [s3]; rw [advance_mem, writeGpr_mem]; exact himg2
  have hstk3 : stkOk 0x7f7effe0 0x7fff0000 s3.mem := by dsimp only [s3]; rw [advance_mem, writeGpr_mem]; exact hstk2
  have hodd_3_0 : (gpr s3 0).toNat % 2 = 1 := by
    dsimp only [s3]; rw [gpr_advance, writeGpr_other (rd := 29#5) .x (by decide) _]; exact hodd2
  -- 3: mov w19, w0
  have hrw3 : s3.readU32 s3.pc = some 0x2a0003f3#32 := by rw [hpc3]; exact himg3 3 0x2a0003f3#32 rfl
  have ha3 : s3.pc.toNat % 4 = 0 := by rw [hpc3]; exact pc_aligned (by decide) 3
  have hdec3 : decode 0x2a0003f3#32 = some (.logicReg .orr .w 19#5 Reg.zr 0#5 .lsl 0#6) := by kernel_rfl
  let s4 : State := advance (s3.writeGpr 19#5 .w (s3.readGpr 0#5 .w))
  have hrun3 : runN 1 s3 = some s4 := one ((next1_word ha3 hrw3 hdec3).trans (mov_reg_exec s3 _ .w 19#5 0#5))
  have hpc4 : s4.pc = pcOf 0x100000#64 4 := by dsimp only [s4]; rw [advance_pc, writeGpr_pc, hpc3, pc_next]
  have hsp4 : s4.sp = sp0 - 0x20#64 := by dsimp only [s4]; rw [advance_sp, writeGpr_sp, hsp3]
  have himg4 : imgOk s4.mem := by dsimp only [s4]; rw [advance_mem, writeGpr_mem]; exact himg3
  have hstk4 : stkOk 0x7f7effe0 0x7fff0000 s4.mem := by dsimp only [s4]; rw [advance_mem, writeGpr_mem]; exact hstk3
  have hodd_4_19 : (gpr s4 19).toNat % 2 = 1 := by
    dsimp only [s4]; rw [gpr_advance]
    have hself := writeGpr_self (s := s3) (r := 19#5) .w (by decide) (s3.readGpr 0#5 .w)
    change gpr (s3.writeGpr 19#5 .w (s3.readGpr 0#5 .w)) 19 = _ at hself
    rw [hself]
    exact maskWidth_odd (readGpr_odd .w (by decide) hodd_3_0)
  -- 4: mov x0, x1
  have hrw4 : s4.readU32 s4.pc = some 0xaa0103e0#32 := by rw [hpc4]; exact himg4 4 0xaa0103e0#32 rfl
  have ha4 : s4.pc.toNat % 4 = 0 := by rw [hpc4]; exact pc_aligned (by decide) 4
  have hdec4 : decode 0xaa0103e0#32 = some (.logicReg .orr .x 0#5 Reg.zr 1#5 .lsl 0#6) := by kernel_rfl
  let s5 : State := advance (s4.writeGpr 0#5 .x (s4.readGpr 1#5 .x))
  have hrun4 : runN 1 s4 = some s5 := one ((next1_word ha4 hrw4 hdec4).trans (mov_reg_exec s4 _ .x 0#5 1#5))
  have hpc5 : s5.pc = pcOf 0x100000#64 5 := by dsimp only [s5]; rw [advance_pc, writeGpr_pc, hpc4, pc_next]
  have hsp5 : s5.sp = sp0 - 0x20#64 := by dsimp only [s5]; rw [advance_sp, writeGpr_sp, hsp4]
  have himg5 : imgOk s5.mem := by dsimp only [s5]; rw [advance_mem, writeGpr_mem]; exact himg4
  have hstk5 : stkOk 0x7f7effe0 0x7fff0000 s5.mem := by dsimp only [s5]; rw [advance_mem, writeGpr_mem]; exact hstk4
  have hodd_5_19 : (gpr s5 19).toNat % 2 = 1 := by
    dsimp only [s5]; rw [gpr_advance, writeGpr_other (rd := 0#5) .x (by decide) _]; exact hodd_4_19
  -- 5: cbz w19, +16 (not taken)
  have hrw5 : s5.readU32 s5.pc = some 0x34000093#32 := by rw [hpc5]; exact himg5 5 0x34000093#32 rfl
  have ha5 : s5.pc.toNat % 4 = 0 := by rw [hpc5]; exact pc_aligned (by decide) 5
  have hdec5 : decode 0x34000093#32 = some (.cbz .w 19#5 0x4#19) := by kernel_rfl
  let s6 : State := advance s5
  have hnz5 : (s5.readGpr 19#5 .w == 0#64) = false := readGpr_ne_zero .w (by decide) hodd_5_19
  have hrun5 : runN 1 s5 = some s6 := one ((next1_word ha5 hrw5 hdec5).trans (by simp only [execInstr, hnz5, Bool.false_eq_true, ite_false]; rfl))
  have hpc6 : s6.pc = pcOf 0x100000#64 6 := by dsimp only [s6]; rw [advance_pc, hpc5, pc_next]
  have hsp6 : s6.sp = sp0 - 0x20#64 := hsp5
  have himg6 : imgOk s6.mem := himg5
  have hstk6 : stkOk 0x7f7effe0 0x7fff0000 s6.mem := hstk5
  have hodd_6_19 : (gpr s6 19).toNat % 2 = 1 := hodd_5_19
  -- 6: add x1, x0, x0, lsl #1
  have hrw6 : s6.readU32 s6.pc = some 0x8b000401#32 := by rw [hpc6]; exact himg6 6 0x8b000401#32 rfl
  have ha6 : s6.pc.toNat % 4 = 0 := by rw [hpc6]; exact pc_aligned (by decide) 6
  have hdec6 : decode 0x8b000401#32 = some (.addSubReg .add .x 1#5 0#5 0#5 .lsl 1#6) := by kernel_rfl
  let s7 : State := advance (s6.writeGpr 1#5 .x (evalAddSub .add .x (s6.readGpr 0#5 .x) (applyShift .x .lsl (s6.readGpr 0#5 .x) 1)).1)
  have hrun6 : runN 1 s6 = some s7 := one ((next1_word ha6 hrw6 hdec6).trans rfl)
  have hpc7 : s7.pc = pcOf 0x100000#64 7 := by dsimp only [s7]; rw [advance_pc, writeGpr_pc, hpc6, pc_next]
  have hsp7 : s7.sp = sp0 - 0x20#64 := by dsimp only [s7]; rw [advance_sp, writeGpr_sp, hsp6]
  have himg7 : imgOk s7.mem := by dsimp only [s7]; rw [advance_mem, writeGpr_mem]; exact himg6
  have hstk7 : stkOk 0x7f7effe0 0x7fff0000 s7.mem := by dsimp only [s7]; rw [advance_mem, writeGpr_mem]; exact hstk6
  have hodd_7_19 : (gpr s7 19).toNat % 2 = 1 := by
    dsimp only [s7]; rw [gpr_advance, writeGpr_other (rd := 1#5) .x (by decide) _]; exact hodd_6_19
  -- 7: sub w0, w19, #2
  have hrw7 : s7.readU32 s7.pc = some 0x51000a60#32 := by rw [hpc7]; exact himg7 7 0x51000a60#32 rfl
  have ha7 : s7.pc.toNat % 4 = 0 := by rw [hpc7]; exact pc_aligned (by decide) 7
  have hdec7 : decode 0x51000a60#32 = some (.addSubImm .sub .w 0#5 19#5 0x2#12 false) := by kernel_rfl
  let s8 : State := advance (s7.writeGpr 0#5 .w (evalAddSub .sub .w (s7.readGprSp 19#5 .w) ((0x2#12 : BitVec 12).setWidth 64)).1)
  have hrun7 : runN 1 s7 = some s8 := one ((next1_word ha7 hrw7 hdec7).trans (by simp only [execInstr, evalAddSub, AddSubOp.setsFlags, Bool.false_eq_true, ite_false, writeGprSp_eq_writeGpr s7 0#5 (by decide)]; rfl))
  have hpc8 : s8.pc = pcOf 0x100000#64 8 := by dsimp only [s8]; rw [advance_pc, writeGpr_pc, hpc7, pc_next]
  have hsp8 : s8.sp = sp0 - 0x20#64 := by dsimp only [s8]; rw [advance_sp, writeGpr_sp, hsp7]
  have himg8 : imgOk s8.mem := by dsimp only [s8]; rw [advance_mem, writeGpr_mem]; exact himg7
  have hstk8 : stkOk 0x7f7effe0 0x7fff0000 s8.mem := by dsimp only [s8]; rw [advance_mem, writeGpr_mem]; exact hstk7
  have hodd_8_0 : (gpr s8 0).toNat % 2 = 1 := by
    dsimp only [s8]; rw [gpr_advance]
    have hself := writeGpr_self (s := s7) (r := 0#5) .w (by decide) (evalAddSub .sub .w (s7.readGprSp 19#5 .w) ((0x2#12 : BitVec 12).setWidth 64)).1
    change gpr (s7.writeGpr 0#5 .w (evalAddSub .sub .w (s7.readGprSp 19#5 .w) ((0x2#12 : BitVec 12).setWidth 64)).1) 0 = _ at hself
    rw [hself]
    exact maskWidth_odd (sub_odd .w (s7.readGpr 19#5 .w) 0x2#64 (readGpr_odd .w (by decide) hodd_7_19) (by decide))
  -- 8: bl -32
  have hrw8 : s8.readU32 s8.pc = some 0x97fffff8#32 := by rw [hpc8]; exact himg8 8 0x97fffff8#32 rfl
  have ha8 : s8.pc.toNat % 4 = 0 := by rw [hpc8]; exact pc_aligned (by decide) 8
  have hdec8 : decode 0x97fffff8#32 = some (.bl 0x3fffff8#26) := by kernel_rfl
  let s9 : State := (s8.writeGpr Reg.lr .x (s8.pc + 4#64)).setPc (s8.pc + ((0x3fffff8#26 : BitVec 26).signExtend 64 <<< 2))
  have hrun8 : runN 1 s8 = some s9 := one ((next1_word ha8 hrw8 hdec8).trans rfl)
  have hpc9 : s9.pc = pcOf 0x100000#64 0 := by dsimp only [s9]; rw [setPc_pc, hpc8]; decide
  have hsp9 : s9.sp = sp0 - 0x20#64 := by dsimp only [s9]; rw [setPc_sp, writeGpr_sp, hsp8]
  have himg9 : imgOk s9.mem := by dsimp only [s9]; rw [setPc_mem, writeGpr_mem]; exact himg8
  have hstk9 : stkOk 0x7f7effe0 0x7fff0000 s9.mem := by dsimp only [s9]; rw [setPc_mem, writeGpr_mem]; exact hstk8
  have hodd_9_0 : (gpr s9 0).toNat % 2 = 1 := by
    dsimp only [s9]; rw [gpr_setPc, writeGpr_other (rd := Reg.lr) .x (by decide) _]; exact hodd_8_0
  have hr2 : runN 2 s2 = some s4 := by rw [show 2 = 1 + 1 by omega, runN_add, hrun2]; exact hrun3
  have hr3 : runN 3 s2 = some s5 := by rw [show 3 = 2 + 1 by omega, runN_add, hr2]; exact hrun4
  have hr4 : runN 4 s2 = some s6 := by rw [show 4 = 3 + 1 by omega, runN_add, hr3]; exact hrun5
  have hr5 : runN 5 s2 = some s7 := by rw [show 5 = 4 + 1 by omega, runN_add, hr4]; exact hrun6
  have hr6 : runN 6 s2 = some s8 := by rw [show 6 = 5 + 1 by omega, runN_add, hr5]; exact hrun7
  have hr7 : runN 7 s2 = some s9 := by rw [show 7 = 6 + 1 by omega, runN_add, hr6]; exact hrun8
  exact ⟨s9, hr7, hpc9, hsp9, himg9, hstk9, hodd_9_0⟩

private theorem step_iter (s0 : State)
    (hpc0 : s0.pc = pcOf 0x100000#64 0)
    (himg0 : imgOk s0.mem)
    (hstk0 : stkOk 0x7f7effe0 0x7fff0000 s0.mem)
    (hodd0 : (gpr s0 0).toNat % 2 = 1)
    (hsp16 : s0.sp.toNat % 16 = 0)
    (hlo0 : 0x7f7effe0 + 32 ≤ s0.sp.toNat)
    (hhi0 : s0.sp.toNat ≤ 0x7fff0000) :
    ∃ s', runN 9 s0 = some s' ∧
      s'.pc = pcOf 0x100000#64 0 ∧
      s'.sp = s0.sp - 0x20#64 ∧
      imgOk s'.mem ∧
      stkOk 0x7f7effe0 0x7fff0000 s'.mem ∧
      (gpr s' 0).toNat % 2 = 1 := by
  obtain ⟨s1, hr1, hpc1, hsp1, himg1, hstk1, hodd1⟩ := step0_ok s0 hpc0 himg0 hstk0 hodd0 hsp16 hlo0 hhi0
  obtain ⟨s2, hr2, hpc2, hsp2, himg2, hstk2, hodd2⟩ := step1_ok s1 s0.sp hpc1 hsp1 himg1 hstk1 hodd1 hsp16 hlo0 hhi0
  obtain ⟨s9, hr9, hpc9, hsp9, himg9, hstk9, hodd9⟩ := step2_to_8_ok s2 s0.sp hpc2 hsp2 himg2 hstk2 hodd2
  refine ⟨s9, ?_, hpc9, hsp9, himg9, hstk9, hodd9⟩
  rw [show 9 = 1 + (1 + 7) by omega, runN_add, hr1]
  dsimp only [Option.bind]
  rw [runN_add, hr2]
  exact hr9

private theorem rec_iter (n : Nat) :
    ∀ (s : State),
      s.pc = pcOf 0x100000#64 0 →
      imgOk s.mem →
      stkOk 0x7f7effe0 0x7fff0000 s.mem →
      (gpr s 0).toNat % 2 = 1 →
      s.sp.toNat % 16 = 0 →
      0x7f7effe0 + n * 32 ≤ s.sp.toNat →
      s.sp.toNat ≤ 0x7fff0000 →
      ∃ s', runN (n * 9) s = some s' ∧
        s'.pc = pcOf 0x100000#64 0 ∧
        s'.sp = s.sp - BitVec.ofNat 64 (n * 32) := by
  induction n with
  | zero =>
    intro s hpc _ _ _ _ _ _
    exact ⟨s, rfl, hpc, by simp⟩
  | succ n ih =>
    intro s hpc himg hstk hodd hsp16 hlo hhi
    obtain ⟨s1, hr1, hpc1, hsp1, himg1, hstk1, hodd1⟩ := step_iter s hpc himg hstk hodd hsp16 (by omega) hhi
    have hsp1n : s1.sp.toNat = s.sp.toNat - 32 := by have := s.sp.isLt; rw [hsp1, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    obtain ⟨s2, hr2, hpc2, hsp2⟩ := ih s1 hpc1 himg1 hstk1 hodd1 (by omega) (by omega) (by omega)
    refine ⟨s2, ?_, hpc2, ?_⟩
    · rw [show (n + 1) * 9 = 9 + n * 9 by omega, runN_add, hr1]; exact hr2
    · rw [hsp2, hsp1]; have := s.sp.isLt; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

theorem stack_witness : ∀ (s0 : State),
    s0.pc = 0x100000#64 →
    s0.sp = 0x7fff0000#64 →
    imgOk s0.mem →
    stkOk 0x7f7effe0 0x7fff0000 s0.mem →
    (gpr s0 0).toNat % 2 = 1 →
    ∃ s', runN (262145 * 9) s0 = some s' ∧
      s'.sp = 0x7f7effe0#64 ∧
      s'.pc = 0x100000#64 := by
  intro s0 hpc hsp himg hstk hodd
  obtain ⟨s', hr, hpc', hsp'⟩ := rec_iter 262145 s0 (by rw [hpc]; rfl) himg hstk hodd (by rw [hsp]; decide) (by rw [hsp]; decide) (by rw [hsp]; decide)
  exact ⟨s', hr, by rw [hsp', hsp]; decide, hpc'⟩

end A64Safe.Ub.WitnessTest

#print axioms A64Safe.Ub.WitnessTest.freed_twice_witness
#print axioms A64Safe.Ub.WitnessTest.null_witness
#print axioms A64Safe.Ub.WitnessTest.align_witness
#print axioms A64Safe.Ub.WitnessTest.freed_witness
#print axioms A64Safe.Ub.WitnessTest.heap_unwritten_witness
#print axioms A64Safe.Ub.WitnessTest.stack_witness
