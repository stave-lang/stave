import A64Leaf.WholeDefs

set_option autoImplicit false

namespace A64Leaf

private theorem applyByteAt_other {mem : BitVec 64 → Option (BitVec 8)} {a addr : BitVec 64}
    {b : BitVec 8} (h : a ≠ addr) :
    applyByteAt mem addr b a = mem a := by
  unfold applyByteAt; rw [ite_eq_right h]

private theorem applyByteAt_self (mem : BitVec 64 → Option (BitVec 8)) (addr : BitVec 64)
    (b : BitVec 8) :
    applyByteAt mem addr b addr = some b := by
  unfold applyByteAt; rw [ite_eq_left rfl]

theorem applyByteAt_eq_of_mem_eq {m1 m2 : BitVec 64 → Option (BitVec 8)}
    {addr a : BitVec 64} {b : BitVec 8} (h : m1 a = m2 a) :
    applyByteAt m1 addr b a = applyByteAt m2 addr b a := by
  unfold applyByteAt
  split <;> simp [h]

theorem readMem_writeMem_same_b (s : A64.State) (addr val : BitVec 64) (signed : Bool) (wd : A64.Width) :
    (if signed then A64.readMemSigned (A64.writeMem s .b addr val) .b wd addr
     else A64.readMem (A64.writeMem s .b addr val) .b addr) =
      some (evalSymUn (if signed then .sext 8 else .zext 8) wd val) := by
  have hb0 : (A64.writeMem s .b addr val).mem addr = some (val.setWidth 8) := by
    rw [writeMem_mem_eq]; unfold applyMemWrite; exact applyByteAt_self _ _ _
  cases signed <;> cases wd <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, A64.readMem, A64.readMemSigned,
      A64.State.readU8, hb0, Option.map_some, Option.some.injEq, evalSymUn, zextBv, sextBv, A64.State.maskWidth]
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases hlt : i < 32 <;> by_cases h8 : i < 8 <;>
      simp [BitVec.getLsbD_setWidth, hlt, h8, hi]

private theorem add_off_ne_small (addr : BitVec 64) (i j n : Nat) (hi : i < n) (hj : j < n)
    (hn : n ≤ 8) (hij : i ≠ j) :
    addr + BitVec.ofNat 64 i ≠ addr + BitVec.ofNat 64 j := by
  intro heq
  have ht := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at ht
  omega

theorem readMem_writeMem_same_h (s : A64.State) (addr val : BitVec 64) (signed : Bool) (wd : A64.Width) :
    (if signed then A64.readMemSigned (A64.writeMem s .h addr val) .h wd addr
     else A64.readMem (A64.writeMem s .h addr val) .h addr) =
      some (evalSymUn (if signed then .sext 16 else .zext 16) wd val) := by
  have hb0 : (A64.writeMem s .h addr val).mem addr = some ((val.setWidth 16).setWidth 8) := by
    rw [writeMem_mem_eq]; unfold applyMemWrite; dsimp only
    rw [applyByteAt_other (by intro heq; have := congrArg BitVec.toNat heq; simp [BitVec.toNat_add] at this; omega)]
    exact applyByteAt_self _ _ _
  have hb1 : (A64.writeMem s .h addr val).mem (addr + 1#64) = some (((val.setWidth 16) >>> 8).setWidth 8) := by
    rw [writeMem_mem_eq]; unfold applyMemWrite; dsimp only
    exact applyByteAt_self _ _ _
  have h16 : (A64.writeMem s .h addr val).readU16 addr = some (val.setWidth 16) := by
    unfold A64.State.readU16
    simp only [hb0, hb1, Bind.bind, Option.bind, Pure.pure]
    change some _ = some _
    congr 1
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
    by_cases h8 : i < 8
    · simp [h8]
    · simp [show ¬(i < 8) by omega, show i - 8 < 8 by omega, show i - 8 < 16 by omega, show 8 + (i - 8) = i by omega, hi]
  cases signed <;> cases wd <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, A64.readMem, A64.readMemSigned,
      h16, Option.map_some, Option.some.injEq, evalSymUn, zextBv, sextBv, A64.State.maskWidth]
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases hlt : i < 32 <;> by_cases h16' : i < 16 <;>
      simp [BitVec.getLsbD_setWidth, hlt, h16', hi]

theorem readMem_writeMem_same_w (s : A64.State) (addr val : BitVec 64) (signed : Bool) (wd : A64.Width) :
    (if signed then A64.readMemSigned (A64.writeMem s .w addr val) .w wd addr
     else A64.readMem (A64.writeMem s .w addr val) .w addr) =
      some (evalSymUn (if signed then .sext 32 else .zext 32) wd val) := by
  have hb0 : (A64.writeMem s .w addr val).mem addr = some ((val.setWidth 32).setWidth 8) := by
    rw [writeMem_mem_eq]; unfold applyMemWrite; dsimp only
    have h0 : ∀ j : Nat, 1 ≤ j → j < 4 → addr ≠ addr + BitVec.ofNat 64 j := fun j h1 h2 => by
      simpa using add_off_ne_small addr 0 j 4 (by omega) h2 (by omega) (by omega)
    rw [applyByteAt_other (h0 3 (by omega) (by omega)),
        applyByteAt_other (h0 2 (by omega) (by omega)),
        applyByteAt_other (h0 1 (by omega) (by omega))]
    exact applyByteAt_self _ _ _
  have hb1 : (A64.writeMem s .w addr val).mem (addr + 1#64) = some (((val.setWidth 32) >>> 8).setWidth 8) := by
    rw [writeMem_mem_eq]; unfold applyMemWrite; dsimp only
    repeat rw [applyByteAt_other (add_off_ne_small addr 1 _ 4 (by omega) (by omega) (by omega) (by omega))]
    exact applyByteAt_self _ _ _
  have hb2 : (A64.writeMem s .w addr val).mem (addr + 2#64) = some (((val.setWidth 32) >>> 16).setWidth 8) := by
    rw [writeMem_mem_eq]; unfold applyMemWrite; dsimp only
    repeat rw [applyByteAt_other (add_off_ne_small addr 2 _ 4 (by omega) (by omega) (by omega) (by omega))]
    exact applyByteAt_self _ _ _
  have hb3 : (A64.writeMem s .w addr val).mem (addr + 3#64) = some (((val.setWidth 32) >>> 24).setWidth 8) := by
    rw [writeMem_mem_eq]; unfold applyMemWrite; dsimp only
    exact applyByteAt_self _ _ _
  have h32 : (A64.writeMem s .w addr val).readU32 addr = some (val.setWidth 32) := by
    unfold A64.State.readU32
    simp only [hb0, hb1, hb2, hb3, Bind.bind, Option.bind, Pure.pure]
    change some _ = some _
    congr 1
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
    have hcases : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
    rcases hcases with h | h | h | h
    · simp [show i < 8 by omega, show i < 16 by omega, show i < 24 by omega]
    · simp [show ¬(i < 8) by omega, show i < 16 by omega, show i < 24 by omega, show i < 32 by omega,
        show i - 8 < 8 by omega, show i - 8 < 32 by omega, show 8 + (i - 8) = i by omega]
    · simp [show ¬(i < 8) by omega, show ¬(i < 16) by omega, show i < 24 by omega, show i < 32 by omega,
        show i - 16 < 8 by omega, show i - 16 < 32 by omega, show 16 + (i - 16) = i by omega,
        show ¬(i - 8 < 8) by omega]
    · simp [show ¬(i < 8) by omega, show ¬(i < 16) by omega, show ¬(i < 24) by omega, show i < 32 by omega,
        show i - 24 < 8 by omega, show i - 24 < 32 by omega, show 24 + (i - 24) = i by omega,
        show ¬(i - 16 < 8) by omega, show ¬(i - 8 < 8) by omega]
  cases signed <;> cases wd <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, A64.readMem, A64.readMemSigned,
      h32, Option.map_some, Option.some.injEq, evalSymUn, zextBv, sextBv, A64.State.maskWidth]
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases hlt : i < 32 <;>
      simp [BitVec.getLsbD_setWidth, hlt, hi]

theorem readMem_writeMem_same_x (s : A64.State) (addr val : BitVec 64) (signed : Bool) :
    (if signed then A64.readMemSigned (A64.writeMem s .x addr val) .x .x addr
     else A64.readMem (A64.writeMem s .x addr val) .x addr) =
      some (evalSymUn (if signed then .sext 64 else .zext 64) .x val) := by
  have hne : ∀ i j : Nat, i < 8 → j < 8 → i ≠ j →
      addr + BitVec.ofNat 64 i ≠ addr + BitVec.ofNat 64 j := fun i j hi hj hij =>
    add_off_ne_small addr i j 8 hi hj (by omega) hij
  have hb0 : (A64.writeMem s .x addr val).mem addr = some ((val.setWidth 32).setWidth 8) := by
    rw [writeMem_mem_eq]; unfold applyMemWrite; dsimp only
    have h0 : ∀ j : Nat, 1 ≤ j → j < 8 → addr ≠ addr + BitVec.ofNat 64 j := fun j h1 h2 => by
      simpa using hne 0 j (by omega) h2 (by omega)
    rw [applyByteAt_other (h0 7 (by omega) (by omega)),
        applyByteAt_other (h0 6 (by omega) (by omega)),
        applyByteAt_other (h0 5 (by omega) (by omega)),
        applyByteAt_other (h0 4 (by omega) (by omega)),
        applyByteAt_other (h0 3 (by omega) (by omega)),
        applyByteAt_other (h0 2 (by omega) (by omega)),
        applyByteAt_other (h0 1 (by omega) (by omega))]
    exact applyByteAt_self _ _ _
  have hb1 : (A64.writeMem s .x addr val).mem (addr + 1#64) = some (((val.setWidth 32) >>> 8).setWidth 8) := by
    rw [writeMem_mem_eq]; unfold applyMemWrite; dsimp only
    repeat rw [applyByteAt_other (hne 1 _ (by omega) (by omega) (by omega))]
    exact applyByteAt_self _ _ _
  have hb2 : (A64.writeMem s .x addr val).mem (addr + 2#64) = some (((val.setWidth 32) >>> 16).setWidth 8) := by
    rw [writeMem_mem_eq]; unfold applyMemWrite; dsimp only
    repeat rw [applyByteAt_other (hne 2 _ (by omega) (by omega) (by omega))]
    exact applyByteAt_self _ _ _
  have hb3 : (A64.writeMem s .x addr val).mem (addr + 3#64) = some (((val.setWidth 32) >>> 24).setWidth 8) := by
    rw [writeMem_mem_eq]; unfold applyMemWrite; dsimp only
    repeat rw [applyByteAt_other (hne 3 _ (by omega) (by omega) (by omega))]
    exact applyByteAt_self _ _ _
  have hb4 : (A64.writeMem s .x addr val).mem (addr + 4#64) = some (((val >>> 32).setWidth 32).setWidth 8) := by
    rw [writeMem_mem_eq]; unfold applyMemWrite; dsimp only
    repeat rw [applyByteAt_other (hne 4 _ (by omega) (by omega) (by omega))]
    exact applyByteAt_self _ _ _
  have hb5 : (A64.writeMem s .x addr val).mem (addr + 4#64 + 1#64) = some ((((val >>> 32).setWidth 32) >>> 8).setWidth 8) := by
    rw [writeMem_mem_eq, BitVec.add_assoc, show (4#64 + 1#64 : BitVec 64) = 5#64 from rfl]
    unfold applyMemWrite; dsimp only
    repeat rw [applyByteAt_other (hne 5 _ (by omega) (by omega) (by omega))]
    exact applyByteAt_self _ _ _
  have hb6 : (A64.writeMem s .x addr val).mem (addr + 4#64 + 2#64) = some ((((val >>> 32).setWidth 32) >>> 16).setWidth 8) := by
    rw [writeMem_mem_eq, BitVec.add_assoc, show (4#64 + 2#64 : BitVec 64) = 6#64 from rfl]
    unfold applyMemWrite; dsimp only
    repeat rw [applyByteAt_other (hne 6 _ (by omega) (by omega) (by omega))]
    exact applyByteAt_self _ _ _
  have hb7 : (A64.writeMem s .x addr val).mem (addr + 4#64 + 3#64) = some ((((val >>> 32).setWidth 32) >>> 24).setWidth 8) := by
    rw [writeMem_mem_eq, BitVec.add_assoc, show (4#64 + 3#64 : BitVec 64) = 7#64 from rfl]
    unfold applyMemWrite; dsimp only
    exact applyByteAt_self _ _ _
  have h64 : (A64.writeMem s .x addr val).readU64 addr = some val := by
    unfold A64.State.readU64 A64.State.readU32
    simp only [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, Bind.bind, Option.bind, Pure.pure]
    change some _ = some _
    congr 1
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
    have hcases : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
        (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64) := by omega
    rcases hcases with h | h | h | h | h | h | h | h
    · simp [show i < 8 by omega, show i < 16 by omega, show i < 24 by omega, show i < 32 by omega]
    · simp [show ¬(i < 8) by omega, show i < 16 by omega, show i < 24 by omega, show i < 32 by omega,
        show i - 8 < 8 by omega, show i - 8 < 32 by omega, show 8 + (i - 8) = i by omega]
    · simp [show ¬(i < 8) by omega, show ¬(i < 16) by omega, show i < 24 by omega, show i < 32 by omega,
        show i - 16 < 8 by omega, show i - 16 < 32 by omega, show 16 + (i - 16) = i by omega,
        show ¬(i - 8 < 8) by omega]
    · simp [show ¬(i < 8) by omega, show ¬(i < 16) by omega, show ¬(i < 24) by omega, show i < 32 by omega,
        show i - 24 < 8 by omega, show i - 24 < 32 by omega, show 24 + (i - 24) = i by omega,
        show ¬(i - 16 < 8) by omega, show ¬(i - 8 < 8) by omega]
    · simp [show ¬(i < 32) by omega, show i - 32 < 8 by omega, show i - 32 < 16 by omega,
        show i - 32 < 24 by omega, show i - 32 < 32 by omega, show i - 32 < 64 by omega,
        show 32 + (i - 32) = i by omega]
    · simp [show ¬(i < 32) by omega, show ¬(i - 32 < 8) by omega, show i - 32 < 16 by omega,
        show i - 32 < 24 by omega, show i - 32 < 32 by omega, show i - 32 - 8 < 8 by omega,
        show i - 32 - 8 < 32 by omega, show 8 + (i - 32 - 8) = i - 32 by omega, show i - 32 < 64 by omega,
        show 32 + (i - 32) = i by omega]
    · simp [show ¬(i < 32) by omega, show ¬(i - 32 < 8) by omega, show ¬(i - 32 < 16) by omega,
        show i - 32 < 24 by omega, show i - 32 < 32 by omega, show i - 32 - 16 < 8 by omega,
        show i - 32 - 16 < 32 by omega, show ¬(i - 32 - 8 < 8) by omega,
        show 16 + (i - 32 - 16) = i - 32 by omega, show i - 32 < 64 by omega,
        show 32 + (i - 32) = i by omega]
    · simp [show ¬(i < 32) by omega, show ¬(i - 32 < 8) by omega, show ¬(i - 32 < 16) by omega,
        show ¬(i - 32 < 24) by omega, show i - 32 < 32 by omega, show i - 32 - 24 < 8 by omega,
        show i - 32 - 24 < 32 by omega, show ¬(i - 32 - 16 < 8) by omega, show ¬(i - 32 - 8 < 8) by omega,
        show 24 + (i - 32 - 24) = i - 32 by omega, show i - 32 < 64 by omega,
        show 32 + (i - 32) = i by omega]
  cases signed <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, A64.readMem, A64.readMemSigned,
      h64, evalSymUn, zextBv, sextBv, A64.State.maskWidth]
  all_goals simp

theorem readMem_writeMem_same (s : A64.State) (mw : A64.MemWidth) (addr val : BitVec 64)
    (signed : Bool) (wd : A64.Width) (hwd : mw = .x → wd = .x) :
    (if signed then A64.readMemSigned (A64.writeMem s mw addr val) mw wd addr
     else A64.readMem (A64.writeMem s mw addr val) mw addr) =
      some (evalSymUn (if signed then .sext (mw.bytes * 8) else .zext (mw.bytes * 8)) wd val) := by
  cases mw with
  | b => exact readMem_writeMem_same_b s addr val signed wd
  | h => exact readMem_writeMem_same_h s addr val signed wd
  | w => exact readMem_writeMem_same_w s addr val signed wd
  | x =>
    have := hwd rfl
    subst this
    exact readMem_writeMem_same_x s addr val signed

theorem readMem_eq_of_bytes_eq (s1 s2 : A64.State) (mw : A64.MemWidth) (addr : BitVec 64)
    (signed : Bool) (wd : A64.Width)
    (h : ∀ j : Nat, j < mw.bytes → s1.mem (addr + BitVec.ofNat 64 j) = s2.mem (addr + BitVec.ofNat 64 j)) :
    (if signed then A64.readMemSigned s1 mw wd addr else A64.readMem s1 mw addr) =
      (if signed then A64.readMemSigned s2 mw wd addr else A64.readMem s2 mw addr) := by
  cases mw with
  | b =>
    have h0 : s1.mem addr = s2.mem addr := by simpa using h 0 (by decide)
    cases signed <;> simp [A64.readMem, A64.readMemSigned, A64.State.readU8, h0]
  | h =>
    have h0 : s1.mem addr = s2.mem addr := by simpa using h 0 (by decide)
    have h1 : s1.mem (addr + 1#64) = s2.mem (addr + 1#64) := h 1 (by decide)
    cases signed <;> simp [A64.readMem, A64.readMemSigned, A64.State.readU16, h0, h1]
  | w =>
    have h0 : s1.mem addr = s2.mem addr := by simpa using h 0 (by decide)
    have h1 : s1.mem (addr + 1#64) = s2.mem (addr + 1#64) := h 1 (by decide)
    have h2 : s1.mem (addr + 2#64) = s2.mem (addr + 2#64) := h 2 (by decide)
    have h3 : s1.mem (addr + 3#64) = s2.mem (addr + 3#64) := h 3 (by decide)
    cases signed <;> simp [A64.readMem, A64.readMemSigned, A64.State.readU32, h0, h1, h2, h3]
  | x =>
    have h0 : s1.mem addr = s2.mem addr := by simpa using h 0 (by decide)
    have h1 : s1.mem (addr + 1#64) = s2.mem (addr + 1#64) := h 1 (by decide)
    have h2 : s1.mem (addr + 2#64) = s2.mem (addr + 2#64) := h 2 (by decide)
    have h3 : s1.mem (addr + 3#64) = s2.mem (addr + 3#64) := h 3 (by decide)
    have h4 : s1.mem (addr + 4#64) = s2.mem (addr + 4#64) := h 4 (by decide)
    have h5 : s1.mem (addr + 4#64 + 1#64) = s2.mem (addr + 4#64 + 1#64) := by
      rw [BitVec.add_assoc, show (4#64 + 1#64 : BitVec 64) = 5#64 from rfl]; exact h 5 (by decide)
    have h6 : s1.mem (addr + 4#64 + 2#64) = s2.mem (addr + 4#64 + 2#64) := by
      rw [BitVec.add_assoc, show (4#64 + 2#64 : BitVec 64) = 6#64 from rfl]; exact h 6 (by decide)
    have h7 : s1.mem (addr + 4#64 + 3#64) = s2.mem (addr + 4#64 + 3#64) := by
      rw [BitVec.add_assoc, show (4#64 + 3#64 : BitVec 64) = 7#64 from rfl]; exact h 7 (by decide)
    cases signed <;> simp [A64.readMem, A64.readMemSigned, A64.State.readU64, A64.State.readU32,
      h0, h1, h2, h3, h4, h5, h6, h7]

def FrameWritesRel (fm : FrameMode) (L : Layout) (spVarId fpVarId : Nat)
    (ρ : SymEnv) (writes : List SymWrite) (a : A64.State) : Prop :=
  ∀ (addr : SymExpr) (ra : Int) (mw : A64.MemWidth) (signed : Bool) (wd : A64.Width) (e : SymExpr),
    (mw = .x → wd = .x) →
    frameAddrRel fm spVarId fpVarId addr = some ra →
    -((16 + L.frameMode.locals : Nat) : Int) ≤ ra →
    ra + (mw.bytes : Int) ≤ -16 →
    L.localsSpan.contains (evalSymExpr ρ addr) mw.bytes = true →
    lookupFrameLoad fm spVarId fpVarId writes addr mw signed wd = some e →
    let aAddr := evalSymExpr ρ addr
    (if signed then A64.readMemSigned a mw wd aAddr else A64.readMem a mw aAddr) = some (evalSymExpr ρ e)

theorem FrameWritesRel.empty {fm : FrameMode} {L : Layout} {spVarId fpVarId : Nat}
    {ρ : SymEnv} {a : A64.State} :
    FrameWritesRel fm L spVarId fpVarId ρ [] a := by
  intro addr ra mw signed wd e _ hrel _ _ _ hlook
  unfold lookupFrameLoad at hlook
  rw [hrel] at hlook
  simp [lookupFrameLoad.go] at hlook

theorem FrameWritesRel.cons_frame {fm : FrameMode} {locals spVarId fpVarId : Nat}
    {L : Layout} {c : Code} {ρ : SymEnv} {ws : List SymWrite} {w : SymWrite}
    {rw : Int} {a : A64.State}
    (hfm : fm = .leafFrame locals)
    (hLfm : L.frameMode = fm)
    (hLOk : L.Ok c)
    (hsp : ρ.vars spVarId = L.entrySp)
    (hfp : ρ.vars fpVarId = L.savedFpAddr)
    (hwsp : w.space = .frame)
    (hwrel : frameAddrRel fm spVarId fpVarId w.addr = some rw)
    (hwlo : -((16 + locals : Nat) : Int) ≤ rw)
    (hwhi : rw + (w.mw.bytes : Int) ≤ -16)
    (hprev : FrameWritesRel fm L spVarId fpVarId ρ ws a) :
    FrameWritesRel fm L spVarId fpVarId ρ (w :: ws)
      (A64.writeMem a w.mw (evalSymExpr ρ w.addr) (evalSymExpr ρ w.val)) := by
  intro addr ra mw signed wd e hwd hrel hlo hhi hcont hlook
  rw [hLfm, hfm] at hlo
  unfold lookupFrameLoad at hlook
  rw [hrel] at hlook
  dsimp only at hlook
  unfold lookupFrameLoad.go at hlook
  simp only [hwsp, bne_self_eq_false, Bool.false_eq_true, ite_false, hwrel] at hlook
  by_cases hsame : (ra == rw && mw == w.mw) = true
  · rw [ite_eq_left hsame] at hlook
    simp only [Bool.and_eq_true, beq_iff_eq] at hsame
    obtain ⟨rfl, rfl⟩ := hsame
    simp only [Option.some.injEq] at hlook
    subst hlook
    have haeq : evalSymExpr ρ addr = evalSymExpr ρ w.addr := by
      rw [frameAddrRel_eval hfm hLfm hLOk hsp hfp hrel, frameAddrRel_eval hfm hLfm hLOk hsp hfp hwrel]
    dsimp only
    rw [haeq, eval_simpConst]
    exact readMem_writeMem_same a w.mw (evalSymExpr ρ w.addr) (evalSymExpr ρ w.val) signed wd hwd
  · rw [ite_eq_right hsame] at hlook
    by_cases hdisj : (ra + (mw.bytes : Int) ≤ rw || rw + (w.mw.bytes : Int) ≤ ra) = true
    · rw [ite_eq_left hdisj] at hlook
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hdisj
      have hlook' : lookupFrameLoad fm spVarId fpVarId ws addr mw signed wd = some e := by
        unfold lookupFrameLoad; rw [hrel]; exact hlook
      have hm := hLOk.2.2.2.2.2.2.2.2.2.2
      rw [hLfm, hfm] at hm
      have h16 := hm.2.2.2.2
      have hspLt := L.entrySp.isLt
      have hno : ∀ j : Nat, j < mw.bytes → ∀ k : Nat, k < w.mw.bytes →
          evalSymExpr ρ addr + BitVec.ofNat 64 j ≠ evalSymExpr ρ w.addr + BitVec.ofNat 64 k := by
        intro j hj k hk heq
        have htn := congrArg BitVec.toNat heq
        have h1 := frameAddrRel_eval_entrySp_int hfm hLfm hLOk hsp hfp hrel hlo (by omega)
        have h2 := frameAddrRel_eval_entrySp_int hfm hLfm hLOk hsp hfp hwrel hwlo (by omega)
        rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at htn
        omega
      dsimp only
      rw [readMem_eq_of_bytes_eq _ a mw (evalSymExpr ρ addr) signed wd (fun j hj => by
        rw [writeMem_mem_eq]
        exact writeMem_mem_other a.mem w.mw (evalSymExpr ρ w.addr) (evalSymExpr ρ w.val) _ (hno j hj))]
      exact hprev addr ra mw signed wd e hwd hrel (by rw [hLfm, hfm]; exact hlo) hhi hcont hlook'
    · rw [ite_eq_right hdisj] at hlook; cases hlook

theorem FrameWritesRel.cons_irMem {fm : FrameMode} {spVarId fpVarId : Nat}
    {L : Layout} {ρ : SymEnv} {ws : List SymWrite} {w : SymWrite} {a a' : A64.State}
    (hwsp : w.space = .irMem)
    (hmem_frame : ∀ addr : BitVec 64, L.localsSpan.contains addr 1 = true → a'.mem addr = a.mem addr)
    (hprev : FrameWritesRel fm L spVarId fpVarId ρ ws a) :
    FrameWritesRel fm L spVarId fpVarId ρ (w :: ws) a' := by
  intro addr ra mw signed wd e hwd hrel hlo hhi hcont hlook
  have hlook' : lookupFrameLoad fm spVarId fpVarId ws addr mw signed wd = some e := by
    unfold lookupFrameLoad at hlook ⊢
    rw [hrel] at hlook ⊢
    dsimp only at hlook ⊢
    unfold lookupFrameLoad.go at hlook
    simp [hwsp] at hlook
    exact hlook
  have hbytes : ∀ j : Nat, j < mw.bytes →
      a'.mem (evalSymExpr ρ addr + BitVec.ofNat 64 j) = a.mem (evalSymExpr ρ addr + BitVec.ofNat 64 j) := by
    intro j hj
    apply hmem_frame
    unfold Span.contains at hcont ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcont ⊢
    have hadd : (evalSymExpr ρ addr + BitVec.ofNat 64 j).toNat = (evalSymExpr ρ addr).toNat + j := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hadd]
    omega
  dsimp only
  rw [readMem_eq_of_bytes_eq a' a mw (evalSymExpr ρ addr) signed wd hbytes]
  exact hprev addr ra mw signed wd e hwd hrel hlo hhi hcont hlook'

theorem FrameWritesRel.mono_mem {fm : FrameMode} {spVarId fpVarId : Nat}
    {L : Layout} {ρ : SymEnv} {ws : List SymWrite} {a a' : A64.State}
    (hmem_frame : ∀ addr : BitVec 64, L.localsSpan.contains addr 1 = true → a'.mem addr = a.mem addr)
    (hprev : FrameWritesRel fm L spVarId fpVarId ρ ws a) :
    FrameWritesRel fm L spVarId fpVarId ρ ws a' := by
  intro addr ra mw signed wd e hwd hrel hlo hhi hcont hlook
  have hbytes : ∀ j : Nat, j < mw.bytes →
      a'.mem (evalSymExpr ρ addr + BitVec.ofNat 64 j) = a.mem (evalSymExpr ρ addr + BitVec.ofNat 64 j) := by
    intro j hj
    apply hmem_frame
    unfold Span.contains at hcont ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcont ⊢
    have hadd : (evalSymExpr ρ addr + BitVec.ofNat 64 j).toNat = (evalSymExpr ρ addr).toNat + j := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hadd]
    omega
  dsimp only
  rw [readMem_eq_of_bytes_eq a' a mw (evalSymExpr ρ addr) signed wd hbytes]
  exact hprev addr ra mw signed wd e hwd hrel hlo hhi hcont hlook

theorem readSlot_eq_readMem (a : A64.State) (addr : BitVec 64) (sz : Nat) (mw : A64.MemWidth)
    (hmw : mwOfSize sz = some mw) :
    readSlot a addr sz = A64.readMem a mw addr := by
  match sz, hmw with
  | 1, rfl => rfl
  | 2, rfl => rfl
  | 4, rfl => rfl
  | 8, rfl => rfl

theorem writeMem_preserves_other_frame {L : Layout} {a : A64.State} {mw : A64.MemWidth}
    {addr val : BitVec 64}
    (hdisj : ∀ j : Nat, j < mw.bytes → L.localsSpan.contains (addr + BitVec.ofNat 64 j) 1 = false) :
    ∀ x : BitVec 64, L.localsSpan.contains x 1 = true →
      (A64.writeMem a mw addr val).mem x = a.mem x := by
  intro x hx
  rw [writeMem_mem_eq]
  apply writeMem_mem_other
  intro j hj heq
  rw [heq] at hx
  rw [hdisj j hj] at hx
  cases hx

theorem readMemFromFn_eq_readMem (a : A64.State) (mem : BitVec 64 → Option (BitVec 8))
    (mw : A64.MemWidth) (signed : Bool) (wd : A64.Width) (addr : BitVec 64)
    (h : ∀ j : Nat, j < mw.bytes → a.mem (addr + BitVec.ofNat 64 j) = mem (addr + BitVec.ofNat 64 j)) :
    readMemFromFn mem mw signed wd addr =
      (if signed then A64.readMemSigned a mw wd addr else A64.readMem a mw addr) := by
  cases mw with
  | b =>
    have h0 : a.mem addr = mem addr := by simpa using h 0 (by decide)
    cases signed <;> simp [readMemFromFn, A64.readMem, A64.readMemSigned, A64.State.readU8, h0]
  | h =>
    have h0 : a.mem addr = mem addr := by simpa using h 0 (by decide)
    have h1 : a.mem (addr + 1#64) = mem (addr + 1#64) := h 1 (by decide)
    cases signed <;> simp [readMemFromFn, A64.readMem, A64.readMemSigned, A64.State.readU16, h0, h1]
  | w =>
    have h0 : a.mem addr = mem addr := by simpa using h 0 (by decide)
    have h1 : a.mem (addr + 1#64) = mem (addr + 1#64) := h 1 (by decide)
    have h2 : a.mem (addr + 2#64) = mem (addr + 2#64) := h 2 (by decide)
    have h3 : a.mem (addr + 3#64) = mem (addr + 3#64) := h 3 (by decide)
    cases signed <;> simp [readMemFromFn, A64.readMem, A64.readMemSigned, A64.State.readU32, h0, h1, h2, h3]
  | x =>
    have h0 : a.mem addr = mem addr := by simpa using h 0 (by decide)
    have h1 : a.mem (addr + 1#64) = mem (addr + 1#64) := h 1 (by decide)
    have h2 : a.mem (addr + 2#64) = mem (addr + 2#64) := h 2 (by decide)
    have h3 : a.mem (addr + 3#64) = mem (addr + 3#64) := h 3 (by decide)
    have h4 : a.mem (addr + 4#64) = mem (addr + 4#64) := h 4 (by decide)
    have h5 : a.mem (addr + 4#64 + 1#64) = mem (addr + 4#64 + 1#64) := by
      rw [BitVec.add_assoc, show (4#64 + 1#64 : BitVec 64) = 5#64 from rfl]; exact h 5 (by decide)
    have h6 : a.mem (addr + 4#64 + 2#64) = mem (addr + 4#64 + 2#64) := by
      rw [BitVec.add_assoc, show (4#64 + 2#64 : BitVec 64) = 6#64 from rfl]; exact h 6 (by decide)
    have h7 : a.mem (addr + 4#64 + 3#64) = mem (addr + 4#64 + 3#64) := by
      rw [BitVec.add_assoc, show (4#64 + 3#64 : BitVec 64) = 7#64 from rfl]; exact h 7 (by decide)
    cases signed <;> simp [readMemFromFn, A64.readMem, A64.readMemSigned, A64.State.readU64, A64.State.readU32,
      h0, h1, h2, h3, h4, h5, h6, h7]

end A64Leaf