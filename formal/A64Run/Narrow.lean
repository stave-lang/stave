import A64Run.Bytes

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

theorem writeMem_all (s : State) (mw : MemWidth) (a v : BitVec 64) : (writeMem s mw a v).mem = wr s.mem a mw.bytes v := by
  cases mw with
  | w => exact writeMem_wr s .w (.inl rfl) a v
  | x => exact writeMem_wr s .x (.inr rfl) a v
  | b =>
    funext x
    show (if x = a then some (v.setWidth 8) else s.mem x) = if (x - a).toNat < 1 then some (byteOf v (x - a).toNat) else s.mem x
    by_cases h : x = a
    · subst h
      simp [byteOf]
    · rw [ite_eq_right h, ite_eq_right]
      intro h1
      apply h
      have := add_of_sub x a
      rw [show (x - a).toNat = 0 by omega] at this
      simpa using this
  | h =>
    have e0 : (v.setWidth 16).setWidth 8 = byteOf v 0 := by
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      rw [getLsbD_byteOf v 0 j hj]
      simp [hj]
    have e1 : ((v.setWidth 16) >>> 8).setWidth 8 = byteOf v 1 := by
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      rw [getLsbD_byteOf v 1 j hj]
      simp [hj, show 8 + j < 16 by omega]
    funext x
    show (if x = a + 1#64 then some (((v.setWidth 16) >>> 8).setWidth 8) else if x = a then some ((v.setWidth 16).setWidth 8) else s.mem x) =
      if (x - a).toNat < 2 then some (byteOf v (x - a).toNat) else s.mem x
    rw [e0, e1]
    by_cases h : x = a + 1#64
    · subst h
      have h2 : (a + 1#64 - a).toNat = 1 := by rw [sub_self_add]; rfl
      rw [ite_eq_left rfl, h2, ite_eq_left (by decide)]
    · rw [ite_eq_right h]
      by_cases h' : x = a
      · subst h'
        simp
      · rw [ite_eq_right h', ite_eq_right]
        intro h1
        have := add_of_sub x a
        rcases (show (x - a).toNat = 0 ∨ (x - a).toNat = 1 by omega) with h3 | h3
        · rw [h3] at this
          exact h' (by simpa using this)
        · rw [h3] at this
          exact h this

theorem ldN_lt {m : Mem} {o : BitVec 64} {h : Bool} {v : BitVec 32} (e : ldN m o h = some v) : v.toNat < 2 ^ (8 * nBytes h) := by
  cases h with
  | false =>
    simp only [ldN, Option.map_eq_some_iff] at e
    obtain ⟨b, _, rfl⟩ := e
    rw [BitVec.toNat_setWidth]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) b.isLt
  | true =>
    simp only [ldN, Option.map_eq_some_iff] at e
    obtain ⟨b, _, rfl⟩ := e
    rw [BitVec.toNat_setWidth]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) b.isLt

def ldM (m : Mem) (o : BitVec 64) : (mw : MemWidth) → Option (BitVec mw.toWidth.bits)
  | .b => ldN m o false
  | .h => ldN m o true
  | .w => ldW m o .w
  | .x => ldW m o .x

def stM (size : Nat) (m : Mem) (o : BitVec 64) : (mw : MemWidth) → BitVec mw.toWidth.bits → Option Mem
  | .b, v => stN size m o false v
  | .h, v => stN size m o true v
  | .w, v => stW size m o .w v
  | .x, v => stW size m o .x v

theorem run_storeAt {rw : Width} (C : Calls) (F : Blocks rw) (mw : MemWidth) (size : Nat) (off v : E) (k : Prog) (n : Nat) (ρ : Env) (m : Mem) :
    (storeAt mw size off v k).run C F n ρ m = (stM size m (off.ev ρ .x) mw (v.ev ρ mw.toWidth)).bind fun m' => k.run C F n ρ m' := by
  cases mw <;> rfl

theorem run_loadAt {rw : Width} (C : Calls) (F : Blocks rw) (mw : MemWidth) (off : E) (k : Prog) (n : Nat) (ρ : Env) (m : Mem) :
    (loadAt mw off k).run C F n ρ m = (ldM m (off.ev ρ .x) mw).bind fun v => k.run C F (n + 1) (ρ.set n (Val.mk mw.toWidth v)) m := by
  cases mw <;> rfl

theorem mwb_pos (mw : MemWidth) : 0 < mw.bytes ∧ mw.bytes ≤ bytesOf mw.toWidth := by cases mw <;> decide

theorem mwb_le (mw : MemWidth) : mw.bytes ≤ 8 := by cases mw <;> decide

theorem low_w (v : BitVec 32) (n : Nat) (h : n ≤ 32) : (zx .w v).setWidth n = v.setWidth n :=
  BitVec.setWidth_setWidth_of_le v (by omega)

theorem stN_wr (size : Nat) (m m' : Mem) (o : BitVec 64) (h : Bool) (v : BitVec 32) (hs : stN size m o h v = some m') :
    o.toNat + nBytes h ≤ size ∧ m' = wr m o (nBytes h) (zx .w v) := by
  unfold stN at hs
  split at hs
  · rename_i hle
    cases hs
    refine ⟨hle, ?_⟩
    cases h with
    | false =>
      refine Eq.trans ?_ (writeMem_all { State.empty with mem := m } .b o (zx .w v))
      show _ = (State.writeU8 _ o ((zx .w v).setWidth 8)).mem
      rw [low_w v 8 (by decide)]
    | true =>
      refine Eq.trans ?_ (writeMem_all { State.empty with mem := m } .h o (zx .w v))
      show _ = (State.writeU16 _ o ((zx .w v).setWidth 16)).mem
      rw [low_w v 16 (by decide)]
  · cases hs

theorem stM_wr (mw : MemWidth) (size : Nat) (m m' : Mem) (o : BitVec 64) (v : BitVec mw.toWidth.bits) (h : stM size m o mw v = some m') :
    o.toNat + mw.bytes ≤ size ∧ m' = wr m o mw.bytes (zx mw.toWidth v) := by
  cases mw with
  | b => exact stN_wr size m m' o false v h
  | h => exact stN_wr size m m' o true v h
  | w => exact st_wr .w size m m' o v h
  | x => exact st_wr .x size m m' o v h

theorem zx_up {n : Nat} (b : BitVec n) (hn : n ≤ 32) : zx .w (b.setWidth 32) = b.setWidth 64 := by
  show (b.setWidth 32).setWidth 64 = _
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases h : i < 32
  · simp [h]
  · simp [h, BitVec.getLsbD_of_ge b i (by omega)]

def mwN (h : Bool) : MemWidth := if h then .h else .b

theorem ldN_shift (h : Bool) (m : Mem) (s : State) (d o : BitVec 64) (v : BitVec 32) (hl : ldN m o h = some v)
    (hm : ∀ x b, m x = some b → s.mem (d + x) = some b) : readMem s (mwN h) (d + o) = some (zx .w v) := by
  cases h with
  | false =>
    simp only [ldN, State.readU8, Option.map_eq_some_iff] at hl
    obtain ⟨b, h0, rfl⟩ := hl
    show (s.mem _).map _ = _
    rw [hm _ _ h0]
    exact congrArg some (zx_up b (by decide)).symm
  | true =>
    simp only [ldN, State.readU16, Option.map_eq_some_iff, Option.bind_eq_bind, Option.bind_eq_some_iff] at hl
    obtain ⟨b, ⟨b0, h0, b1, h1, h2⟩, rfl⟩ := hl
    show (State.readU16 _ _).map _ = _
    unfold State.readU16
    rw [BitVec.add_assoc, hm _ _ h0, hm _ _ h1]
    show (some _).map _ = _
    cases h2
    exact congrArg some (zx_up _ (by decide)).symm

theorem ldM_shift (mw : MemWidth) (m : Mem) (s : State) (d o : BitVec 64) (v : BitVec mw.toWidth.bits) (h : ldM m o mw = some v)
    (hm : ∀ x b, m x = some b → s.mem (d + x) = some b) : readMem s mw (d + o) = some (zx mw.toWidth v) := by
  cases mw with
  | b => exact ldN_shift false m s d o v h hm
  | h => exact ldN_shift true m s d o v h hm
  | w =>
    have := ld32_shift m s d o v h hm
    show (s.readU32 _).map _ = _
    rw [this]
    rfl
  | x => exact ld64_shift m s d o v h hm

theorem read16 (s : State) (a v : BitVec 64) (h : ∀ i, i < 2 → s.mem (a + BitVec.ofNat 64 i) = some (byteOf v i)) :
    s.readU16 a = some (v.setWidth 16) := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  rw [show a + BitVec.ofNat 64 0 = a by simp] at h0
  unfold State.readU16
  rw [h0]
  simp only [h1, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have big (k j : Nat) (h : 8 ≤ j) : (byteOf v k).getLsbD j = false := BitVec.getLsbD_of_ge _ _ h
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases h : i < 8
  · rw [getLsbD_byteOf v 0 i h]
    simp [h]
  · rw [big 0 i (by omega), getLsbD_byteOf v 1 (i - 8) (by omega), show 8 * 1 + (i - 8) = i by omega]
    simp [h, show i - 8 < 16 by omega]

def lowN (n : Nat) (v : BitVec 64) : BitVec 64 := (v.setWidth (8 * n)).setWidth 64

theorem readMem_low (s : State) (mw : MemWidth) (a v : BitVec 64) (h : ∀ i, i < mw.bytes → s.mem (a + BitVec.ofNat 64 i) = some (byteOf v i)) :
    readMem s mw a = some (lowN mw.bytes v) := by
  cases mw with
  | b =>
    have h0 := h 0 (by decide)
    rw [show a + BitVec.ofNat 64 0 = a by simp] at h0
    show (s.mem a).map _ = _
    rw [h0]
    rfl
  | h =>
    show (s.readU16 a).map _ = _
    rw [read16 s a v h]
    rfl
  | w =>
    show (s.readU32 a).map _ = _
    rw [read32 s a v h]
    rfl
  | x =>
    show s.readU64 a = _
    rw [read64 s a v h]
    show some v = some ((v.setWidth 64).setWidth 64)
    rw [BitVec.setWidth_eq, BitVec.setWidth_eq]

theorem byteOf_shr (v : BitVec 64) (d i : Nat) : byteOf (v >>> (8 * d)) i = byteOf v (d + i) := by
  unfold byteOf
  rw [← BitVec.shiftRight_add, Nat.mul_add]

theorem lowN_and (v : BitVec 64) (n : Nat) : lowN n v = v &&& BitVec.ofNat 64 (2 ^ (8 * n) - 1) := by
  unfold lowN
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one]
  exact Bool.and_comm _ _

theorem lowN_and32 (v : BitVec 64) (x : BitVec 32) (h : v.setWidth 32 = x) (d n : Nat) (hn : d + n ≤ 4) :
    lowN n (v >>> (8 * d)) = ((x >>> (8 * d)) &&& BitVec.ofNat 32 (2 ^ (8 * n) - 1)).setWidth 64 := by
  subst h
  unfold lowN
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and,
    Nat.testBit_two_pow_sub_one]
  by_cases h1 : i < 8 * n
  · simp [h1, show i < 32 by omega, show 8 * d + i < 32 by omega]
  · simp [h1]

theorem lowN_w (v : BitVec 64) : lowN 4 v = zx .w (v.setWidth 32) := rfl

end A64Run
