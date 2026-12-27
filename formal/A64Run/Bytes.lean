import A64Run.SignSound

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

def byteOf (v : BitVec 64) (i : Nat) : BitVec 8 := (v >>> (8 * i)).setWidth 8

def wr (m : Mem) (a : BitVec 64) (n : Nat) (v : BitVec 64) : Mem :=
  fun x => if (x - a).toNat < n then some (byteOf v (x - a).toNat) else m x

theorem ofNat_add64 (a b : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat]

theorem add_off (a : BitVec 64) (i j : Nat) : a + BitVec.ofNat 64 i + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (i + j) := by
  rw [BitVec.add_assoc, ofNat_add64]

theorem sub_self_add (a b : BitVec 64) : a + b - a = b := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

theorem add_of_sub (x a : BitVec 64) : x = a + BitVec.ofNat 64 (x - a).toNat := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

theorem getLsbD_byteOf (v : BitVec 64) (i j : Nat) (h : j < 8) : (byteOf v i).getLsbD j = v.getLsbD (8 * i + j) := by
  simp [byteOf, h]

theorem byte_lo (v : BitVec 64) (i : Nat) (h : i < 4) : ((v.setWidth 32) >>> (8 * i)).setWidth 8 = byteOf v i := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have : 8 * i + j < 32 := by omega
  rw [getLsbD_byteOf v i j hj]
  simp [hj, this]

theorem byte_hi (v : BitVec 64) (i : Nat) (h : i < 4) :
    (((v >>> 32).setWidth 32) >>> (8 * i)).setWidth 8 = byteOf v (4 + i) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have : 8 * i + j < 32 := by omega
  rw [getLsbD_byteOf v _ j hj]
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hj, this, decide_true, Bool.true_and]
  congr 1
  omega

theorem writeMem_wr (s : State) (mw : MemWidth) (hw : mw = .w ∨ mw = .x) (a v : BitVec 64) :
    (writeMem s mw a v).mem = wr s.mem a mw.bytes v := by
  rw [A64Leaf.writeMem_mem_eq]
  funext x
  unfold wr
  split
  · rename_i h
    have hx := add_of_sub x a
    generalize (x - a).toNat = d at h hx
    subst hx
    have e0 : v.setWidth 32 = (v.setWidth 32) >>> (8 * 0) := by simp
    have e4 : (v >>> 32).setWidth 32 = ((v >>> 32).setWidth 32) >>> (8 * 0) := by simp
    have l0 : (v.setWidth 32).setWidth 8 = byteOf v 0 := by rw [e0]; exact byte_lo v 0 (by decide)
    have l4 : ((v >>> 32).setWidth 32).setWidth 8 = byteOf v 4 := by rw [e4]; exact byte_hi v 0 (by decide)
    have z : a = a + 0#64 := by simp
    rcases hw with rfl | rfl
    · simp only [A64Leaf.applyMemWrite, A64Leaf.applyByteAt]
      have h : d < 4 := h
      rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 by omega) with rfl | rfl | rfl | rfl
      · simpa using l0
      · simpa using byte_lo v 1 (by decide)
      · simpa using byte_lo v 2 (by decide)
      · simpa using byte_lo v 3 (by decide)
    · simp only [A64Leaf.applyMemWrite, A64Leaf.applyByteAt]
      have h : d < 8 := h
      rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa using l0
      · simpa using byte_lo v 1 (by decide)
      · simpa using byte_lo v 2 (by decide)
      · simpa using byte_lo v 3 (by decide)
      · simpa using l4
      · simpa using byte_hi v 1 (by decide)
      · simpa using byte_hi v 2 (by decide)
      · simpa using byte_hi v 3 (by decide)
  · rename_i h
    apply A64Leaf.writeMem_mem_other
    intro i hi hx
    subst hx
    rw [sub_self_add, BitVec.toNat_ofNat] at h
    have : mw.bytes ≤ 8 := by cases mw <;> decide
    omega

theorem writeMem_rest (s : State) (mw : MemWidth) (a v : BitVec 64) :
    (writeMem s mw a v).pc = s.pc ∧ (writeMem s mw a v).sp = s.sp ∧ (writeMem s mw a v).nzcv = s.nzcv ∧
      ∀ r, gpr (writeMem s mw a v) r = gpr s r := by
  refine ⟨A64Leaf.writeMem_preserves_pc _ _ _ _, A64Leaf.writeMem_preserves_sp _ _ _ _,
    A64Leaf.writeMem_preserves_nzcv _ _ _ _, fun r => ?_⟩
  unfold gpr
  rw [A64Leaf.writeMem_preserves_gprs]

private theorem glue32 (v : BitVec 64) :
    ((byteOf v 3).setWidth 32 <<< 24) ||| ((byteOf v 2).setWidth 32 <<< 16) ||| ((byteOf v 1).setWidth 32 <<< 8) |||
      (byteOf v 0).setWidth 32 = v.setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have big (k j : Nat) (h : 8 ≤ j) : (byteOf v k).getLsbD j = false := BitVec.getLsbD_of_ge _ _ h
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  rcases (show i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) by omega) with h | h | h | h
  · rw [getLsbD_byteOf v 0 i h]
    simp [show i < 16 by omega, show i < 24 by omega, h]
  · rw [big 0 i h.1, getLsbD_byteOf v 1 (i - 8) (by omega), show 8 * 1 + (i - 8) = i by omega]
    simp [show ¬ i < 8 by omega, show i < 24 by omega, show i < 16 by omega, show i - 8 < 32 by omega]
  · rw [big 0 i (by omega), big 1 (i - 8) (by omega), getLsbD_byteOf v 2 (i - 16) (by omega),
      show 8 * 2 + (i - 16) = i by omega]
    simp [show i < 24 by omega, show ¬ i < 16 by omega, show i - 16 < 32 by omega]
  · rw [big 0 i (by omega), big 1 (i - 8) (by omega), big 2 (i - 16) (by omega), getLsbD_byteOf v 3 (i - 24) (by omega),
      show 8 * 3 + (i - 24) = i by omega]
    simp [show ¬ i < 24 by omega, show i - 24 < 32 by omega]

private theorem glue64 (v : BitVec 64) :
    (((v >>> 32).setWidth 32).setWidth 64 <<< 32) ||| (v.setWidth 32).setWidth 64 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi,
    decide_true, Bool.true_and]
  by_cases h : i < 32
  · simp [h]
  · simp [h, show i - 32 < 64 by omega, show i - 32 < 32 by omega, show 32 + (i - 32) = i by omega]

theorem read32 (s : State) (a v : BitVec 64) (h : ∀ i, i < 4 → s.mem (a + BitVec.ofNat 64 i) = some (byteOf v i)) :
    s.readU32 a = some (v.setWidth 32) := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  rw [show a + BitVec.ofNat 64 0 = a by simp] at h0
  unfold State.readU32
  rw [h0]
  simp only [h1, h2, h3, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  rw [glue32]

theorem read64 (s : State) (a v : BitVec 64) (h : ∀ i, i < 8 → s.mem (a + BitVec.ofNat 64 i) = some (byteOf v i)) :
    s.readU64 a = some v := by
  have h0 := read32 s a v (fun i hi => h i (by omega))
  have h1 := read32 s (a + 4#64) (v >>> 32) (fun i hi => by
    rw [show a + 4#64 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (4 + i) from add_off a 4 i, h (4 + i) (by omega)]
    congr 1
    rw [← byte_hi v i hi, ← byte_lo (v >>> 32) i hi])
  unfold State.readU64
  rw [h0, h1]
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  rw [glue64]

theorem ld32_shift (m : Mem) (s : State) (d o : BitVec 64) (v : BitVec 32) (h : ld32 m o = some v)
    (hm : ∀ x b, m x = some b → s.mem (d + x) = some b) : s.readU32 (d + o) = some v := by
  unfold ld32 State.readU32 at h
  unfold State.readU32
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨b0, h0, b1, h1, b2, h2, b3, h3, h⟩ := h
  rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, hm _ _ h0, hm _ _ h1, hm _ _ h2, hm _ _ h3]
  exact h

theorem ld64_shift (m : Mem) (s : State) (d o : BitVec 64) (v : BitVec 64) (h : ld64 m o = some v)
    (hm : ∀ x b, m x = some b → s.mem (d + x) = some b) : s.readU64 (d + o) = some v := by
  unfold ld64 State.readU64 at h
  unfold State.readU64
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨b0, h0, b1, h1, h⟩ := h
  rw [BitVec.add_assoc, ld32_shift m s d _ _ h0 hm, ld32_shift m s d _ _ h1 hm]
  exact h

theorem word_loaded {img : Mem} {s : State} {a : BitVec 64} {w : BitVec 32} (h : wordAt img a = some w)
    (hm : ∀ x b, img x = some b → s.mem x = some b) : s.readU32 a = some w := by
  have := ld32_shift img s 0#64 a w h (fun x b hx => by rw [BitVec.zero_add]; exact hm x b hx)
  rwa [BitVec.zero_add] at this

theorem st_wr (w : Width) (size : Nat) (m m' : Mem) (o : BitVec 64) (v : BitVec w.bits) (h : stW size m o w v = some m') :
    o.toNat + bytesOf w ≤ size ∧ m' = wr m o (bytesOf w) (zx w v) := by
  cases w
  · simp only [stW, st32] at h
    split at h
    · rename_i hs
      cases h
      refine ⟨hs, ?_⟩
      have := writeMem_wr { State.empty with mem := m } .w (.inl rfl) o (zx .w v)
      rw [show writeMem { State.empty with mem := m } .w o (zx .w v) =
        State.writeU32 { State.empty with mem := m } o (of64 .w (zx .w v)) from rfl, of64_zx] at this
      exact this
    · cases h
  · simp only [stW, st64] at h
    split at h
    · rename_i hs
      cases h
      exact ⟨hs, writeMem_wr { State.empty with mem := m } .x (.inr rfl) o v⟩
    · cases h

theorem mapped_ok (s : State) (a : BitVec 64) (n : Nat) (h : ∀ i, i < n → (s.mem (a + BitVec.ofNat 64 i)).isSome = true) :
    checkMapped s a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    unfold checkMapped
    rw [Bool.and_eq_true]
    constructor
    · have := h 0 (by omega)
      rwa [show a + BitVec.ofNat 64 0 = a by simp] at this
    · apply ih
      intro i hi
      have := h (1 + i) (by omega)
      rwa [← add_off a 1 i] at this

theorem isSome_wr (m : Mem) (a : BitVec 64) (n : Nat) (v x : BitVec 64) (h : (m x).isSome = true) :
    (wr m a n v x).isSome = true := by
  unfold wr
  split
  · rfl
  · exact h

end A64Run
