import A64Stave.RefineWords
import A64Run.Bytes

set_option autoImplicit false

namespace A64Stave

open A64 A64Run

theorem st64_wr (size : Nat) (m : Mem) (o v : BitVec 64) : st64 size m o v = if o.toNat + 8 ≤ size then some (wr m o 8 v) else none := by
  by_cases h : o.toNat + 8 ≤ size
  · rw [ite_eq_left h]
    have h1 : stW size m o .x v = some (State.writeU64 { State.empty with mem := m } o v).mem := ite_eq_left h
    rw [show st64 size m o v = stW size m o .x v from rfl, h1, (st_wr .x size m _ o v h1).2]
    rfl
  · rw [ite_eq_right h]; exact ite_eq_right h

theorem st32_wr (size : Nat) (m : Mem) (o : BitVec 64) (v : BitVec 32) : st32 size m o v = if o.toNat + 4 ≤ size then some (wr m o 4 (v.setWidth 64)) else none := by
  by_cases h : o.toNat + 4 ≤ size
  · rw [ite_eq_left h]
    have h1 : stW size m o .w v = some (State.writeU32 { State.empty with mem := m } o v).mem := ite_eq_left h
    rw [show st32 size m o v = stW size m o .w v from rfl, h1, (st_wr .w size m _ o v h1).2]
    rfl
  · rw [ite_eq_right h]; exact ite_eq_right h

theorem wr_at (m : Mem) (a : BitVec 64) (n : Nat) (v : BitVec 64) (i : Nat) (h : i < n) (hn : n ≤ 8) : wr m a n v (a + BitVec.ofNat 64 i) = some (byteOf v i) := by
  unfold wr
  rw [sub_self_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ite_eq_left h]

theorem ld64_wr (m : Mem) (o v : BitVec 64) : ld64 (wr m o 8 v) o = some v :=
  read64 { State.empty with mem := wr m o 8 v } o v fun i hi => wr_at m o 8 v i hi (Nat.le_refl _)

theorem ld32_wr (m : Mem) (o v : BitVec 64) : ld32 (wr m o 4 v) o = some (v.setWidth 32) :=
  read32 { State.empty with mem := wr m o 4 v } o v fun i hi => wr_at m o 4 v i hi (by decide)

theorem ld32_wr_low (m : Mem) (o v : BitVec 64) : ld32 (wr m o 8 v) o = some (v.setWidth 32) :=
  read32 { State.empty with mem := wr m o 8 v } o v fun i hi => wr_at m o 8 v i (by omega) (Nat.le_refl _)

def far (o : BitVec 64) (k : Nat) (a : BitVec 64) (n : Nat) : Bool := Nat.ble n (o - a).toNat && Nat.ble ((o - a).toNat + k) (2 ^ 64)

simproc_decl farOf (far _ _ _ _) := Ir.Code.closedValue

theorem wr_far {m : Mem} {o a v : BitVec 64} {k n i : Nat} (h : far o k a n = true) (hi : i < k) : wr m a n v (o + BitVec.ofNat 64 i) = m (o + BitVec.ofNat 64 i) := by
  unfold far at h
  rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h
  unfold wr
  refine ite_eq_right ?_
  rw [show o + BitVec.ofNat 64 i - a = (o - a) + BitVec.ofNat 64 i by rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 i)],
    BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem ld32_same {m m' : Mem} {o : BitVec 64} (h : ∀ i, i < 4 → m' (o + BitVec.ofNat 64 i) = m (o + BitVec.ofNat 64 i)) : ld32 m' o = ld32 m o := by
  have h0 := h 0 (by decide)
  rw [show o + BitVec.ofNat 64 0 = o by simp] at h0
  unfold ld32 State.readU32
  simp only [h0, h 1 (by decide), h 2 (by decide), h 3 (by decide)]

theorem ld64_same {m m' : Mem} {o : BitVec 64} (h : ∀ i, i < 8 → m' (o + BitVec.ofNat 64 i) = m (o + BitVec.ofNat 64 i)) : ld64 m' o = ld64 m o := by
  have h1 : ld32 m' o = ld32 m o := ld32_same fun i hi => h i (by omega)
  have h2 : ld32 m' (o + 4#64) = ld32 m (o + 4#64) := ld32_same fun i hi => by
    rw [show o + 4#64 + BitVec.ofNat 64 i = o + BitVec.ofNat 64 (4 + i) from add_off o 4 i]
    exact h (4 + i) (by omega)
  unfold ld64 State.readU64
  unfold ld32 at h1 h2
  simp only [h1, h2]

theorem ld64_far (m : Mem) (o a v : BitVec 64) (n : Nat) (h : far o 8 a n = true) : ld64 (wr m a n v) o = ld64 m o := ld64_same fun _ hi => wr_far h hi
theorem ld32_far (m : Mem) (o a v : BitVec 64) (n : Nat) (h : far o 4 a n = true) : ld32 (wr m a n v) o = ld32 m o := ld32_same fun _ hi => wr_far h hi

macro "words_mem" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| words_norm [st64_wr, st32_wr, ld64_wr, ld32_wr, ld32_wr_low, ld64_far, ld32_far, ↓farOf, Option.bind_eq_bind, Option.bind_some, BitVec.reduceToNat, BitVec.reduceMul, $ts,*])

end A64Stave
