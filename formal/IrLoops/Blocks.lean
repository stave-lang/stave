import IrLoops.Real
set_option autoImplicit false

namespace Ir.Loops.Blocks

abbrev Place := BitVec 64
abbrev Bytes := Place → BitVec 8

def put (m : Bytes) (a : Place) (n : Nat) (v : Nat → BitVec 8) : Bytes := fun x => if (x - a).toNat < n then v (x - a).toNat else m x

def move (m : Bytes) (to src : Place) (n : Nat) : Bytes := put m to n fun j => m (src + BitVec.ofNat 64 j)

def off (a : Place) (n : Nat) : Place := a + BitVec.ofNat 64 n

def copied (s : Nat) (to src : Place) (m : Bytes) : Nat → Bytes
  | 0 => m
  | k + 1 => move (copied s to src m k) (off to (k * s)) (off src (k * s)) s

def filled (s : Nat) (to : Place) (e : Nat → BitVec 8) (m : Bytes) : Nat → Bytes
  | 0 => m
  | k + 1 => put (filled s to e m k) (off to (k * s)) s e

def splat (s : Nat) (e : Nat → BitVec 8) (j : Nat) : BitVec 8 := e (j % s)

theorem gap (x to : Place) (a : Nat) (h : a < 2 ^ 64) :
    (x - off to a).toNat = if a ≤ (x - to).toNat then (x - to).toNat - a else 2 ^ 64 + (x - to).toNat - a := by
  have hx := x.isLt
  have ht := to.isLt
  unfold off
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  split <;> omega

theorem step_back (x to src : Place) : off src (x - to).toNat - to = x - to - (to - src) := by
  unfold off
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  bv_omega

theorem at_off (x to src : Place) (a : Nat) (h : a ≤ (x - to).toNat) :
    off src a + BitVec.ofNat 64 ((x - to).toNat - a) = off src (x - to).toNat := by
  unfold off
  have hx := (x - to).isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem behind (x to src : Place) (a : Nat) (h : (x - to).toNat < (to - src).toNat) (ha : a ≤ (x - to).toNat) :
    ¬ (off src (x - to).toNat - to).toNat < a := by
  rw [step_back, BitVec.toNat_sub]
  have hx := (x - to).isLt
  have hd := (to - src).isLt
  omega

theorem move_more (m : Bytes) (to src : Place) (a s : Nat) (h : a + s ≤ (to - src).toNat) :
    move (move m to src a) (off to a) (off src a) s = move m to src (a + s) := by
  funext x
  have hd := (to - src).isLt
  have hx := (x - to).isLt
  have g := gap x to a (by omega)
  simp only [move, put]
  by_cases h1 : a ≤ (x - to).toNat
  · rw [ite_eq_left h1] at g
    by_cases h2 : (x - to).toNat < a + s
    · rw [ite_eq_left (by omega), ite_eq_left h2, g, at_off x to src a h1, ite_eq_right (behind x to src a (by omega) h1)]
      rfl
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h2]
  · rw [ite_eq_right h1] at g
    rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]

theorem copied_is_move (s : Nat) (to src : Place) (m : Bytes) (k : Nat) (h : k * s ≤ (to - src).toNat) :
    copied s to src m k = move m to src (k * s) := by
  induction k with
  | zero => funext x; simp [copied, move, put]
  | succ k ih =>
    rw [Nat.succ_mul] at h ⊢
    rw [copied, ih (by omega), move_more m to src (k * s) s h]

theorem put_more (m : Bytes) (to : Place) (s a b w : Nat) (e : Nat → BitVec 8) (hs : s ∣ b) (hb : b ≤ a) (ha : a ≤ b + w)
    (h : b + w < 2 ^ 64) : put (put m to a (splat s e)) (off to b) w (splat s e) = put m to (b + w) (splat s e) := by
  funext x
  have hx := (x - to).isLt
  have g := gap x to b (by omega)
  simp only [put]
  by_cases h1 : b ≤ (x - to).toNat
  · rw [ite_eq_left h1] at g
    by_cases h2 : (x - to).toNat < b + w
    · rw [ite_eq_left (by omega), ite_eq_left h2, g]
      obtain ⟨q, rfl⟩ := hs
      unfold splat
      congr 1
      have := Nat.sub_add_cancel h1
      conv => rhs; rw [← this, Nat.add_mul_mod_self_left]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h2]
  · rw [ite_eq_right h1] at g
    rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]

theorem put_splat (m : Bytes) (a : Place) (s : Nat) (e : Nat → BitVec 8) : put m a s e = put m a s (splat s e) := by
  funext x
  simp only [put, splat]
  split
  · rename_i h; rw [Nat.mod_eq_of_lt h]
  · rfl

theorem filled_is_put (s : Nat) (to : Place) (e : Nat → BitVec 8) (m : Bytes) (k : Nat) (h : k * s < 2 ^ 64) :
    filled s to e m k = put m to (k * s) (splat s e) := by
  induction k with
  | zero => funext x; simp [filled, put]
  | succ k ih =>
    rw [Nat.succ_mul] at h ⊢
    rw [filled, ih (by omega), put_splat, put_more m to s (k * s) (k * s) s e ⟨k, Nat.mul_comm k s⟩ (Nat.le_refl _) (by omega) h]

theorem a_block_of_a_copy (s n : Nat) (to src : Place) (m : Bytes) (h : n * s ≤ (to - src).toNat) :
    move m to src (n * s) = copied s to src m n := (copied_is_move s to src m n h).symm

theorem a_block_of_a_fill (s n : Nat) (to : Place) (e : Nat → BitVec 8) (m : Bytes) (h : n * s < 2 ^ 64) :
    put m to (n * s) (splat s e) = filled s to e m n := (filled_is_put s to e m n h).symm

theorem last_block_of_a_fill (s : Nat) (to : Place) (e : Nat → BitVec 8) (m : Bytes) (q n k : Nat) (hq : q ≤ k)
    (h : k * s < 2 ^ 64) (hle : n ≤ k) (hc : k - n ≤ q) :
    put (filled s to e m q) (off to ((k - n) * s)) (n * s) (splat s e) = filled s to e m k := by
  have e1 : (k - n) * s + n * s = k * s := by rw [← Nat.add_mul, Nat.sub_add_cancel hle]
  have l1 : (k - n) * s ≤ q * s := Nat.mul_le_mul_right s hc
  have l2 : q * s ≤ k * s := Nat.mul_le_mul_right s hq
  rw [filled_is_put s to e m q (by omega), put_more m to s (q * s) ((k - n) * s) (n * s) e ⟨k - n, Nat.mul_comm _ _⟩ l1 (by omega) (by omega),
    e1, filled_is_put s to e m k h]

theorem a_block_is_in_range (j k n : Nat) (h : j < k - (n - 1)) (hn : 0 < n) : j + n ≤ k := by omega

theorem apart_copy (s : Nat) (to src : Place) (m : Bytes) (n : Nat) (h : n * s < 2 ^ 64)
    (ha : ∀ i < n * s, n * s ≤ (off src i - to).toNat) : copied s to src m n = move m to src (n * s) := by
  suffices ∀ k ≤ n, copied s to src m k = move m to src (k * s) from this n (Nat.le_refl n)
  intro k
  induction k with
  | zero => intro _; funext x; simp [copied, move, put]
  | succ k ih =>
    intro hk
    have hs : (k + 1) * s ≤ n * s := Nat.mul_le_mul_right s hk
    rw [Nat.succ_mul] at hs ⊢
    rw [copied, ih (by omega)]
    funext x
    have hx := (x - to).isLt
    have g := gap x to (k * s) (by omega)
    simp only [move, put]
    by_cases h1 : k * s ≤ (x - to).toNat
    · rw [ite_eq_left h1] at g
      by_cases h2 : (x - to).toNat < k * s + s
      · have hf := ha (x - to).toNat (by omega)
        rw [ite_eq_left (by omega), ite_eq_left h2, g, at_off x to src (k * s) h1, ite_eq_right (by omega)]
        rfl
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h2]
    · rw [ite_eq_right h1] at g
      rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]

theorem last_block_of_a_copy (s : Nat) (to src : Place) (m : Bytes) (q n k : Nat) (hq : q ≤ k) (h : k * s < 2 ^ 64) (hle : n ≤ k)
    (hc : k - n ≤ q) (ha : ∀ i < k * s, k * s ≤ (off src i - to).toNat) :
    move (copied s to src m q) (off to ((k - n) * s)) (off src ((k - n) * s)) (n * s) = copied s to src m k := by
  have e1 : (k - n) * s + n * s = k * s := by rw [← Nat.add_mul, Nat.sub_add_cancel hle]
  have l1 : (k - n) * s ≤ q * s := Nat.mul_le_mul_right s hc
  have l2 : q * s ≤ k * s := Nat.mul_le_mul_right s hq
  rw [apart_copy s to src m q (by omega) fun i hi => Nat.le_trans l2 (ha i (by omega)), apart_copy s to src m k h ha]
  funext x
  have hx := (x - to).isLt
  have g := gap x to ((k - n) * s) (by omega)
  simp only [move, put]
  by_cases h1 : (k - n) * s ≤ (x - to).toNat
  · rw [ite_eq_left h1] at g
    by_cases h2 : (x - to).toNat < k * s
    · have hf := ha (x - to).toNat h2
      rw [ite_eq_left (by omega), ite_eq_left h2, g, at_off x to src _ h1, ite_eq_right (by omega)]
      rfl
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h2]
  · rw [ite_eq_right h1] at g
    rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]

def lanes : Types := { Real.ty with
  keys := Real.ty.keys ++ #[.ref true 3, .ptr true 2, .vec 2 4, .array 2 8, .ref true 11], shapes := Real.ty.shapes ++ #[none, none, none, none, none],
  lays := Real.ty.lays ++ #[⟨16, 8, []⟩, ⟨8, 8, []⟩, ⟨16, 16, []⟩, ⟨32, 4, []⟩, ⟨8, 8, []⟩] }

def clear (b : Array Block) : Module := let m := Real.mod "main.clear" [8] 2 b; { m with tab := { m.tab with types := lanes } }

def old : Array Block := #[
  ⟨[(3, 0)], #[Real.less 4 (.val 3) (.val 2)], .cbr (.val 4) ⟨2, []⟩ ⟨3, []⟩⟩,
  ⟨[], #[Real.op 5 .addrElem 7 [.val 1, .val 3] [9, 0], ⟨none, .store, none, [.val 5, Real.num 0 2], [some 7, some 2], none⟩, Real.next 6 3], .br ⟨1, [.val 6]⟩⟩,
  ⟨[], #[], .ret (some (Real.num 0 2))⟩]

def first : Array Inst := #[Real.op 1 .slicePtr 9 [.val 0] [8], Real.op 2 .sliceLen 0 [.val 0] [8]]

def clearIn : Array Block := #[⟨[(0, 8)], first, .br ⟨1, [Real.num 0 0]⟩⟩] ++ old

def clearOut (back step : Int) : Array Block := #[
  ⟨[(0, 8)], first ++ #[Real.op 7 (.lane .vecSplat) 10 [Real.num 0 2] [2], Real.op 8 (.total .subSat) 0 [.val 2, Real.num back 0] [0, 0]],
    .br ⟨4, [Real.num 0 0]⟩⟩] ++ old ++ #[
  ⟨[(9, 0)], #[Real.less 10 (.val 9) (.val 8)], .cbr (.val 10) ⟨5, []⟩ ⟨6, []⟩⟩,
  ⟨[], #[⟨none, .vecMem .store, none, [.val 1, .val 9, .val 7], [some 9, some 0, some 10], none⟩,
    Real.op 11 (.total .addWrap) 0 [.val 9, Real.num step 0] [0, 0]], .br ⟨4, [.val 11]⟩⟩,
  ⟨[], #[], .br ⟨1, [.val 9]⟩⟩]

def row (b : Array Block) : Module := let m := Real.mod "main.row" [12] 2 b; { m with tab := { m.tab with types := lanes } }

def rowIn : Array Block := #[
  ⟨[(0, 12)], #[], .br ⟨1, [Real.num 0 0]⟩⟩,
  ⟨[(3, 0)], #[Real.less 4 (.val 3) (Real.num 8 0)], .cbr (.val 4) ⟨2, []⟩ ⟨3, []⟩⟩,
  ⟨[], #[Real.op 5 .addrElem 7 [.val 0, .val 3] [12, 0], ⟨none, .store, none, [.val 5, Real.num 0 2], [some 7, some 2], none⟩, Real.next 6 3], .br ⟨1, [.val 6]⟩⟩,
  ⟨[], #[], .ret (some (Real.num 0 2))⟩]

def block (i : Int) : Inst := ⟨none, .vecMem .store, none, [.val 0, Real.num i 0, .val 7], [some 12, some 0, some 10], none⟩

def rowOut (i : Int) : Array Block := #[
  ⟨[(0, 12)], #[Real.op 7 (.lane .vecSplat) 10 [Real.num 0 2] [2], block 0, block i], .ret (some (Real.num 0 2))⟩]

#guard [row rowIn, row (rowOut 4), row (rowOut 3)].all Wf.good
#guard Real.takes (row rowIn) (row rowIn)
#guard !Real.takes (row rowIn) (row (rowOut 4))
#guard !Real.takes (row rowIn) (row (rowOut 3))
#guard [clear clearIn, clear (clearOut 3 4), clear (clearOut 2 4), clear (clearOut 3 5)].all Wf.good
#guard Real.takes (clear clearIn) (clear clearIn)
#guard !Real.takes (clear clearIn) (clear (clearOut 3 4))
#guard !Real.takes (clear clearIn) (clear (clearOut 2 4))
#guard !Real.takes (clear clearIn) (clear (clearOut 3 5))

end Ir.Loops.Blocks
