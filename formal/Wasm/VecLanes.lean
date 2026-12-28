import Wasm.VecConv
import Wasm.Step

set_option autoImplicit false

namespace Wasm

namespace Memory

theorem slice_get (m : Memory) (a n : Nat) {i : Nat} (hi : i < n) : (m.slice a n)[i]? = some (m.get (a + i)) := by
  unfold slice
  rw [List.getElem?_map, List.getElem?_range hi]; rfl

theorem slice_len (m : Memory) (a n : Nat) : (m.slice a n).length = n := by simp [slice]

theorem slice_part (m : Memory) (a : Nat) {n i k : Nat} (h : i + k ≤ n) : ((m.slice a n).drop i).take k = m.slice (a + i) k := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < k
  · rw [List.getElem?_take_of_lt hj, List.getElem?_drop, slice_get m a n (by omega), slice_get m (a + i) k hj, Nat.add_assoc]
  · rw [List.getElem?_eq_none (by rw [List.length_take]; omega), List.getElem?_eq_none (by rw [slice_len]; omega)]

theorem slice_ext {m : Memory} {a n : Nat} {bs : List UInt8} (hl : bs.length = n) (h : ∀ i, i < n → bs[i]? = some (m.get (a + i))) : m.slice a n = bs := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < n
  · rw [slice_get m a n hi, h i hi]
  · rw [List.getElem?_eq_none (by rw [slice_len]; omega), List.getElem?_eq_none (by omega)]

def puts (m : Memory) (a b : Nat) (f : Nat → Nat) : Nat → Memory
  | 0 => m
  | j + 1 => (m.puts a b f j).put (a + j * b) (Ir.bytes b (f j))

theorem puts_size (m : Memory) (a b : Nat) (f : Nat → Nat) : ∀ n, (m.puts a b f n).size = m.size
  | 0 => rfl
  | n + 1 => by rw [puts, put_size, puts_size m a b f n]

theorem bytes_length (n z : Nat) : (Ir.bytes n z).length = n := VecIr.bytes_len n z

theorem puts_out (m : Memory) (a b : Nat) (f : Nat → Nat) {x : Nat} : ∀ n, x < a ∨ a + n * b ≤ x → (m.puts a b f n).get x = m.get x
  | 0, _ => rfl
  | n + 1, h => by
    rw [Nat.succ_mul] at h
    rw [puts, get_put]
    split
    · rw [List.getElem?_eq_none (by rw [bytes_length]; omega)]
      exact puts_out m a b f n (by omega)
    · exact puts_out m a b f n (by omega)

theorem puts_in (m : Memory) (a b : Nat) (f : Nat → Nat) {i k : Nat} (hk : k < b) : ∀ n, i < n →
    some ((m.puts a b f n).get (a + (i * b + k))) = (Ir.bytes b (f i))[k]?
  | 0, h => absurd h (Nat.not_lt_zero i)
  | n + 1, h => by
    rw [puts, get_put]
    by_cases hi : i = n
    · subst hi
      rw [ite_eq_left (by omega), show a + (i * b + k) - (a + i * b) = k by omega]
      have hl : k < (Ir.bytes b (f i)).length := by rw [bytes_length]; exact hk
      rw [List.getElem?_eq_getElem hl]; rfl
    · have h1 : i * b + b ≤ n * b := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
      rw [ite_eq_right (by omega)]
      exact puts_in m a b f hk n (by omega)

theorem puts_slice (m : Memory) (a : Nat) {b : Nat} (hb : 0 < b) (f : Nat → Nat) (n : Nat) :
    (m.puts a b f n).slice a (n * b) = VecIr.row n b f := by
  refine slice_ext (VecIr.row_len n b f) fun j hj => ?_
  have hq : j / b < n := by rw [Nat.div_lt_iff_lt_mul hb]; exact hj
  have hr := Nat.mod_lt j hb
  have e : j = j / b * b + j % b := by rw [Nat.mul_comm]; exact (Nat.div_add_mod j b).symm
  have h1 := VecIr.row_part (b := b) f hq
  have h2 := congrArg (fun l => l[j % b]?) h1
  simp only [List.getElem?_take_of_lt hr, List.getElem?_drop] at h2
  rw [← e] at h2
  rw [h2]
  conv => rhs; rw [e]
  exact (puts_in m a b f hr n hq).symm

theorem puts_apart (m : Memory) (a b : Nat) (f : Nat → Nat) (n : Nat) {c k : Nat} (h : c + k ≤ a ∨ a + n * b ≤ c) :
    (m.puts a b f n).slice c k = m.slice c k := by
  refine slice_ext (slice_len m c k) fun i hi => ?_
  rw [slice_get m c k hi, puts_out m a b f n (by omega)]

theorem puts_ahead (m : Memory) (a b : Nat) (f : Nat → Nat) (j : Nat) : (m.puts a b f j).slice (a + j * b) b = m.slice (a + j * b) b :=
  puts_apart m a b f j (.inr (Nat.le_refl _))

theorem put_congr {m : Memory} {a n x y : Nat} (h : x % 256 ^ n = y % 256 ^ n) : m.put a (Ir.bytes n x) = m.put a (Ir.bytes n y) := by
  rw [VecIr.bytes_congr n h]

theorem store_puts {m : Memory} {a b n : Nat} {f : Nat → Nat} (hs : a + n * b ≤ m.size) {j v : Nat} (hj : j < n) (hv : v % 256 ^ b = f j % 256 ^ b) :
    (m.puts a b f j).store (a + j * b) b v = some (m.puts a b f (j + 1)) := by
  have h1 : j * b + b ≤ n * b := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
  rw [store, puts_size, ite_eq_left (by omega), put_congr hv]; rfl

theorem load_cell {m : Memory} {a b n : Nat} (hs : a + n * b ≤ m.size) {j : Nat} (hj : j < n) :
    m.load (a + j * b) b = some (VecIr.cell b (m.slice a (n * b)) j) := by
  have h1 : j * b + b ≤ n * b := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
  rw [load, ite_eq_left (by omega), VecIr.cell, slice_part m a h1]

theorem load_apart {m : Memory} {a b n c k : Nat} {f : Nat → Nat} (hs : c + n * k ≤ m.size) {j i : Nat} (hj : j < n)
    (h : c + n * k ≤ a ∨ a + i * b ≤ c) : (m.puts a b f i).load (c + j * k) k = some (VecIr.cell k (m.slice c (n * k)) j) := by
  rw [load_cell (n := n) (by rw [puts_size]; exact hs) hj, puts_apart m a b f i h]

theorem load_ahead {m : Memory} {a b n : Nat} {f : Nat → Nat} (hs : a + n * b ≤ m.size) {j : Nat} (hj : j < n) :
    (m.puts a b f j).load (a + j * b) b = some (VecIr.cell b (m.slice a (n * b)) j) := by
  rw [← load_cell hs hj, load, load, puts_size, puts_ahead]

end Memory

namespace VecIr

open Lanes
open Ir (LaneOp TrapKind)
open Ir.Soft (El)

section

variable {w u : Nat}

def lift (g : Bool) (u w : Nat) (x : Nat) : BitVec u := Vec.ext g u (BitVec.ofNat w x)

theorem lift_int (hw : 0 < w) (h : w ≤ u) (g : Bool) {x : Nat} (hx : x < 2 ^ w) : lift g u w x = BitVec.ofInt u ((tyOf g w).wrap x) := by
  have e : (BitVec.ofNat w x).toNat = x := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
  have hn := wrap_num hw g (BitVec.ofNat w x)
  rw [e] at hn
  rw [lift, ext_ofInt g u _ (.inr h), hn]

theorem low_nat (h : w ≤ u) (z : Int) : (BitVec.ofInt u z).toNat % 2 ^ w = (tyOf false w).rep z := by
  rw [← BitVec.toNat_setWidth, low_ofInt h, rep_eq]

theorem rep_any (g h : Bool) (z : Int) : (tyOf g w).rep z = (tyOf h w).rep z := rfl

def laneLoad (g : Bool) : Shape → LoadOp
  | .b8 => if g then .s8 else .u8 | .b16 => if g then .s16 else .u16 | .b32 => .i32 | .b64 => .i64

def laneStore : Shape → StoreOp | .b8 => .b8 | .b16 => .b16 | .b32 => .i32 | .b64 => .i64

theorem laneLoad_bytes (g : Bool) (s : Shape) : (laneLoad g s).bytes = s.bytes := by cases s <;> cases g <;> rfl
theorem laneStore_bytes (s : Shape) : (laneStore s).bytes = s.bytes := by cases s <;> rfl

theorem laneLoad_value (g : Bool) (s : Shape) (hs : s ≠ .b64) (x : Nat) : (laneLoad g s).value x = .i32 (lift g 32 s.bits x) := by
  cases s <;> first | exact absurd rfl hs | skip
  · cases g <;> rfl
  · cases g <;> rfl
  · cases g
    · simp [laneLoad, LoadOp.value, lift, Vec.ext, Shape.bits]
    · simp [laneLoad, LoadOp.value, lift, Vec.ext, Shape.bits]

theorem laneLoad_word (g : Bool) (x : Nat) : (laneLoad g .b64).value x = .i64 (lift g 64 64 x) := by
  cases g <;> simp [laneLoad, LoadOp.value, lift, Vec.ext]

theorem laneStore_number (s : Shape) (hs : s ≠ .b64) (v : BitVec 32) : (laneStore s).number (.i32 v) = some v.toNat := by
  cases s <;> first | exact absurd rfl hs | rfl

theorem laneStore_word (v : BitVec 64) : (laneStore .b64).number (.i64 v) = some v.toNat := rfl

end

theorem row_low {n b : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i % 256 ^ b = g i % 256 ^ b) : row n b f = row n b g := by
  unfold row
  rw [List.flatMap_def, List.flatMap_def, map_range_congr fun i hi => bytes_congr b (h i hi)]

def laneBin : LaneOp → Option IntBin
  | .vecAddWrap => some .add | .vecSubWrap => some .sub | .vecMulWrap => some .mul
  | .vecAnd => some .and | .vecOr => some .or | .vecXor => some .xor
  | _ => none

theorem ext_low {w u : Nat} (g : Bool) (h : w ≤ u) (a : BitVec w) : (Vec.ext g u a).setWidth w = a := by
  rw [ext_ofInt g u a (.inr h), low_ofInt h, ofInt_num]

theorem low_same {w u : Nat} (x : BitVec u) (y : BitVec w) (h : x.setWidth w = y) : x.toNat % 2 ^ w = y.toNat := by
  rw [← h, BitVec.toNat_setWidth]

section

variable {T : Ir.Types} {kr k ka kb : Ir.Key} {g : Bool} {s : Shape} {n u : Nat}

theorem cell_word (s : Shape) (bs : List UInt8) (i : Nat) : (BitVec.ofNat s.bits (cell s.bytes bs i)).toNat = cell s.bytes bs i := by
  have h := cell_lt (b := s.bytes) (i := i) (bs := bs)
  rw [octet_pow] at h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem lanes_bin {o : LaneOp} {op : IntBin} (ho : laneBin o = some op) (hu : s.bits ≤ u) (hk : Ir.Soft.shape T k = ⟨laneTy g s, n⟩)
    (a b : List UInt8) {r : Nat → BitVec u}
    (h : ∀ i, i < n → op.eval (lift g u s.bits (cell s.bytes a i)) (lift g u s.bits (cell s.bytes b i)) = .ok (r i)) :
    Ir.Soft.lane T o [k, k, k] [.bits a, .bits b] = .ok (row n s.bytes fun i => (r i).toNat) := by
  cases o <;> simp only [laneBin] at ho <;> first | contradiction | skip
  all_goals
    cases ho
    rw [lane_cell2 rfl hk hk hk, laneTy_bytes]
    refine congrArg _ (row_low fun i hi => ?_)
    have e := h i hi
    simp only [IntBin.eval] at e
    rw [← Except.ok.inj e, octet_pow, laneTy, ← cell_word s a i, ← cell_word s b i]
    generalize BitVec.ofNat s.bits (cell s.bytes a i) = x
    generalize BitVec.ofNat s.bits (cell s.bytes b i) = y
    simp only [lift, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [total_add s.pos, Nat.mod_eq_of_lt (BitVec.isLt _)]
    refine (low_same _ _ ?_).symm
    rw [BitVec.setWidth_add _ _ hu, ext_low g hu, ext_low g hu]
  · rw [total_sub s.pos, Nat.mod_eq_of_lt (BitVec.isLt _)]
    refine (low_same _ _ ?_).symm
    rw [ext_ofInt g u x (.inr hu), ext_ofInt g u y (.inr hu), ← ofInt_sub, low_ofInt hu, ofInt_sub, ofInt_num, ofInt_num]
  · rw [total_mul s.pos, Nat.mod_eq_of_lt (BitVec.isLt _)]
    refine (low_same _ _ ?_).symm
    rw [BitVec.setWidth_mul _ _ hu, ext_low g hu, ext_low g hu]
  · rw [total_and s.pos, Nat.mod_eq_of_lt (BitVec.isLt _)]
    refine (low_same _ _ ?_).symm
    rw [BitVec.setWidth_and, ext_low g hu, ext_low g hu]
  · rw [total_or s.pos, Nat.mod_eq_of_lt (BitVec.isLt _)]
    refine (low_same _ _ ?_).symm
    rw [BitVec.setWidth_or, ext_low g hu, ext_low g hu]
  · rw [total_xor s.pos, Nat.mod_eq_of_lt (BitVec.isLt _)]
    refine (low_same _ _ ?_).symm
    rw [BitVec.setWidth_xor, ext_low g hu, ext_low g hu]

theorem num_lift (hw : 0 < u) (hu : s.bits ≤ u) (g : Bool) (x : BitVec s.bits) : num g (Vec.ext g u x) = num g x := by
  rw [ext_ofInt g u x (.inr hu)]
  have hr := num_range s.pos g x
  have h1 : (2 : Int) ^ s.bits ≤ 2 ^ u := by exact_mod_cast Nat.pow_le_pow_right (n := 2) (by decide) hu
  have h2 : (2 : Int) ^ (s.bits - 1) ≤ 2 ^ (u - 1) := by exact_mod_cast Nat.pow_le_pow_right (n := 2) (by decide) (by omega)
  refine num_ofInt hw g ?_ ?_
  · refine Int.le_trans ?_ hr.1
    cases g <;> simp only [Ir.IT.lo, tyOf, Bool.false_eq_true, ite_false, ite_true] <;> omega
  · refine Int.le_trans hr.2 ?_
    cases g <;> simp only [Ir.IT.hi, tyOf, Bool.false_eq_true, ite_false, ite_true] <;> omega

theorem rel_num {w : Nat} (g : Bool) {o : Ir.Total} {r : IntRel} (h : relOf g o = some r) (a b : BitVec w) :
    r.eval a b = match o with
      | .eq => decide (num g a = num g b) | .ne => !decide (num g a = num g b) | .lt => decide (num g a < num g b)
      | .le => decide (num g a ≤ num g b) | .gt => decide (num g b < num g a) | .ge => decide (num g b ≤ num g a) | _ => false := by
  cases o <;> simp only [relOf] at h <;> first | contradiction | skip
  all_goals
    cases h
  · simp only [IntRel.eval, num_inj]
    by_cases hab : a = b <;> simp [hab]
  · simp only [IntRel.eval, num_inj, bne]
    by_cases hab : a = b <;> simp [hab]
  all_goals cases g <;> simp [IntRel.eval, num, BitVec.ult_eq_decide, BitVec.slt_eq_decide, BitVec.ule_eq_decide, BitVec.sle_eq_decide]

theorem rel_lift (hw : 0 < u) (hu : s.bits ≤ u) {o : Ir.Total} {r : IntRel} (h : relOf g o = some r) (a b : BitVec s.bits) :
    r.eval (Vec.ext g u a) (Vec.ext g u b) = Vec.rel r a b := by
  have e : Vec.rel r a b = r.eval a b := by cases r <;> rfl
  rw [e, rel_num g h, rel_num g h, num_lift hw hu, num_lift hw hu]

def bitMask (s : Shape) (p : Bool) : Nat :=
  if s = .b64 then ((0 - if p then 1 else 0 : BitVec 32).signExtend 64).toNat else (0 - if p then 1 else 0 : BitVec 32).toNat

theorem bitMask_low (s : Shape) (p : Bool) : bitMask s p % 256 ^ s.bytes = flag (laneTy false s) p := by cases s <;> cases p <;> decide

theorem lanes_cmp {o : LaneOp} {c : Ir.Total} {r : IntRel} {sm : Shape} (hw : 0 < u) (hu : s.bits ≤ u) (ho : cmpOf o = some c) (hr : relOf g c = some r)
    (hm : Ir.Soft.shape T kr = ⟨laneTy false sm, n⟩) (hk : Ir.Soft.shape T k = ⟨laneTy g s, n⟩) (a b : List UInt8) :
    Ir.Soft.lane T o [kr, k, k] [.bits a, .bits b] =
      .ok (row n sm.bytes fun i => bitMask sm (r.eval (lift g u s.bits (cell s.bytes a i)) (lift g u s.bits (cell s.bytes b i)))) := by
  cases o <;> simp only [cmpOf] at ho <;> first | contradiction | skip
  all_goals
    cases ho
    rw [lane_cell2 rfl hm hk hk, laneTy_bytes, laneTy_bytes]
    refine congrArg _ (row_low fun i hi => ?_)
    rw [bitMask_low, lift, lift, rel_lift hw hu hr, laneTy, ← cell_word s a i, ← cell_word s b i]
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have t := total_rel s.pos g hr (BitVec.ofNat s.bits (cell s.bytes a i)) (BitVec.ofNat s.bits (cell s.bytes b i))
    refine (congrArg (fun p => flag (laneTy false sm) p % 256 ^ sm.bytes) t).trans ?_
    exact Nat.mod_eq_of_lt (by cases sm <;> cases Vec.rel r (BitVec.ofNat s.bits (cell s.bytes a i)) (BitVec.ofNat s.bits (cell s.bytes b i)) <;> decide)

theorem lanes_minmax (less : Bool) (hw : 0 < u) (hu : s.bits ≤ u) (hk : Ir.Soft.shape T k = ⟨laneTy g s, n⟩) (a b : List UInt8) :
    Ir.Soft.lane T (if less then .vecMin else .vecMax) [k, k, k] [.bits a, .bits b] =
      .ok (row n s.bytes fun i =>
        let x := lift g u s.bits (cell s.bytes a i)
        let y := lift g u s.bits (cell s.bytes b i)
        (if (if less then (if g then IntRel.ltS else .ltU) else if g then .gtS else .gtU).eval x y then x else y).toNat) := by
  rw [lane_cell2 (f := if less then Ir.Soft.least (laneTy g s) else Ir.Soft.most (laneTy g s)) (by cases less <;> rfl) hk hk hk, laneTy_bytes]
  refine congrArg _ (row_low fun i hi => ?_)
  rw [octet_pow, laneTy, ← cell_word s a i, ← cell_word s b i]
  generalize BitVec.ofNat s.bits (cell s.bytes a i) = x
  generalize BitVec.ofNat s.bits (cell s.bytes b i) = y
  simp only [lift, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hl := rel_lift (g := g) (s := s) (u := u) hw hu (o := .lt) rfl x y
  have hg := rel_lift (g := g) (s := s) (u := u) hw hu (o := .gt) rfl x y
  cases less
  · simp only [Bool.false_eq_true, ite_false]
    rw [hg, most_of s.pos, Nat.mod_eq_of_lt (BitVec.isLt _)]
    refine (low_same _ _ ?_).symm
    cases g <;> simp only [Bool.false_eq_true, ite_false, ite_true, Vec.rel, VecBin.eval] <;> split <;> exact ext_low _ hu _
  · simp only [ite_true]
    rw [hl, least_of s.pos, Nat.mod_eq_of_lt (BitVec.isLt _)]
    refine (low_same _ _ ?_).symm
    cases g <;> simp only [Bool.false_eq_true, ite_false, ite_true, Vec.rel, VecBin.eval] <;> split <;> exact ext_low _ hu _

theorem lanes_shift (left : Bool) (hu : s.bits ≤ u) (hk : Ir.Soft.shape T k = ⟨laneTy g s, n⟩) (hb : (Ir.Soft.shape T kb).n = 1)
    (a : List UInt8) (z : Int) {c : Nat} (hc : c = (z % (s.bits : Int)).toNat) :
    Ir.Soft.lane T (if left then .vecShlWrap else .vecShrWrap) [k, k, kb] [.bits a, .int z] =
      .ok (row n s.bytes fun i =>
        let x := lift g u s.bits (cell s.bytes a i)
        (if left then x <<< c else if g then x.sshiftRight c else x >>> c).toNat) := by
  rw [lane_shiftWrap (p := if left then .shlWrap else .shrWrap) (by cases left <;> simp) hk hk hb, ← laneTy_int, laneTy_bytes]
  refine congrArg _ (row_low fun i hi => ?_)
  rw [octet_pow, laneTy, ← cell_word s a i]
  generalize BitVec.ofNat s.bits (cell s.bytes a i) = x
  simp only [lift, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  cases left
  · simp only [Bool.false_eq_true, ite_false]
    rw [total_shr s.pos (bits_dvd s), ← hc, Nat.mod_eq_of_lt (BitVec.isLt _)]
    refine (low_same _ _ ?_).symm
    have h := shr_ofInt g (Vec.ext g u x) c
    have hv : num g (Vec.ext g u x) = num g x := by
      have hp : 0 < u := Nat.lt_of_lt_of_le s.pos hu
      exact num_lift hp hu g x
    rw [hv] at h
    have h2 := congrArg (fun v => BitVec.setWidth s.bits v) h
    simp only [low_ofInt hu, shr_ofInt] at h2
    exact h2.symm
  · simp only [ite_true]
    rw [total_shl s.pos (bits_dvd s), ← hc, Nat.mod_eq_of_lt (BitVec.isLt _)]
    refine (low_same _ _ ?_).symm
    have h := shl_ofInt g (Vec.ext g u x) c
    have hv : num g (Vec.ext g u x) = num g x := by
      have hp : 0 < u := Nat.lt_of_lt_of_le s.pos hu
      exact num_lift hp hu g x
    rw [hv] at h
    rw [← h, low_ofInt hu, shl_ofInt]

theorem lanes_cast {gd : Bool} {sd : Shape} {o : LaneOp} (ho : o = .vecCast ∨ o = .vecCastWrap) (hu : sd.bits ≤ u) (hs : s.bits ≤ u)
    (hr : Ir.Soft.shape T kr = ⟨laneTy gd sd, n⟩) (hk : Ir.Soft.shape T k = ⟨laneTy g s, n⟩) (a : List UInt8) :
    Ir.Soft.lane T o [kr, k] [.bits a] = .ok (row n sd.bytes fun i => (lift g u s.bits (cell s.bytes a i)).toNat) := by
  rcases ho with rfl | rfl
  all_goals
    rw [lane_cell1 rfl hr hk, laneTy_bytes, laneTy_bytes]
    refine congrArg _ (row_low fun i hi => ?_)
    rw [octet_pow, ← cell_word s a i]
    generalize BitVec.ofNat s.bits (cell s.bytes a i) = x
    simp only [lift, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    show (tyOf gd sd.bits).rep ((tyOf g s.bits).wrap (x.toNat : Int)) % _ = _
    rw [wrap_num s.pos, rep_eq, Nat.mod_eq_of_lt (BitVec.isLt _), ext_ofInt g u x (.inr hs)]
    exact (low_same _ _ (low_ofInt hu _)).symm

end

end VecIr

end Wasm
