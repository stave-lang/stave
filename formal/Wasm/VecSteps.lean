import Wasm.VecLanes

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes
open Ir (LaneOp TrapKind)
open Ir.Soft (El)

theorem byte_get (n z : Nat) : ∀ {k : Nat}, k < n → (Ir.bytes n z)[k]? = some (UInt8.ofNat (z / 256 ^ k)) := by
  induction n generalizing z with
  | zero => intro k h; exact absurd h (Nat.not_lt_zero k)
  | succ n ih =>
    intro k h
    cases k with
    | zero => simp [Ir.bytes]
    | succ k =>
      rw [Ir.bytes, List.getElem?_cons_succ, ih (z / 256) (by omega), Nat.div_div_eq_div_mul, ← Nat.pow_succ']

theorem bytes_nat : ∀ l : List UInt8, Ir.bytes l.length (Ir.nat l) = l
  | [] => rfl
  | x :: l => by
    have hx := x.toNat_lt
    show UInt8.ofNat (x.toNat + 256 * Ir.nat l) :: Ir.bytes l.length ((x.toNat + 256 * Ir.nat l) / 256) = x :: l
    rw [show (x.toNat + 256 * Ir.nat l) / 256 = Ir.nat l by omega, bytes_nat l]
    congr 1
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_ofNat']
    omega

theorem nat_get {l : List UInt8} {k : Nat} (hk : k < l.length) : l[k]? = some (UInt8.ofNat (Ir.nat l / 256 ^ k)) := by
  rw [← byte_get l.length (Ir.nat l) hk, bytes_nat]

inductive BitOp | and | or | xor

def BitOp.byte : BitOp → UInt8 → UInt8 → UInt8 | .and => (· &&& ·) | .or => (· ||| ·) | .xor => (· ^^^ ·)
def BitOp.nat : BitOp → Nat → Nat → Nat | .and => (· &&& ·) | .or => (· ||| ·) | .xor => (· ^^^ ·)

theorem byte_op (o : BitOp) (x y k : Nat) :
    UInt8.ofNat (o.nat x y / 256 ^ k) = o.byte (UInt8.ofNat (x / 256 ^ k)) (UInt8.ofNat (y / 256 ^ k)) := by
  rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
  apply UInt8.toNat_inj.mp
  cases o
  · simp only [BitOp.nat, BitOp.byte, UInt8.toNat_and, UInt8.toNat_ofNat']
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_and, Nat.testBit_div_two_pow]
    cases decide (i < 8) <;> simp
  · simp only [BitOp.nat, BitOp.byte, UInt8.toNat_or, UInt8.toNat_ofNat']
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_div_two_pow]
    cases decide (i < 8) <;> simp
  · simp only [BitOp.nat, BitOp.byte, UInt8.toNat_xor, UInt8.toNat_ofNat']
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_div_two_pow]
    cases decide (i < 8) <;> simp

theorem bytes_zip (o : BitOp) {l r : List UInt8} (h : l.length = r.length) :
    Ir.bytes l.length (o.nat (Ir.nat l) (Ir.nat r)) = List.zipWith o.byte l r := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < l.length
  · rw [byte_get _ _ hk, List.getElem?_zipWith, nat_get hk, nat_get (h ▸ hk), byte_op]
  · rw [List.getElem?_eq_none (by rw [Memory.bytes_length]; omega), List.getElem?_eq_none (by rw [List.length_zipWith]; omega)]

theorem zip_part {α β γ : Type} (f : α → β → γ) (l : List α) (r : List β) (i k : Nat) :
    ((List.zipWith f l r).drop i).take k = List.zipWith f ((l.drop i).take k) ((r.drop i).take k) := by
  rw [List.drop_zipWith, List.take_zipWith]

theorem zip_word (o : BitOp) {l r : List UInt8} (h : l.length = r.length) {i k : Nat} (hi : i + k ≤ l.length) :
    ((List.zipWith o.byte l r).drop i).take k = Ir.bytes k (o.nat (Ir.nat ((l.drop i).take k)) (Ir.nat ((r.drop i).take k))) := by
  have hl : ((l.drop i).take k).length = k := by rw [List.length_take, List.length_drop]; omega
  have hr : ((r.drop i).take k).length = k := by rw [List.length_take, List.length_drop]; omega
  have e := bytes_zip o (l := (l.drop i).take k) (r := (r.drop i).take k) (by rw [hl, hr])
  rw [hl] at e
  rw [zip_part, e]

theorem list_rows {n b : Nat} (hb : 0 < b) {l : List UInt8} (hl : l.length = n * b) {f : Nat → Nat}
    (h : ∀ i, i < n → (l.drop (i * b)).take b = Ir.bytes b (f i)) : l = row n b f := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < n * b
  · have hq : j / b < n := by rw [Nat.div_lt_iff_lt_mul hb]; exact hj
    have hr := Nat.mod_lt j hb
    have e : j / b * b + j % b = j := by rw [Nat.mul_comm]; exact Nat.div_add_mod j b
    have h1 := congrArg (fun l => l[j % b]?) ((h _ hq).trans (row_part f hq).symm)
    simpa only [List.getElem?_take_of_lt hr, List.getElem?_drop, e] using h1
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [row_len]; omega)]

theorem rows_zip (o : BitOp) {n b : Nat} (hb : 0 < b) {l r : List UInt8} (hl : l.length = n * b) (hr : r.length = n * b) :
    row n b (fun i => o.nat (cell b l i) (cell b r i)) = List.zipWith o.byte l r := by
  refine (list_rows hb (by rw [List.length_zipWith]; omega) fun i hi => ?_).symm
  have h1 : i * b + b ≤ n * b := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
  exact zip_word o (by omega) (by omega)

section

variable {T : Ir.Types} {kr k ka kb : Ir.Key} {g : Bool} {s : Shape} {n : Nat}

def laneBits : LaneOp → Option BitOp | .vecAnd => some .and | .vecOr => some .or | .vecXor => some .xor | _ => none

theorem lanes_bits {o : LaneOp} {op : BitOp} (ho : laneBits o = some op) (hk : Ir.Soft.shape T k = ⟨laneTy g s, n⟩) {a b : List UInt8}
    (ha : a.length = n * s.bytes) (hb : b.length = n * s.bytes) :
    Ir.Soft.lane T o [k, k, k] [.bits a, .bits b] = .ok (List.zipWith op.byte a b) := by
  rw [← rows_zip op (bytes_pos s) ha hb]
  cases o <;> simp only [laneBits] at ho <;> first | contradiction | skip
  all_goals
    cases ho
    rw [lane_cell2 rfl hk hk hk, laneTy_bytes]
    refine congrArg _ (row_congr fun i hi => ?_)
    rw [laneTy, ← cell_word s a i, ← cell_word s b i]
  · rw [total_and s.pos]; exact BitVec.toNat_and _ _
  · rw [total_or s.pos]; exact BitVec.toNat_or _ _
  · rw [total_xor s.pos]; exact BitVec.toNat_xor _ _

theorem zip_ones (l : List UInt8) : List.zipWith BitOp.xor.byte l (List.replicate l.length 0xff) = l.map (~~~ ·) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, ih, List.map_cons]
    congr 1
    show x ^^^ 0xff = ~~~x
    apply UInt8.toBitVec_inj.mp
    simp only [UInt8.toBitVec_xor, UInt8.toBitVec_not]
    exact BitVec.xor_allOnes

theorem lanes_not (hk : Ir.Soft.shape T k = ⟨laneTy g s, n⟩) {a : List UInt8} (ha : a.length = n * s.bytes) :
    Ir.Soft.lane T .vecNot [k, k] [.bits a] = .ok (List.zipWith BitOp.xor.byte a (List.replicate a.length 0xff)) := by
  rw [ha, ← rows_zip .xor (bytes_pos s) ha (by simp), lane_cell1 rfl hk hk, laneTy_bytes]
  refine congrArg _ (row_congr fun i hi => ?_)
  have h1 : i * s.bytes + s.bytes ≤ n * s.bytes := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
  have hc : cell s.bytes (List.replicate (n * s.bytes) 0xff) i = (BitVec.allOnes s.bits).toNat := by
    have e : ((List.replicate (n * s.bytes) (0xff : UInt8)).drop (i * s.bytes)).take s.bytes = Ir.bytes s.bytes (256 ^ s.bytes - 1) := by
      rw [bytes_full, List.drop_replicate, List.take_replicate, Nat.min_eq_left (by omega)]
    rw [cell, e, nat_bytes, octet_pow, BitVec.toNat_allOnes]
    exact Nat.mod_eq_of_lt (by have := Nat.two_pow_pos s.bits; omega)
  rw [hc, laneTy, show (0 : Nat) = (0 : BitVec s.bits).toNat by simp, ← cell_word s a i, total_not s.pos]
  show _ = _ ^^^ _
  rw [← BitVec.toNat_xor, BitVec.xor_allOnes]

end

def gather (f : Nat → Bool) (u : Nat) : Nat → BitVec u
  | 0 => 0
  | j + 1 => gather f u j ||| ((if f j then (1 : BitVec u) else 0) <<< j)

theorem gather_bit (f : Nat → Bool) (u : Nat) (i : Nat) : ∀ n, n ≤ u → (gather f u n).getLsbD i = (decide (i < n) && f i)
  | 0, _ => by simp [gather]
  | n + 1, h => by
    rw [gather, BitVec.getLsbD_or, gather_bit f u i n (by omega), BitVec.getLsbD_shiftLeft]
    by_cases hi : i < n
    · simp [hi, show i < n + 1 by omega]
    · by_cases he : i = n
      · subst he
        cases f i <;> simp [show i < u by omega, show 0 < u by omega]
      · have h2 : ¬ i < n + 1 := by omega
        have h3 : i - n ≠ 0 := by omega
        cases f n <;> simp [hi, h2, h3, BitVec.getLsbD_one]

theorem gather_bits (f : Nat → Bool) {u n : Nat} (h : n ≤ u) : (gather f u n).toNat = Ir.ofBits ((List.range n).map f) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_ofBits, ← BitVec.getLsbD, gather_bit f u i n h]
  by_cases hi : i < n <;> simp [List.getD, hi]

def Flags (b n : Nat) (l : List UInt8) (p : Nat → Bool) : Prop := ∀ i, i < n → cell b l i = if p i then 256 ^ b - 1 else 0

theorem flag_first {b : Nat} (hb : 0 < b) (p : Bool) : (if p then 256 ^ b - 1 else 0) % 256 % 2 = if p then 1 else 0 := by
  cases p
  · rfl
  · obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    simp only [ite_true]
    have := Nat.pow_pos (n := c) (show 0 < 256 by decide)
    rw [Nat.pow_succ]; omega

theorem first_byte {b : Nat} (hb : 0 < b) (l : List UInt8) (i : Nat) (h : i * b + b ≤ l.length) :
    Ir.nat ((l.drop (i * b)).take 1) = cell b l i % 256 := by
  have hl : ((l.drop (i * b)).take b).length = b := by rw [List.length_take, List.length_drop]; omega
  have hq : ((l.drop (i * b)).take 1) = ((l.drop (i * b)).take b).take 1 := by rw [List.take_take, Nat.min_eq_left (by omega)]
  rw [hq, cell]
  generalize (l.drop (i * b)).take b = c at *
  cases c with
  | nil => simp at hl; omega
  | cons x c =>
    have hx := x.toNat_lt
    show x.toNat + 256 * 0 = (x.toNat + 256 * Ir.nat c) % 256
    omega

section

variable {T : Ir.Types} {kr k ka kb : Ir.Key} {g : Bool} {s : Shape} {n : Nat}

theorem lanes_toBits {er : El} {p : Nat → Bool} {u : Nat} (hn : n ≤ u) (hr : Ir.Soft.shape T kr = ⟨er, 1⟩)
    (hk : Ir.Soft.shape T k = ⟨laneTy g s, n⟩) {a : List UInt8} (h : Flags s.bytes n a p) :
    Ir.Soft.lane T .maskToBits [kr, k] [.bits a] = .ok (Ir.bytes er.bytes (gather p u n).toNat) := by
  rw [lane_toBits hr hk, laneTy_bytes, gather_bits p hn, map_range_congr (g := p) fun i hi => ?_]
  rw [h i hi]
  cases p i <;> cases s <;> rfl

theorem lanes_select {e : El} {p : Nat → Bool} (hr : Ir.Soft.shape T kr = ⟨e, n⟩) (hm : Ir.Soft.shape T ka = ⟨laneTy g s, n⟩)
    (hb : Ir.Soft.shape T kb = ⟨e, n⟩) {c a b : List UInt8} (h : Flags s.bytes n c p) :
    Ir.Soft.lane T .maskSelect [kr, ka, kb, kb] [.bits c, .bits a, .bits b] =
      .ok (row n e.bytes fun i => if p i then cell e.bytes a i else cell e.bytes b i) := by
  rw [lane_select hr hm hb, laneTy_bytes]
  refine congrArg _ (row_congr fun i hi => ?_)
  rw [h i hi]
  cases p i <;> cases s <;> rfl

theorem row_cells {b : Nat} (hb : 0 < b) {l : List UInt8} (hl : l.length = n * b) : row n b (cell b l) = l := by
  refine (list_rows hb hl fun i hi => ?_).symm
  have h1 : i * b + b ≤ n * b := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
  have h2 : ((l.drop (i * b)).take b).length = b := by rw [List.length_take, List.length_drop]; omega
  have e := bytes_nat ((l.drop (i * b)).take b)
  rw [h2] at e
  exact e.symm

end

end Wasm.VecIr
