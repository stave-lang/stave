import Wasm.VecBits

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes
open Ir (LaneOp TrapKind Val)
open Ir.Soft (El)

theorem bytes_pos (s : Shape) : 0 < s.bytes := by cases s <;> decide

theorem groups_octets {s : Shape} {L : List Nat} (h : ∀ i, i < s.count → L.getD i 0 < 2 * s.count) : groups s (octets s L) L = true := by
  unfold groups
  rw [List.all_eq_true]
  intro i hi
  rw [List.mem_range] at hi
  rw [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨h i hi, ?_⟩
  rw [List.all_eq_true]
  intro k hk
  rw [List.mem_range] at hk
  have hb := bytes_pos s
  have h1 : i * s.bytes + k < 16 := by
    have h2 : i * s.bytes + s.bytes ≤ s.count * s.bytes := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
    have := s.span
    omega
  have h3 : (i * s.bytes + k) / s.bytes = i := by
    rw [Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt hk, Nat.add_zero]
  have h4 : (i * s.bytes + k) % s.bytes = k := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
  rw [beq_iff_eq, octets, getD_range h1, h3, h4]

theorem at_octets {s : Shape} {L : List Nat} (h : ∀ i, i < s.count → L.getD i 0 < 2 * s.count) (a b : BitVec 128) {i : Nat}
    (hi : i < s.count) :
    at_ s (Vec.shuffled (octets s L) a b) i = if L.getD i 0 < s.count then at_ s a (L.getD i 0) else at_ s b (L.getD i 0 - s.count) :=
  at_shuffled (groups_octets h) a b hi

theorem flat_get {α : Type} (d : α) (n : Nat) (hn : 0 < n) : ∀ (L : List (List α)) (i : Nat), (∀ c, c ∈ L → c.length = n) →
    L.flatten.getD i d = (L.getD (i / n) []).getD (i % n) d
  | [], i, _ => by simp
  | c :: L, i, h => by
    have hc := h c List.mem_cons_self
    rw [List.flatten_cons, getD_app, hc]
    split
    · rename_i hi
      rw [Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]; rfl
    · rename_i hi
      have e : i = (i - n) + n := by omega
      rw [flat_get d n hn L (i - n) fun c hc => h c (List.mem_cons_of_mem _ hc)]
      conv => rhs; rw [e, Nat.add_div_right _ hn, Nat.add_mod_right]
      rfl

theorem swap_get {n : Nat} (l : List Bool) (hl : l.length = 8 * n) {i : Nat} (hi : i < 8 * n) :
    ((Ir.chunks l).reverse.flatten).getD i false = l.getD ((n - 1 - i / 8) * 8 + i % 8) false := by
  have hr : (Ir.chunks l).reverse = (List.range n).map fun j => (l.drop (8 * (n - 1 - j))).take 8 := by
    unfold Ir.chunks
    rw [hl, Nat.mul_div_cancel_left _ (by decide)]
    apply List.ext_getElem
    · simp
    · intro j h1 h2
      simp only [List.length_reverse, List.length_map, List.length_range] at h1
      simp [List.getElem_reverse]
  have hq : i / 8 < n := by omega
  rw [hr, flat_get false 8 (by decide)]
  · rw [show ((List.range n).map fun j => (l.drop (8 * (n - 1 - j))).take 8).getD (i / 8) [] = (l.drop (8 * (n - 1 - i / 8))).take 8 by
      simp [List.getD, hq]]
    rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (Nat.mod_lt _ (by decide)), List.getElem?_drop, ← List.getD_eq_getElem?_getD,
      Nat.mul_comm 8]
  · intro c hc
    rw [List.mem_map] at hc
    obtain ⟨j, hj, rfl⟩ := hc
    rw [List.mem_range] at hj
    rw [List.length_take, List.length_drop, hl]
    omega

def swapped (s : Shape) : List Nat := (List.range 16).map fun i => i / s.bytes * s.bytes + (s.bytes - 1 - i % s.bytes)

theorem at_swapped (s : Shape) (v : BitVec 128) {i k : Nat} (hi : i < s.count) (hk : k < s.bits) :
    (at_ s (Vec.shuffled (swapped s) v v) i).getLsbD k = (at_ s v i).getLsbD ((s.bytes - 1 - k / 8) * 8 + k % 8) := by
  have hb := bytes_pos s
  have ho := s.octets
  have hq : k / 8 < s.bytes := by omega
  have h1 : i * s.bytes + k / 8 < 16 := by
    have h2 : i * s.bytes + s.bytes ≤ s.count * s.bytes := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
    have := s.span
    omega
  have h3 : (i * s.bytes + k / 8) / s.bytes = i := by
    rw [Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt hq, Nat.add_zero]
  have h4 : (i * s.bytes + k / 8) % s.bytes = k / 8 := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hq]
  have h5 : i * s.bytes + (s.bytes - 1 - k / 8) < 16 := by
    have h2 : i * s.bytes + s.bytes ≤ s.count * s.bytes := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
    have := s.span
    omega
  rw [byte_bit s _ i k hk, byte_bit s v i _ (by omega), Vec.shuffled, at_of .b8 _ h1, swapped, getD_range h1, h3, h4, ite_eq_left h5,
    show ((s.bytes - 1 - k / 8) * 8 + k % 8) / 8 = s.bytes - 1 - k / 8 by omega,
    show ((s.bytes - 1 - k / 8) * 8 + k % 8) % 8 = k % 8 by omega]

theorem total_swap (s : Shape) (g : Bool) (x b y : BitVec s.bits)
    (h : ∀ j, j < s.bits → y.getLsbD j = x.getLsbD ((s.bytes - 1 - j / 8) * 8 + j % 8)) :
    Ir.Soft.total (.int (tyOf g s.bits)) .bswap x.toNat b.toNat = y.toNat := by
  rw [total_of s.pos g _ (by decide) (by decide)]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have ho := s.octets
  simp only [Ir.Total.int]
  rw [map_bits g (fun l => (Ir.chunks l).reverse.flatten) x j hj, swap_get (n := s.bytes) _ (by rw [bits_len, ho]) (by omega), bits_get,
    decide_eq_true (by omega), Bool.true_and, h j hj]
  rfl

theorem cell_byte (v : BitVec 128) {i : Nat} (hi : i < 16) : cell 1 (bytesOf v) i = (at_ .b8 v i).toNat := cell_of .b8 v hi

theorem splat_exec32 (s : Shape) (hs : s ≠ .b64) (x : BitVec 32) (st : List Value) (m : Memory) :
    (VecOp.splat s).exec (.i32 x :: st) m = .ok (.v128 (splat s (x.setWidth _)) :: st) m := by
  cases s <;> first | exact absurd rfl hs | rfl

theorem splat_exec64 (x : BitVec 64) (st : List Value) (m : Memory) :
    (VecOp.splat .b64).exec (.i64 x :: st) m = .ok (.v128 (splat .b64 x) :: st) m := rfl

section

variable {T : Ir.Types} {kr k ka kb : Ir.Key} {g : Bool} {s : Shape}

theorem bswap_sound (hk : Ir.Soft.shape T k = ⟨laneTy g s, s.count⟩) (a : BitVec 128) :
    Ir.Soft.lane T .vecBswap [k, k] [.bits (bytesOf a)] = .ok (bytesOf ((Term.shuffle (swapped s) (.arg 0) (.arg 0)).eval (two a a))) := by
  refine int1 rfl hk hk fun i hi => ?_
  rw [laneTy, show (0 : Nat) = (0 : BitVec s.bits).toNat by simp]
  exact total_swap s g (at_ s a i) _ _ fun j hj => at_swapped s a hi hj

theorem bswap_byte (hk : Ir.Soft.shape T k = ⟨laneTy g .b8, 16⟩) (a : BitVec 128) :
    Ir.Soft.lane T .vecBswap [k, k] [.bits (bytesOf a)] = .ok (bytesOf a) := by
  rw [bswap_sound (s := .b8) hk]
  congr 2
  show Vec.shuffled (swapped .b8) a a = a
  apply eq_of .b8
  intro i hi
  have hi16 : i < 16 := hi
  rw [Vec.shuffled, at_of .b8 _ hi, swapped, getD_range hi16]
  simp only [Shape.bytes, Nat.div_one, Nat.mul_one, Nat.mod_one]
  rw [ite_eq_left (show i + (1 - 1 - 0) < 16 from hi)]
  rfl

theorem permute_sound {e : El} (he : e.bytes = s.bytes) (hr : Ir.Soft.shape T kr = ⟨e, s.count⟩) (ha : Ir.Soft.shape T ka = ⟨e, s.count⟩)
    (ks : List Ir.Key) (a : BitVec 128) (ix : Nat → Nat) (hx : ∀ i, i < s.count → ix i < s.count) :
    Ir.Soft.lane T .vecPermute (kr :: ka :: ks) (.bits (bytesOf a) :: (List.range s.count).map fun i => .int (ix i)) =
      .ok (bytesOf ((Term.shuffle (octets s ((List.range s.count).map ix)) (.arg 0) (.const 0)).eval (two a a))) := by
  rw [lane_permute hr ha ks _ ix hx, he]
  refine congrArg _ (row_of s fun i hi => ?_)
  have hl := fun i (hi : i < s.count) => getD_range hi ix 0
  rw [cell_of s a (hx i hi)]
  show _ = (at_ s (Vec.shuffled _ a 0) i).toNat
  rw [at_octets (fun i hi => by rw [hl i hi]; have := hx i hi; omega) a 0 hi, hl i hi, ite_eq_left (hx i hi)]

theorem splat_sound (hr : Ir.Soft.shape T kr = ⟨laneTy g s, s.count⟩) (x : Val) (hx : ∀ bs, x ≠ .bits bs) :
    Ir.Soft.lane T .vecSplat [kr, ka] [x] = .ok (bytesOf (splat s (BitVec.ofInt _ x.toInt))) := by
  rw [lane_splat hr x hx, ← laneTy_int, laneTy_bytes]
  refine congrArg _ (row_of s fun i hi => ?_)
  rw [at_splat s _ hi, rep_eq]

theorem extract_sound {e : El} (he : e.bytes = s.bytes) (hr : Ir.Soft.shape T kr = ⟨e, 1⟩) (ha : Ir.Soft.shape T ka = ⟨e, s.count⟩)
    (a : BitVec 128) (n : Nat) (hn : n < s.count) :
    Ir.Soft.lane T .vecExtract [kr, ka, kb] [.bits (bytesOf a), .int n] = .ok (Ir.bytes s.bytes (at_ s a n).toNat) := by
  rw [lane_extract hr ha _ _ (by simpa using hn), he, Int.toNat_natCast, cell_of s a hn]

theorem lookup_sound {e eb : El} (he : e.bytes = 1) (hb : eb.bytes = 1) (hr : Ir.Soft.shape T kr = ⟨e, 16⟩) (ha : Ir.Soft.shape T ka = ⟨e, 16⟩)
    (hi : Ir.Soft.shape T kb = ⟨eb, 16⟩) (a b : BitVec 128) :
    Ir.Soft.lane T .vecLookup [kr, ka, kb] [.bits (bytesOf a), .bits (bytesOf b)] =
      .ok (bytesOf ((Term.op2 .swizzle (.arg 0) (.arg 1)).eval (two a b))) := by
  rw [lane_lookup hr ha hi, he, hb]
  refine congrArg _ (row_of .b8 fun i hi => ?_)
  rw [show ((Term.op2 .swizzle (.arg 0) (.arg 1)).eval (two a b)) = of .b8 fun i => if (at_ .b8 b i).toNat < 16 then
    at_ .b8 a (at_ .b8 b i).toNat else 0 from rfl, at_of .b8 _ hi, cell_byte b hi]
  split
  · rename_i h; exact cell_byte a h
  · rfl

def idx16 : BitVec Shape.b8.bits := 0x8f#8

theorem byte_and (x : BitVec 8) : (x &&& 0x8f#8).toNat = x.toNat % 16 + if x.toNat.testBit 7 then 128 else 0 := by
  revert x; decide

theorem byte_idx (x : BitVec Shape.b8.bits) : (x &&& idx16).toNat = x.toNat % 16 + if x.toNat.testBit 7 then 128 else 0 := byte_and x

theorem lookup16_sound {e : El} (he : e.bytes = 1) (hr : Ir.Soft.shape T kr = ⟨e, 16⟩) (ha : Ir.Soft.shape T ka = ⟨e, 16⟩) (a b : BitVec 128) :
    Ir.Soft.lane T .vecLookup16 [kr, ka, ka] [.bits (bytesOf a), .bits (bytesOf b)] =
      .ok (bytesOf ((Term.op2 .swizzle (.arg 0) (.op2 .and (.arg 1) (.const (splat .b8 idx16)))).eval (two a b))) := by
  rw [lane_lookup16 hr ha (by decide), he]
  refine congrArg _ (row_of .b8 fun i hi => ?_)
  have hi16 : i < 16 := hi
  rw [show ((Term.op2 .swizzle (.arg 0) (.op2 .and (.arg 1) (.const (splat .b8 idx16)))).eval (two a b)) = of .b8 fun i =>
    if (at_ .b8 (b &&& splat .b8 idx16) i).toNat < 16 then at_ .b8 a (at_ .b8 (b &&& splat .b8 idx16) i).toNat else 0 from rfl,
    at_of .b8 _ hi, cell_byte b hi, at_and, at_splat .b8 _ hi]
  have h := byte_idx (at_ .b8 b i)
  rw [h]
  cases ht : (at_ .b8 b i).toNat.testBit 7
  · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
    have hm : (at_ .b8 b i).toNat % 16 < 16 := Nat.mod_lt _ (by decide)
    rw [ite_eq_left hm, show i / 16 * 16 + (at_ .b8 b i).toNat % 16 = (at_ .b8 b i).toNat % 16 by omega]
    exact cell_byte a hm
  · simp only [ite_true]
    rw [ite_eq_right (by omega)]
    rfl

end

end Wasm.VecIr
