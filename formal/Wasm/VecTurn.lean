import Wasm.VecScan
import Wasm.VecWrapEach

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes

section

variable {R : Regs} {most N n : Nat} {pa pb pd : BitVec 32} {w : Value} {T : Ir.Types} {k : Ir.Key} {g : Bool} {s : Shape} {ls st : List Value} {m : Memory}

theorem amount_low (s : Shape) (g : Bool) (y : BitVec s.bits) : (num g y % (s.bits : Int)).toNat = y.toNat % s.bits := by
  have h1 : y.toNat = (num g y % ((2 ^ s.bits : Nat) : Int)).toNat := by
    have e := congrArg BitVec.toNat (ofInt_num g y)
    rw [BitVec.toNat_ofInt] at e
    exact e.symm
  have hd : (s.bits : Int) ∣ ((2 ^ s.bits : Nat) : Int) := Int.natCast_dvd_natCast.mpr (bits_dvd s)
  have h3 : (0 : Int) ≤ num g y % ((2 ^ s.bits : Nat) : Int) := Int.emod_nonneg _ (by have := Nat.two_pow_pos s.bits; omega)
  obtain ⟨t, ht⟩ : ∃ t : Nat, num g y % ((2 ^ s.bits : Nat) : Int) = t := ⟨_, (Int.toNat_of_nonneg h3).symm⟩
  rw [h1, ← Int.emod_emod_of_dvd (num g y) hd, ht, Int.toNat_natCast, ← Int.natCast_emod, Int.toNat_natCast]

def turned_ {w : Nat} (left : Bool) (x : BitVec w) (k : Nat) : BitVec w := if left then x <<< k ||| x >>> (w - k) else x >>> k ||| x <<< (w - k)

def rotOp (left : Bool) : IntBin := if left then .rotl else .rotr

theorem rotOp_eval {u : Nat} (left : Bool) (x y : BitVec u) : (rotOp left).eval x y = .ok (if left then x.rotateLeft (y.toNat % u) else x.rotateRight (y.toNat % u)) := by
  cases left <;> rfl

theorem whole_turn {u : Nat} (left : Bool) (x : BitVec u) (c : Nat) (h : c < u) : (if left then x.rotateLeft c else x.rotateRight c) = turned_ left x c := by
  unfold turned_
  cases left
  · simp only [Bool.false_eq_true, ite_false]
    rw [BitVec.rotateRight_def, Nat.mod_eq_of_lt h]
  · simp only [ite_true]
    rw [BitVec.rotateLeft_def, Nat.mod_eq_of_lt h]

theorem turned_bit {u : Nat} (left : Bool) (x : BitVec u) {c i : Nat} (h : c < u) (hi : i < u) :
    (turned_ left x c).getLsbD i = x.getLsbD (if left then (if i < c then u - c + i else i - c) else if i < u - c then c + i else i - (u - c)) := by
  unfold turned_
  cases left
  · simp only [Bool.false_eq_true, ite_false, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
    by_cases q : i < u - c
    · simp [q]
    · rw [BitVec.getLsbD_of_ge x (c + i) (by omega)]; simp [q]
  · simp only [ite_true, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
    by_cases q : i < c
    · simp [q]
    · rw [BitVec.getLsbD_of_ge x (u - c + i) (by omega)]; simp [q]

def ones (s : Shape) : BitVec 32 := match s with | .b8 => 0xff | _ => 0xffff
def copies (s : Shape) : BitVec 32 := match s with | .b8 => 0x01010101 | _ => 0x00010001

theorem copies_bit (hs : s = .b8 ∨ s = .b16) (x : BitVec s.bits) {j : Nat} (hj : j < 32) :
    ((x.setWidth 32 &&& ones s) * copies s).getLsbD j = x.getLsbD (j % s.bits) := by
  rcases hs with rfl | rfl
  · have hx : x.toNat < 2 ^ 8 := x.isLt
    have e : ((x.setWidth 32 &&& ones .b8) * copies .b8).toNat = 2 ^ 8 * (2 ^ 8 * (2 ^ 8 * x.toNat + x.toNat) + x.toNat) + x.toNat := by
      rw [BitVec.toNat_mul, BitVec.toNat_and, BitVec.toNat_setWidth, show (ones .b8).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
        show (copies .b8).toNat = 16843009 from rfl, Nat.mod_eq_of_lt (a := x.toNat) (by omega), Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (by omega)]
      omega
    show Nat.testBit _ j = Nat.testBit _ (j % 8)
    rw [e, Nat.testBit_two_pow_mul_add _ hx, Nat.testBit_two_pow_mul_add _ hx, Nat.testBit_two_pow_mul_add _ hx]
    repeat' split
    all_goals congr 1; omega
  · have hx : x.toNat < 2 ^ 16 := x.isLt
    have e : ((x.setWidth 32 &&& ones .b16) * copies .b16).toNat = 2 ^ 16 * x.toNat + x.toNat := by
      rw [BitVec.toNat_mul, BitVec.toNat_and, BitVec.toNat_setWidth, show (ones .b16).toNat = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
        show (copies .b16).toNat = 65537 from rfl, Nat.mod_eq_of_lt (a := x.toNat) (by omega), Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (by omega)]
      omega
    show Nat.testBit _ j = Nat.testBit _ (j % 16)
    rw [e, Nat.testBit_two_pow_mul_add _ hx]
    split
    all_goals congr 1; omega

theorem turn_index {b : Nat} (hb : b = 8 ∨ b = 16) (left : Bool) (c : Nat) {i : Nat} (hi : i < b) :
    (if left then (if i < c % 32 then 32 - c % 32 + i else i - c % 32) else if i < 32 - c % 32 then c % 32 + i else i - (32 - c % 32)) % b =
      if left then (if i < c % b then b - c % b + i else i - c % b) else if i < b - c % b then c % b + i else i - (b - c % b) := by
  have hr : c % 32 < 32 := Nat.mod_lt _ (by decide)
  rcases hb with rfl | rfl
  · rw [show c % 8 = c % 32 % 8 from (Nat.mod_mod_of_dvd c (by decide)).symm]
    generalize c % 32 = r at hr
    cases left <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> split <;> split <;> omega
  · rw [show c % 16 = c % 32 % 16 from (Nat.mod_mod_of_dvd c (by decide)).symm]
    generalize c % 32 = r at hr
    cases left <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> split <;> split <;> omega

theorem part_turn (hs : s = .b8 ∨ s = .b16) (left : Bool) (x : BitVec s.bits) (c : Nat) :
    (turned_ left ((x.setWidth 32 &&& ones s) * copies s) (c % 32)).setWidth s.bits = turned_ left x (c % s.bits) := by
  have hp := s.pos
  have hb : s.bits ≤ 32 := by rcases hs with rfl | rfl <;> decide
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and, turned_bit left _ (Nat.mod_lt _ (by decide)) (by omega), turned_bit left x (Nat.mod_lt _ hp) hi,
    copies_bit hs x (by have := Nat.mod_lt c (show 0 < 32 by decide); cases left <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> split <;> omega)]
  exact congrArg x.getLsbD (turn_index (by rcases hs with rfl | rfl; exact .inl rfl; exact .inr rfl) left c hi)

def rotCode (left : Bool) (s : Shape) (l : Nat) : List Instr :=
  match s with
  | .b32 => [.intBin .i32 (rotOp left)]
  | .b64 => [.intBin .i64 (rotOp left)]
  | s => [.localSet l, .i32Const (ones s), .intBin .i32 .and, .i32Const (copies s), .intBin .i32 .mul, .localGet l, .intBin .i32 (rotOp left)] ++ normCode false s

theorem rot32 (left : Bool) (x y : BitVec 32) (ls st : List Value) (m : Memory) : line most [.intBin .i32 (rotOp left)] ⟨ls, .i32 y :: .i32 x :: st, m⟩ =
    some ⟨ls, .i32 (if left then x.rotateLeft (y.toNat % 32) else x.rotateRight (y.toNat % 32)) :: st, m⟩ := by cases left <;> rfl

theorem small_rot (hs : s = .b8 ∨ s = .b16) (left : Bool) {l : Nat} (hl : l < ls.length) (x y : BitVec s.bits) :
    line most ([.localSet l, .i32Const (ones s), .intBin .i32 .and, .i32Const (copies s), .intBin .i32 .mul, .localGet l, .intBin .i32 (rotOp left)] ++ normCode false s)
      ⟨ls, .i32 (y.setWidth 32) :: .i32 (x.setWidth 32) :: st, m⟩ =
      some ⟨ls.set l (.i32 (y.setWidth 32)), .i32 ((turned_ left x (y.toNat % s.bits)).setWidth 32) :: st, m⟩ := by
  have hb : s ≠ .b64 := by rcases hs with rfl | rfl <;> decide
  have hy : (y.setWidth 32).toNat = y.toNat := by
    have h1 := y.isLt
    have h2 : 2 ^ s.bits ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by rcases hs with rfl | rfl <;> decide)
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  let r := (x.setWidth 32 &&& ones s) * copies s
  rw [line_append, line_cons (line_set hl), line_cons (c' := ⟨_, .i32 (ones s) :: .i32 (x.setWidth 32) :: st, m⟩) rfl,
    line_cons (c' := ⟨_, .i32 (x.setWidth 32 &&& ones s) :: st, m⟩) rfl, line_cons (c' := ⟨_, .i32 (copies s) :: .i32 (x.setWidth 32 &&& ones s) :: st, m⟩) rfl,
    line_cons (c' := ⟨_, .i32 r :: st, m⟩) rfl, line_cons (line_get (c := ⟨_, .i32 r :: st, m⟩) (List.getElem?_set_self hl)),
    rot32, Option.bind_some, norm_line (.inr ⟨rfl, hb, HEq.rfl⟩),
    whole_turn left r _ (Nat.mod_lt _ (by decide)), hy, part_turn hs]
  rfl

theorem rot_run (left : Bool) {l : Nat} (hf : Free R N l) (hh : Held R N pa w pd ls) (x y : Nat) :
    ∃ ls' v z, Held R N pa w pd ls' ∧ line most (rotCode left s l) ⟨ls, (laneLoad false s).value y :: (laneLoad false s).value x :: st, m⟩ = some ⟨ls', v :: st, m⟩ ∧
      (laneStore s).number v = some z ∧ z % 2 ^ s.bits = (turned_ left (BitVec.ofNat s.bits x) ((BitVec.ofNat s.bits y).toNat % s.bits)).toNat := by
  have sl : l < ls.length := by rw [hh.size]; exact hf.size
  have small : ∀ s : Shape, s = .b8 ∨ s = .b16 → rotCode left s l =
      [.localSet l, .i32Const (ones s), .intBin .i32 .and, .i32Const (copies s), .intBin .i32 .mul, .localGet l, .intBin .i32 (rotOp left)] ++ normCode false s := by
    rintro s (rfl | rfl) <;> rfl
  have part : ∀ s : Shape, s = .b8 ∨ s = .b16 → ∀ x y : BitVec s.bits, ∃ ls' v z, Held R N pa w pd ls' ∧
      line most (rotCode left s l) ⟨ls, .i32 (y.setWidth 32) :: .i32 (x.setWidth 32) :: st, m⟩ = some ⟨ls', v :: st, m⟩ ∧
      (laneStore s).number v = some z ∧ z % 2 ^ s.bits = (turned_ left x (y.toNat % s.bits)).toNat := by
    intro s hs x y
    have hb : s ≠ .b64 := by rcases hs with rfl | rfl <;> decide
    have hu : s.bits ≤ 32 := by rcases hs with rfl | rfl <;> decide
    refine ⟨_, _, _, hh.set hf _, by rw [small s hs, small_rot hs left sl x y], (wide32 hb).store _, low_same _ _ ?_⟩
    exact ext_low false hu _
  cases s
  · exact part .b8 (.inl rfl) _ _
  · exact part .b16 (.inr rfl) _ _
  · have e := rotOp_eval left (BitVec.ofNat 32 x) (BitVec.ofNat 32 y)
    rw [whole_turn left _ _ (Nat.mod_lt _ (by decide))] at e
    refine ⟨ls, _, _, hh, line_do rfl ((wide32 (s := .b32) (by decide)).bin most (rotOp left) _ _ _ st m e), (wide32 (s := .b32) (by decide)).store _, ?_⟩
    exact Nat.mod_eq_of_lt (BitVec.isLt _)
  · have e := rotOp_eval left (BitVec.ofNat 64 x) (BitVec.ofNat 64 y)
    rw [whole_turn left _ _ (Nat.mod_lt _ (by decide))] at e
    refine ⟨ls, _, _, hh, line_do rfl (wide64.bin most (rotOp left) _ _ _ st m e), wide64.store _, ?_⟩
    exact Nat.mod_eq_of_lt (BitVec.isLt _)

def rotLane (left : Bool) (R : Regs) (s : Shape) (l al j : Nat) : List Instr :=
  laneIn R.a (laneLoad false s) al s.bytes j ++ (laneIn R.b (laneLoad false s) al s.bytes j ++ rotCode left s l)

theorem rot_plain (left : Bool) (hk : Ir.Soft.shape T k = ⟨laneTy g s, n⟩) (hf : Fits R N n) {l : Nat} (hfl : Free R N l)
    (ha : Room m pa pd (n * s.bytes) (n * s.bytes)) (hb : Room m pb pd (n * s.bytes) (n * s.bytes)) {al ar : Nat} (hl : Held R N pa (.i32 pb) pd ls) :
    ∃ ls' m' bs, Held R N pa (.i32 pb) pd ls' ∧
      line most ((List.range n).flatMap fun j => rotLane left R s l al j ++ laneOut R (laneStore s) ar s.bytes j) ⟨ls, st, m⟩ = some ⟨ls', st, m'⟩ ∧ m.Wrote m' pd.toNat bs ∧
      Ir.Soft.lane T (if left then .vecRotl else .vecRotr) [k, k, k] [.bits (m.slice pa.toNat (n * s.bytes)), .bits (m.slice pb.toNat (n * s.bytes))] = .ok bs := by
  let A := cell s.bytes (m.slice pa.toNat (n * s.bytes))
  let B := cell s.bytes (m.slice pb.toNat (n * s.bytes))
  obtain ⟨ls', h1, h2⟩ := calc_line (most := most) (st := st) (m := m) (ar := ar) (calc_ := rotLane left R s l al)
    (f := fun i => (turned_ left (BitVec.ofNat s.bits (A i)) ((BitVec.ofNat s.bits (B i)).toNat % s.bits)).toNat) (laneStore_bytes s) hf.t ha.d (fun j hj ls hh => by
      obtain ⟨ls', v, z, r1, r2, r3, r4⟩ := rot_run (most := most) (st := st) (s := s)
        (m := m.puts pd.toNat s.bytes (fun i => (turned_ left (BitVec.ofNat s.bits (A i)) ((BitVec.ofNat s.bits (B i)).toNat % s.bits)).toNat) j) left hfl hh (A j) (B j)
      refine ⟨ls', v, z, r1, ?_, r3, ?_⟩
      · unfold rotLane
        rw [line_append, laneIn_line hh.a (laneLoad_bytes false s) hj ha.a (ha.apart.part (Nat.le_of_lt hj)), Option.bind_some, line_append,
          laneIn_line hh.b (laneLoad_bytes false s) hj hb.a (hb.apart.part (Nat.le_of_lt hj)), Option.bind_some]
        exact r2
      · rw [octet_pow, r4, Nat.mod_eq_of_lt (BitVec.isLt _)]) hl
  refine ⟨ls', _, _, h1, h2, m.puts_wrote _ n (bytes_pos s) _, ?_⟩
  rw [lane_cell2 (f := Ir.Soft.total (laneTy g s) (if left then .rotl else .rotr)) (by cases left <;> rfl) hk hk hk, laneTy_bytes]
  refine congrArg _ (row_congr fun i _ => ?_)
  rw [← cell_word s (m.slice pa.toNat (n * s.bytes)) i, ← cell_word s (m.slice pb.toNat (n * s.bytes)) i]
  exact (total_rot s.pos g left _ _ (amount_low s g _).symm)

end

end Wasm.VecIr
