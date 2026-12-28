import Wasm.VecEach

set_option autoImplicit false

namespace Wasm

namespace Memory

theorem put_append (l r : List UInt8) : ∀ (m : Memory) (a : Nat), m.put a (l ++ r) = (m.put a l).put (a + l.length) r := by
  induction l with
  | nil => intro m a; rfl
  | cons x l ih =>
    intro m a
    rw [List.cons_append, put, put, ih, List.length_cons, Nat.add_assoc, Nat.add_comm 1]

theorem put_take (m : Memory) (a : Nat) (l : List UInt8) (i k : Nat) (h : i ≤ l.length) :
    (m.put a (l.take i)).put (a + i) ((l.drop i).take k) = m.put a (l.take (i + k)) := by
  rw [List.take_add, put_append, List.length_take, Nat.min_eq_left h]

theorem slice_put_out {m : Memory} {a p k : Nat} {bs : List UInt8} (h : p + k ≤ a ∨ a + bs.length ≤ p) : (m.put a bs).slice p k = m.slice p k := by
  refine slice_ext (slice_len m p k) fun i hi => ?_
  rw [slice_get m p k hi, get_put]
  split
  · rw [List.getElem?_eq_none (by omega)]; rfl
  · rfl

end Memory

namespace VecIr

open Lanes
open Ir (LaneOp TrapKind)
open Ir.Soft (El)

def copyCode (d a len : Nat) : List Instr := [.localGet d, .localGet a, .i32Const (BitVec.ofNat 32 len), .memoryCopy]

section

variable {most n : Nat} {pa pb pd : BitVec 32} {T : Ir.Types} {k kr : Ir.Key} {s : Shape} {ls st : List Value} {m : Memory}

theorem copy_line {d a len : Nat} (hd : ls[d]? = some (.i32 pd)) (ha : ls[a]? = some (.i32 pa)) (hn : len < 2 ^ 32)
    (h1 : pa.toNat + len ≤ m.size) (h2 : pd.toNat + len ≤ m.size) :
    line most (copyCode d a len) ⟨ls, st, m⟩ = some ⟨ls, st, m.put pd.toNat (m.slice pa.toNat len)⟩ := by
  unfold copyCode
  rw [line_cons (line_get (c := ⟨ls, st, m⟩) hd), line_cons (line_get (c := ⟨ls, _, m⟩) ha),
    line_cons (c' := ⟨ls, .i32 (BitVec.ofNat 32 len) :: .i32 pa :: .i32 pd :: st, m⟩) rfl]
  have e : (BitVec.ofNat 32 len).toNat = len := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  refine line_plain ?_ (by intro x h; cases h) (by intro x h; cases h) (by intro x h; cases h)
  simp only [plain, e]
  rw [ite_eq_left ⟨h1, h2⟩]

theorem same_plain {o : LaneOp} (ho : o = .vecBitcast ∨ o = .vecSplit) {d a len : Nat} (hd : ls[d]? = some (.i32 pd)) (ha : ls[a]? = some (.i32 pa))
    (hn : len < 2 ^ 32) (h1 : pa.toNat + len ≤ m.size) (h2 : pd.toNat + len ≤ m.size) (ks : List Ir.Key) :
    ∃ m' bs, line most (copyCode d a len) ⟨ls, st, m⟩ = some ⟨ls, st, m'⟩ ∧ m.Wrote m' pd.toNat bs ∧
      Ir.Soft.lane T o ks [.bits (m.slice pa.toNat len)] = .ok bs :=
  ⟨_, _, copy_line hd ha hn h1 h2, m.put_wrote _ _, lane_same ho _ ks⟩

theorem row_join {b : Nat} (hb : 0 < b) {l r : List UInt8} (hl : l.length = n * b) (hr : r.length = n * b) :
    row (n + n) b (fun i => if i < n then cell b l i else cell b r (i - n)) = l ++ r := by
  refine (list_rows hb (by rw [List.length_append, hl, hr, Nat.add_mul]) fun i hi => ?_).symm
  have hk : ∀ {l : List UInt8} {i : Nat}, l.length = n * b → i < n → (l.drop (i * b)).take b = Ir.bytes b (cell b l i) := by
    intro l i hl hi
    have h1 : i * b + b ≤ n * b := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
    have h2 : ((l.drop (i * b)).take b).length = b := by rw [List.length_take, List.length_drop]; omega
    have e := bytes_nat ((l.drop (i * b)).take b)
    rw [h2] at e
    exact e.symm
  split
  · rename_i h
    have h1 : i * b + b ≤ n * b := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h
    rw [← hk hl h, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega)]
  · rename_i h
    have h1 : n * b ≤ i * b := Nat.mul_le_mul_right _ (by omega)
    rw [← hk hr (by omega), List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hl, Nat.sub_mul]

theorem join_plain {g : Bool} {d a b : Nat} (hr : Ir.Soft.shape T kr = ⟨laneTy g s, n + n⟩) (hk : Ir.Soft.shape T k = ⟨laneTy g s, n⟩)
    (hd : ls[d]? = some (.i32 pd)) (ha : ls[a]? = some (.i32 pa)) (hb : ls[b]? = some (.i32 pb)) (hn : n * s.bytes < 2 ^ 32) {q : BitVec 32}
    {code : List Instr} (hq : q.toNat = pd.toNat + n * s.bytes)
    (hcode : ∀ m, line most code ⟨ls, st, m⟩ = some ⟨ls, .i32 q :: st, m⟩)
    (h1 : pa.toNat + n * s.bytes ≤ m.size) (h2 : pd.toNat + (n + n) * s.bytes ≤ m.size) (h3 : pb.toNat + n * s.bytes ≤ m.size)
    (hbd : Apart pb.toNat (n * s.bytes) pd.toNat (n * s.bytes)) :
    ∃ m' bs, line most (copyCode d a (n * s.bytes) ++ code ++ [.localGet b, .i32Const (BitVec.ofNat 32 (n * s.bytes)), .memoryCopy]) ⟨ls, st, m⟩ =
        some ⟨ls, st, m'⟩ ∧ m.Wrote m' pd.toNat bs ∧
      Ir.Soft.lane T .vecJoin [kr, k, k] [.bits (m.slice pa.toNat (n * s.bytes)), .bits (m.slice pb.toNat (n * s.bytes))] = .ok bs := by
  rw [Nat.add_mul] at h2
  have e : (BitVec.ofNat 32 (n * s.bytes)).toNat = n * s.bytes := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  have hla := Memory.slice_len m pa.toNat (n * s.bytes)
  have hs : (m.put pd.toNat (m.slice pa.toNat (n * s.bytes))).slice pb.toNat (n * s.bytes) = m.slice pb.toNat (n * s.bytes) :=
    Memory.slice_put_out (by rw [hla]; exact hbd)
  refine ⟨m.put pd.toNat (m.slice pa.toNat (n * s.bytes) ++ m.slice pb.toNat (n * s.bytes)), _, ?_, m.put_wrote _ _, ?_⟩
  · rw [line_append, line_append, copy_line hd ha hn h1 (by omega), Option.bind_some, hcode, Option.bind_some,
      line_cons (line_get (c := ⟨ls, _, _⟩) hb),
      line_cons (c' := ⟨ls, .i32 (BitVec.ofNat 32 (n * s.bytes)) :: .i32 pb :: .i32 q :: st, m.put pd.toNat (m.slice pa.toNat (n * s.bytes))⟩) rfl]
    refine line_plain ?_ (by intro x h; cases h) (by intro x h; cases h) (by intro x h; cases h)
    simp only [plain, e]
    rw [ite_eq_left (by rw [Memory.put_size]; omega), hs, Memory.put_append, hla, hq]
  · rw [lane_join hr hk, laneTy_bytes, row_join (bytes_pos s) (Memory.slice_len _ _ _) (Memory.slice_len _ _ _)]

def fillCode (d v len : Nat) : List Instr := [.localGet d, .i32Const (BitVec.ofNat 32 v), .i32Const (BitVec.ofNat 32 len), .memoryFill]

theorem fill_line {d v len : Nat} (hd : ls[d]? = some (.i32 pd)) (hn : len < 2 ^ 32) (hv : v < 2 ^ 32) (h : pd.toNat + len ≤ m.size) :
    line most (fillCode d v len) ⟨ls, st, m⟩ = some ⟨ls, st, m.put pd.toNat (List.replicate len (UInt8.ofNat v))⟩ := by
  unfold fillCode
  rw [line_cons (line_get (c := ⟨ls, st, m⟩) hd),
    line_cons (c' := ⟨ls, .i32 (BitVec.ofNat 32 v) :: .i32 pd :: st, m⟩) rfl,
    line_cons (c' := ⟨ls, .i32 (BitVec.ofNat 32 len) :: .i32 (BitVec.ofNat 32 v) :: .i32 pd :: st, m⟩) rfl]
  have e : (BitVec.ofNat 32 len).toNat = len := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  have e' : (BitVec.ofNat 32 v).toNat = v := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
  refine line_plain ?_ (by intro x h; cases h) (by intro x h; cases h) (by intro x h; cases h)
  simp only [plain, e, e']
  rw [ite_eq_left h]

theorem row_same (n b : Nat) (hb : 0 < b) (x : UInt8) {f : Nat} (hf : Ir.bytes b f = List.replicate b x) :
    row n b (fun _ => f) = List.replicate (n * b) x := by
  refine (list_rows hb (by simp) fun i hi => ?_).symm
  have h1 : i * b + b ≤ n * b := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
  rw [hf, List.drop_replicate, List.take_replicate, Nat.min_eq_left (by omega)]

theorem maskFill_plain (all : Bool) {d : Nat} (hr : Ir.Soft.shape T kr = ⟨laneTy false s, n⟩) (hd : ls[d]? = some (.i32 pd)) (hn : n * s.bytes < 2 ^ 32)
    (h : pd.toNat + n * s.bytes ≤ m.size) :
    ∃ m' bs, line most (fillCode d (if all then 255 else 0) (n * s.bytes)) ⟨ls, st, m⟩ = some ⟨ls, st, m'⟩ ∧ m.Wrote m' pd.toNat bs ∧
      Ir.Soft.lane T (if all then .maskAll else .maskNone) [kr] [] = .ok bs := by
  refine ⟨_, _, fill_line hd hn (by cases all <;> decide) h, m.put_wrote _ _, ?_⟩
  cases all
  · simp only [Bool.false_eq_true, ite_false]
    rw [lane_maskNone hr, laneTy_bytes, row_same n s.bytes (bytes_pos s) 0 (by cases s <;> decide)]; rfl
  · simp only [ite_true]
    rw [lane_maskAll hr, laneTy_bytes, row_same n s.bytes (bytes_pos s) 255 (by cases s <;> decide)]; rfl

end

def bitsLane (a c : Nat) (long : Bool) (b j : Nat) : List Instr :=
  [.localGet c, .localGet a, .load .u8 ⟨0, j * b⟩, .i32Const 1, .intBin .i32 .and] ++ (if long then [.cvt .extendU] else []) ++
    ((if j = 0 then [] else if long then [.i64Const (BitVec.ofNat 64 j), .intBin .i64 .shl] else [.i32Const (BitVec.ofNat 32 j), .intBin .i32 .shl]) ++
      [.intBin (if long then .i64 else .i32) .or, .localSet c])

def bitsCode (a c : Nat) (long : Bool) (b n : Nat) : List Instr :=
  [if long then .i64Const 0 else .i32Const 0, .localSet c] ++ (List.range n).flatMap (bitsLane a c long b)

def packed (long : Bool) (p : Nat → Bool) (n : Nat) : Value := if long then .i64 (gather p 64 n) else .i32 (gather p 32 n)

section

variable {most n : Nat} {pa : BitVec 32} {ls st : List Value} {m : Memory}

theorem mask_bit {b i : Nat} (hb : 0 < b) {l : List UInt8} {p : Nat → Bool} (hl : l.length = n * b) (h : Flags b n l p) (hi : i < n) :
    (BitVec.ofNat 8 (Ir.nat ((l.drop (i * b)).take 1))).setWidth 32 &&& 1 = if p i then 1 else 0 := by
  have h1 : i * b + b ≤ n * b := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
  rw [first_byte hb l i (by omega), h i hi]
  have hf := flag_first hb (p i)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (1 : BitVec 32).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  obtain ⟨q, hq⟩ : ∃ q, q = (if p i = true then 256 ^ b - 1 else 0) := ⟨_, rfl⟩
  rw [← hq] at hf ⊢
  clear hq
  revert hf
  cases p i <;> intro hf
  · simp only [Bool.false_eq_true, ite_false] at hf ⊢
    show q % 256 % 256 % 4294967296 % 2 = 0
    omega
  · simp only [ite_true] at hf ⊢
    show q % 256 % 256 % 4294967296 % 2 = 1
    omega

theorem bitsLane_line {a c b : Nat} (long : Bool) (hb : 0 < b) (hac : a ≠ c) (hc : c < ls.length) (ha : ls[a]? = some (.i32 pa))
    (hs : pa.toNat + n * b ≤ m.size) {p : Nat → Bool} (hp : Flags b n (m.slice pa.toNat (n * b)) p) {j : Nat} (hj : j < n)
    (hn : n ≤ if long then 64 else 32) :
    line most (bitsLane a c long b j) ⟨ls.set c (packed long p j), st, m⟩ = some ⟨ls.set c (packed long p (j + 1)), st, m⟩ := by
  have h1 : j * b + b ≤ n * b := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
  have hload : m.load (pa.toNat + j * b) LoadOp.u8.bytes = some (Ir.nat (((m.slice pa.toNat (n * b)).drop (j * b)).take 1)) := by
    rw [Memory.slice_part m _ (by omega)]
    exact ite_eq_left (by simp only [LoadOp.bytes]; omega)
  have hbit := mask_bit hb (Memory.slice_len m _ _) hp hj
  have hc' : c < (ls.set c (packed long p j)).length := by rw [List.length_set]; exact hc
  unfold bitsLane
  rw [line_append, line_append, line_cons (line_get (c := ⟨_, st, m⟩) (v := packed long p j) (by rw [List.getElem?_set_self hc])),
    line_cons (line_get (c := ⟨_, _, m⟩) (v := .i32 pa) (by rw [List.getElem?_set_ne hac.symm]; exact ha)),
    line_cons (line_load (ma := ⟨0, j * b⟩) hload)]
  rw [line_cons (c' := ⟨_, .i32 1 :: LoadOp.u8.value (Ir.nat (((m.slice pa.toNat (n * b)).drop (j * b)).take 1)) :: packed long p j :: st, m⟩) rfl]
  have h2 : line most [.intBin .i32 .and] ⟨ls.set c (packed long p j),
      .i32 1 :: LoadOp.u8.value (Ir.nat (((m.slice pa.toNat (n * b)).drop (j * b)).take 1)) :: packed long p j :: st, m⟩ =
      some ⟨ls.set c (packed long p j), .i32 (if p j then 1 else 0) :: packed long p j :: st, m⟩ := by
    rw [← hbit]; rfl
  rw [h2, Option.bind_some]
  cases long
  · simp only [Bool.false_eq_true, ite_false] at hn ⊢
    have h3 : line most (if j = 0 then [] else [.i32Const (BitVec.ofNat 32 j), .intBin .i32 .shl])
        ⟨ls.set c (packed false p j), .i32 (if p j then 1 else 0) :: packed false p j :: st, m⟩ =
        some ⟨ls.set c (packed false p j), .i32 ((if p j then (1 : BitVec 32) else 0) <<< j) :: packed false p j :: st, m⟩ := by
      split
      · rename_i h0; subst h0; simp only [line, BitVec.shiftLeft_zero]
      · have e : (BitVec.ofNat 32 j).toNat % 32 = j := by rw [BitVec.toNat_ofNat]; omega
        simp only [line, one, plain, IntBin.eval, Option.bind_some, e]
    rw [show line most [] (_ : Cfg) = some _ from rfl, Option.bind_some, line_append, h3, Option.bind_some,
      line_cons (c' := ⟨ls.set c (packed false p j), packed false p (j + 1) :: st, m⟩) rfl, line_set hc', List.set_set]
  · simp only [ite_true] at hn ⊢
    have h0 : line most [.cvt .extendU] ⟨ls.set c (packed true p j), .i32 (if p j then 1 else 0) :: packed true p j :: st, m⟩ =
        some ⟨ls.set c (packed true p j), .i64 (if p j then 1 else 0) :: packed true p j :: st, m⟩ := by
      cases p j <;> rfl
    have h3 : line most (if j = 0 then [] else [.i64Const (BitVec.ofNat 64 j), .intBin .i64 .shl])
        ⟨ls.set c (packed true p j), .i64 (if p j then 1 else 0) :: packed true p j :: st, m⟩ =
        some ⟨ls.set c (packed true p j), .i64 ((if p j then (1 : BitVec 64) else 0) <<< j) :: packed true p j :: st, m⟩ := by
      split
      · rename_i h0; subst h0; simp only [line, BitVec.shiftLeft_zero]
      · have e : (BitVec.ofNat 64 j).toNat % 64 = j := by rw [BitVec.toNat_ofNat]; omega
        simp only [line, one, plain, IntBin.eval, Option.bind_some, e]
    rw [h0, Option.bind_some, line_append, h3, Option.bind_some,
      line_cons (c' := ⟨ls.set c (packed true p j), packed true p (j + 1) :: st, m⟩) rfl, line_set hc', List.set_set]

theorem toBits_plain {T : Ir.Types} {kr k : Ir.Key} {er : El} {g : Bool} {s : Shape} {a c : Nat} (long : Bool)
    (hr : Ir.Soft.shape T kr = ⟨er, 1⟩) (hk : Ir.Soft.shape T k = ⟨laneTy g s, n⟩) (hac : a ≠ c) (hc : c < ls.length)
    (ha : ls[a]? = some (.i32 pa)) (hs : pa.toNat + n * s.bytes ≤ m.size) {p : Nat → Bool}
    (hp : Flags s.bytes n (m.slice pa.toNat (n * s.bytes)) p) (hn : n ≤ if long then 64 else 32) :
    line most (bitsCode a c long s.bytes n) ⟨ls, st, m⟩ = some ⟨ls.set c (packed long p n), st, m⟩ ∧
      Ir.Soft.lane T .maskToBits [kr, k] [.bits (m.slice pa.toNat (n * s.bytes))] =
        .ok (Ir.bytes er.bytes (if long then (gather p 64 n).toNat else (gather p 32 n).toNat)) := by
  constructor
  · unfold bitsCode
    have h0 : line most [if long then .i64Const 0 else .i32Const 0, .localSet c] ⟨ls, st, m⟩ = some ⟨ls.set c (packed long p 0), st, m⟩ := by
      cases long
      · rw [line_cons (c' := ⟨ls, packed false p 0 :: st, m⟩) rfl]; exact line_set hc
      · rw [line_cons (c' := ⟨ls, packed true p 0 :: st, m⟩) rfl]; exact line_set hc
    rw [line_append, h0, Option.bind_some]
    have key : ∀ i, i ≤ n → line most ((List.range i).flatMap (bitsLane a c long s.bytes)) ⟨ls.set c (packed long p 0), st, m⟩ =
        some ⟨ls.set c (packed long p i), st, m⟩ := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ i ih =>
        intro hi
        rw [List.range_succ, List.flatMap_append, line_append, ih (by omega), Option.bind_some]
        simpa using bitsLane_line (most := most) (st := st) long (bytes_pos s) hac hc ha hs hp (j := i) (by omega) hn
    exact key n (Nat.le_refl n)
  · cases long
    · exact lanes_toBits (by simpa using hn) hr hk hp
    · exact lanes_toBits (by simpa using hn) hr hk hp

end

end VecIr

end Wasm
