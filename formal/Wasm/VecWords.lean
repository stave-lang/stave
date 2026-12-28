import Wasm.VecJoin

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes
open Ir (LaneOp TrapKind)
open Ir.Soft (El)

inductive Piece | one | four | eight

def Piece.size : Piece → Nat | .one => 1 | .four => 4 | .eight => 8
def Piece.load : Piece → LoadOp | .one => .u8 | .four => .i32 | .eight => .i64
def Piece.store : Piece → StoreOp | .one => .b8 | .four => .i32 | .eight => .i64
def Piece.ty : Piece → IntTy | .eight => .i64 | _ => .i32
def Piece.align : Piece → Nat | .one => 0 | .four => 2 | .eight => 3
def Piece.ones : Piece → Instr | .eight => .i64Const (BitVec.allOnes 64) | _ => .i32Const (BitVec.allOnes 32)

def pieces (size : Nat) : List Piece := List.replicate (size / 8) .eight ++ List.replicate (size % 8 / 4) .four ++ List.replicate (size % 4) .one

def total_ : List Piece → Nat | [] => 0 | p :: ps => p.size + total_ ps

theorem total_app (a b : List Piece) : total_ (a ++ b) = total_ a + total_ b := by
  induction a with
  | nil => simp [total_]
  | cons p a ih => simp only [List.cons_append, total_, ih, Nat.add_assoc]

theorem total_same (k : Nat) (p : Piece) : total_ (List.replicate k p) = k * p.size := by
  induction k with
  | zero => simp [total_]
  | succ k ih => rw [List.replicate_succ, total_, ih, Nat.succ_mul, Nat.add_comm]

theorem pieces_total (n : Nat) : total_ (pieces n) = n := by
  unfold pieces
  rw [total_app, total_app, total_same, total_same, total_same]
  simp only [Piece.size]
  omega

inductive Second | load | flip | ones

def BitOp.int : BitOp → IntBin | .and => .and | .or => .or | .xor => .xor

def Second.code (r : Nat) (p : Piece) (off : Nat) : Second → List Instr
  | .load => [.localGet r, .load p.load ⟨p.align, off⟩]
  | .flip => [.localGet r, .load p.load ⟨p.align, off⟩, p.ones, .intBin p.ty .xor]
  | .ones => [p.ones]

def Second.bytes (l : List UInt8) (len : Nat) : Second → List UInt8
  | .load => l
  | .flip => l.map (~~~ ·)
  | .ones => List.replicate len 0xff

def wordsCode (d a b : Nat) (o : BitOp) (y : Second) : Nat → List Piece → List Instr
  | _, [] => []
  | off, p :: ps => [.localGet d, .localGet a, .load p.load ⟨p.align, off⟩] ++ y.code b p off ++ [.intBin p.ty o.int, .store p.store ⟨p.align, off⟩] ++
      wordsCode d a b o y (off + p.size) ps

section

variable {most : Nat} {pa pb pd : BitVec 32} {ls st : List Value} {m : Memory}

structure PieceW (p : Piece) (u : Nat) (mk : BitVec u → Value) : Prop where
  low : 8 * p.size ≤ u
  load : ∀ x, x < 256 ^ p.size → p.load.value x = mk (BitVec.ofNat u x)
  store : ∀ v, p.store.number (mk v) = some v.toNat
  bytes : p.load.bytes = p.size ∧ p.store.bytes = p.size
  bin : ∀ most op a b r st m, op.eval a b = .ok r → plain most (.intBin p.ty op) (mk b :: mk a :: st) m = .ok (mk r :: st) m
  ones : ∀ most st m, plain most p.ones st m = .ok (mk (BitVec.allOnes u) :: st) m
  free : (match p.ones with | .localGet _ | .localSet _ | .localTee _ => false | _ => true) = true

theorem piece_any (p : Piece) : ∃ u mk, PieceW p u mk := by
  cases p
  · refine ⟨32, .i32, by decide, fun x hx => ?_, fun v => rfl, ⟨rfl, rfl⟩, ?_, fun _ _ _ => rfl, rfl⟩
    · show Value.i32 _ = Value.i32 _
      congr 1
      apply BitVec.eq_of_toNat_eq
      have hx' : x < 256 := hx
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    · intro most op a b r st m h; simp only [Piece.ty, plain, h]
  · refine ⟨32, .i32, by decide, fun x hx => rfl, fun v => rfl, ⟨rfl, rfl⟩, ?_, fun _ _ _ => rfl, rfl⟩
    intro most op a b r st m h; simp only [Piece.ty, plain, h]
  · refine ⟨64, .i64, by decide, fun x hx => rfl, fun v => rfl, ⟨rfl, rfl⟩, ?_, fun _ _ _ => rfl, rfl⟩
    intro most op a b r st m h; simp only [Piece.ty, plain, h]

theorem nat_lt : ∀ l : List UInt8, Ir.nat l < 256 ^ l.length
  | [] => by decide
  | x :: l => by
    have h := nat_lt l
    have hx := x.toNat_lt
    show x.toNat + 256 * Ir.nat l < 256 ^ (l.length + 1)
    rw [Nat.pow_succ]; omega

def BitOp.bv {u : Nat} : BitOp → BitVec u → BitVec u → BitVec u | .and => (· &&& ·) | .or => (· ||| ·) | .xor => (· ^^^ ·)

theorem BitOp.eval {u : Nat} (o : BitOp) (a b : BitVec u) : o.int.eval a b = .ok (o.bv a b) := by cases o <;> rfl

theorem BitOp.low {u k : Nat} (o : BitOp) (a b : BitVec u) : (o.bv a b).toNat % 2 ^ k = o.nat (a.toNat % 2 ^ k) (b.toNat % 2 ^ k) := by
  cases o
  · show (a &&& b).toNat % 2 ^ k = _; rw [BitVec.toNat_and, Nat.and_mod_two_pow]; rfl
  · show (a ||| b).toNat % 2 ^ k = _; rw [BitVec.toNat_or, Nat.or_mod_two_pow]; rfl
  · show (a ^^^ b).toNat % 2 ^ k = _; rw [BitVec.toNat_xor, Nat.xor_mod_two_pow]; rfl

theorem pow_size (k : Nat) : 256 ^ k = 2 ^ (8 * k) := by rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]

theorem zip_flip (l : List UInt8) : l.map (~~~ ·) = List.zipWith BitOp.xor.byte l (List.replicate l.length 0xff) := (zip_ones l).symm

theorem ones_nat (k : Nat) : Ir.nat (List.replicate k 0xff) = 256 ^ k - 1 := by
  rw [← bytes_full, nat_bytes]
  exact Nat.mod_eq_of_lt (by have := Nat.pow_pos (n := k) (show 0 < 256 by decide); omega)

theorem ones_low {u k : Nat} (h : 8 * k ≤ u) : (BitVec.allOnes u).toNat % 256 ^ k = 256 ^ k - 1 := by
  rw [BitVec.toNat_allOnes, pow_size]
  have h1 : 2 ^ (8 * k) ∣ 2 ^ u := Nat.pow_dvd_pow 2 h
  obtain ⟨c, hc⟩ := h1
  have h2 := Nat.two_pow_pos (8 * k)
  have h3 := Nat.two_pow_pos u
  rw [hc] at h3 ⊢
  have h4 : 0 < c := Nat.pos_of_mul_pos_left h3
  obtain ⟨c, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
  rw [Nat.mul_succ, show 2 ^ (8 * k) * c + 2 ^ (8 * k) - 1 = (2 ^ (8 * k) - 1) + 2 ^ (8 * k) * c by omega, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by omega)

theorem piece_load {p : Piece} {u : Nat} {mk : BitVec u → Value} (W : PieceW p u mk) {r off len q : Nat} {pr : BitVec 32} {bs : List UInt8}
    (hr : ls[r]? = some (.i32 pr)) (ho : off + p.size ≤ len) (hs : pr.toNat + len ≤ m.size) (hd : pr.toNat + len ≤ q ∨ q + bs.length ≤ pr.toNat) :
    line most [.localGet r, .load p.load ⟨p.align, off⟩] ⟨ls, st, m.put q bs⟩ =
      some ⟨ls, mk (BitVec.ofNat u (Ir.nat (((m.slice pr.toNat len).drop off).take p.size))) :: st, m.put q bs⟩ := by
  rw [line_cons (line_get (c := ⟨ls, st, _⟩) hr)]
  have hlen : (((m.slice pr.toNat len).drop off).take p.size).length = p.size := by rw [List.length_take, List.length_drop, Memory.slice_len]; omega
  have hlt := nat_lt (((m.slice pr.toNat len).drop off).take p.size)
  rw [hlen] at hlt
  rw [← W.load _ hlt]
  refine line_load ?_
  rw [W.bytes.1, Memory.slice_part m _ ho]
  unfold Memory.load
  rw [Memory.put_size, ite_eq_left (by show pr.toNat + off + p.size ≤ _; omega), Memory.slice_put_out (by show pr.toNat + off + p.size ≤ q ∨ _; omega)]

theorem word_low {p : Piece} {u : Nat} {mk : BitVec u → Value} (W : PieceW p u mk) {x : Nat} (h : x < 256 ^ p.size) :
    (BitVec.ofNat u x).toNat % 256 ^ p.size = x := by
  have h1 : 256 ^ p.size ≤ 2 ^ u := by rw [pow_size]; exact Nat.pow_le_pow_right (by decide) W.low
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h h1), Nat.mod_eq_of_lt h]

theorem second_line (y : Second) {p : Piece} {u : Nat} {mk : BitVec u → Value} (W : PieceW p u mk) {r off len q : Nat} {pr : BitVec 32} {bs : List UInt8}
    (hr : ls[r]? = some (.i32 pr)) (ho : off + p.size ≤ len) (hs : pr.toNat + len ≤ m.size) (hd : pr.toNat + len ≤ q ∨ q + bs.length ≤ pr.toNat) :
    ∃ v, line most (y.code r p off) ⟨ls, st, m.put q bs⟩ = some ⟨ls, mk v :: st, m.put q bs⟩ ∧
      v.toNat % 256 ^ p.size = Ir.nat (((y.bytes (m.slice pr.toNat len) len).drop off).take p.size) := by
  have hlen : (((m.slice pr.toNat len).drop off).take p.size).length = p.size := by rw [List.length_take, List.length_drop, Memory.slice_len]; omega
  have hlt := nat_lt (((m.slice pr.toNat len).drop off).take p.size)
  rw [hlen] at hlt
  cases y
  · exact ⟨_, piece_load W hr ho hs hd, word_low W hlt⟩
  · refine ⟨BitVec.ofNat u (Ir.nat (((m.slice pr.toNat len).drop off).take p.size)) ^^^ BitVec.allOnes u, ?_, ?_⟩
    · show line most ([.localGet r, .load p.load ⟨p.align, off⟩] ++ [p.ones, .intBin p.ty .xor]) _ = _
      rw [line_append, piece_load W hr ho hs hd, Option.bind_some, line_cons (line_do W.free (W.ones most _ _))]
      exact line_do rfl (W.bin most _ _ _ _ st _ rfl)
    · have h1 := BitOp.low .xor (k := 8 * p.size) (BitVec.ofNat u (Ir.nat (((m.slice pr.toNat len).drop off).take p.size))) (BitVec.allOnes u)
      rw [← pow_size, word_low W hlt, ones_low W.low] at h1
      refine Eq.trans h1 ?_
      show _ = Ir.nat ((((m.slice pr.toNat len).map (~~~ ·)).drop off).take p.size)
      rw [← List.map_drop, ← List.map_take, zip_flip, hlen]
      have h2 := bytes_zip .xor (l := ((m.slice pr.toNat len).drop off).take p.size) (r := List.replicate p.size 0xff) (by rw [hlen]; simp)
      rw [← h2, nat_bytes, hlen, ones_nat]
      refine (Nat.mod_eq_of_lt ?_).symm
      rw [pow_size] at hlt ⊢
      exact Nat.xor_lt_two_pow hlt (by have := Nat.two_pow_pos (8 * p.size); omega)
  · refine ⟨BitVec.allOnes u, line_do W.free (W.ones most _ _), ?_⟩
    show _ = Ir.nat ((((List.replicate len (0xff : UInt8))).drop off).take p.size)
    rw [ones_low W.low, List.drop_replicate, List.take_replicate, Nat.min_eq_left (by omega), ones_nat]

theorem second_len (y : Second) {l : List UInt8} {len : Nat} (h : l.length = len) : (y.bytes l len).length = len := by
  cases y
  · exact h
  · show (l.map _).length = len; rw [List.length_map]; exact h
  · exact List.length_replicate

theorem words_line {d a b len : Nat} (o : BitOp) (y : Second) (hd : ls[d]? = some (.i32 pd)) (ha : ls[a]? = some (.i32 pa)) (hb : ls[b]? = some (.i32 pb))
    (h1 : pa.toNat + len ≤ m.size) (h2 : pb.toNat + len ≤ m.size) (h3 : pd.toNat + len ≤ m.size)
    (d1 : Apart pa.toNat len pd.toNat len) (d2 : Apart pb.toNat len pd.toNat len) :
    ∀ (ps : List Piece) (off : Nat), off + total_ ps = len →
      line most (wordsCode d a b o y off ps)
        ⟨ls, st, m.put pd.toNat ((List.zipWith o.byte (m.slice pa.toNat len) (y.bytes (m.slice pb.toNat len) len)).take off)⟩ =
      some ⟨ls, st, m.put pd.toNat (List.zipWith o.byte (m.slice pa.toNat len) (y.bytes (m.slice pb.toNat len) len))⟩ := by
  have la := Memory.slice_len m pa.toNat len
  have lb := second_len y (Memory.slice_len m pb.toNat len)
  have lz : (List.zipWith o.byte (m.slice pa.toNat len) (y.bytes (m.slice pb.toNat len) len)).length = len := by rw [List.length_zipWith, la, lb]; omega
  intro ps
  induction ps with
  | nil =>
    intro off ho
    simp only [total_, Nat.add_zero] at ho
    rw [List.take_of_length_le (by omega)]; rfl
  | cons p ps ih =>
    intro off ho
    simp only [total_] at ho
    have hp : off + p.size ≤ len := by omega
    obtain ⟨u, mk, W⟩ := piece_any p
    have lt : ((List.zipWith o.byte (m.slice pa.toNat len) (y.bytes (m.slice pb.toNat len) len)).take off).length = off := by rw [List.length_take]; omega
    have e1 : pa.toNat + len ≤ pd.toNat ∨ pd.toNat + ((List.zipWith o.byte (m.slice pa.toNat len) (y.bytes (m.slice pb.toNat len) len)).take off).length ≤ pa.toNat := by
      rw [lt]; rcases d1 with h | h <;> omega
    have e2 : pb.toNat + len ≤ pd.toNat ∨ pd.toNat + ((List.zipWith o.byte (m.slice pa.toNat len) (y.bytes (m.slice pb.toNat len) len)).take off).length ≤ pb.toNat := by
      rw [lt]; rcases d2 with h | h <;> omega
    have hla : (((m.slice pa.toNat len).drop off).take p.size).length = p.size := by rw [List.length_take, List.length_drop, la]; omega
    have hlt := nat_lt (((m.slice pa.toNat len).drop off).take p.size)
    rw [hla] at hlt
    obtain ⟨v, e3, e4⟩ := second_line (most := most) (st := mk (BitVec.ofNat u (Ir.nat (((m.slice pa.toNat len).drop off).take p.size))) :: .i32 pd :: st)
      y W hb hp h2 e2
    unfold wordsCode
    rw [line_append, line_append, line_append, line_cons (line_get (c := ⟨ls, st, _⟩) hd), piece_load W ha hp h1 e1, Option.bind_some, e3, Option.bind_some,
      line_cons (line_do rfl (W.bin most _ _ _ _ _ _ (o.eval _ _))),
      line_store (W.store _) (m' := m.put pd.toNat ((List.zipWith o.byte (m.slice pa.toNat len) (y.bytes (m.slice pb.toNat len) len)).take (off + p.size))) ?_,
      Option.bind_some]
    · exact ih (off + p.size) (by omega)
    · rw [W.bytes.2]
      unfold Memory.store
      rw [Memory.put_size, ite_eq_left (by show pd.toNat + off + p.size ≤ _; omega), ← Memory.put_take _ _ _ _ _ (by omega)]
      show some (Memory.put _ (pd.toNat + off) _) = _
      congr 2
      rw [zip_word o (by rw [la, lb]) (by omega)]
      refine bytes_congr p.size ?_
      have h5 := BitOp.low o (k := 8 * p.size) (BitVec.ofNat u (Ir.nat (((m.slice pa.toNat len).drop off).take p.size))) v
      rw [← pow_size, word_low W hlt, e4] at h5
      rw [h5]
      refine (Nat.mod_eq_of_lt ?_).symm
      have h6 := nat_lt (((y.bytes (m.slice pb.toNat len) len).drop off).take p.size)
      rw [show (((y.bytes (m.slice pb.toNat len) len).drop off).take p.size).length = p.size by rw [List.length_take, List.length_drop, lb]; omega] at h6
      rw [pow_size] at hlt h6 ⊢
      cases o
      · exact Nat.and_lt_two_pow _ h6
      · exact Nat.or_lt_two_pow hlt h6
      · exact Nat.xor_lt_two_pow hlt h6

end

end Wasm.VecIr
