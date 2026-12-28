import Wasm.VecWords

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes
open Ir (LaneOp TrapKind)
open Ir.Soft (El)

section

variable {R : Regs} {most N n : Nat} {pa pb pd : BitVec 32} {w : Value} {T : Ir.Types} {k kr ka kb : Ir.Key} {g : Bool} {s : Shape}
  {ls st : List Value} {m : Memory}

theorem row_cell {b i : Nat} (f : Nat → Nat) (hi : i < n) : cell b (row n b f) i = f i % 256 ^ b := by
  rw [cell, row_part f hi, nat_bytes]

theorem flip_cell {l : List UInt8} (hl : l.length = n * s.bytes) {i : Nat} (hi : i < n) :
    cell s.bytes (l.map (~~~ ·)) i = (~~~ BitVec.ofNat s.bits (cell s.bytes l i)).toNat := by
  have hone : cell s.bytes (List.replicate (n * s.bytes) (0xff : UInt8)) i = (BitVec.allOnes s.bits).toNat := by
    have h1 : i * s.bytes + s.bytes ≤ n * s.bytes := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
    rw [cell, List.drop_replicate, List.take_replicate, Nat.min_eq_left (by omega), ones_nat, BitVec.toNat_allOnes, octet_pow]
  rw [zip_flip, hl, ← rows_zip .xor (bytes_pos s) hl (by simp), row_cell _ hi, hone]
  have h : BitOp.xor.nat (cell s.bytes l i) (BitVec.allOnes s.bits).toNat = (~~~ BitVec.ofNat s.bits (cell s.bytes l i)).toNat := by
    show cell s.bytes l i ^^^ _ = _
    have e := cell_word s l i
    generalize BitVec.ofNat s.bits (cell s.bytes l i) = x at *
    rw [← e, ← BitVec.toNat_xor, BitVec.xor_allOnes]
  rw [h, octet_pow]
  exact Nat.mod_eq_of_lt (BitVec.isLt _)

theorem lanes_andnot (hk : Ir.Soft.shape T k = ⟨laneTy g s, n⟩) {a b : List UInt8} (ha : a.length = n * s.bytes) (hb : b.length = n * s.bytes) :
    Ir.Soft.lane T .vecAndnot [k, k, k] [.bits a, .bits b] = .ok (List.zipWith BitOp.and.byte a (b.map (~~~ ·))) := by
  rw [← rows_zip .and (bytes_pos s) ha (by rw [List.length_map]; exact hb), lane_cell2 rfl hk hk hk, laneTy_bytes]
  refine congrArg _ (row_congr fun i hi => ?_)
  rw [flip_cell hb hi, laneTy, ← cell_word s b i, show (0 : Nat) = (0 : BitVec s.bits).toNat by simp, total_not s.pos, ← cell_word s a i, total_and s.pos]
  rw [BitVec.toNat_and]
  show _ &&& _ = _ &&& _
  simp only [cell_word]

def bitWay : LaneOp → Option (BitOp × Second)
  | .vecAnd | .maskAnd => some (.and, .load)
  | .vecOr | .maskOr => some (.or, .load)
  | .vecXor | .maskXor => some (.xor, .load)
  | .vecNot | .maskNot => some (.xor, .ones)
  | .vecAndnot => some (.and, .flip)
  | _ => none

theorem words_run {len d a b : Nat} (o : BitOp) (y : Second) (hd : ls[d]? = some (.i32 pd)) (ha : ls[a]? = some (.i32 pa)) (hb : ls[b]? = some (.i32 pb))
    (h1 : Room m pa pd len len) (h2 : Room m pb pd len len) :
    ∃ m', line most (wordsCode d a b o y 0 (pieces len)) ⟨ls, st, m⟩ = some ⟨ls, st, m'⟩ ∧
      m.Wrote m' pd.toNat (List.zipWith o.byte (m.slice pa.toNat len) (y.bytes (m.slice pb.toNat len) len)) :=
  ⟨_, words_line (most := most) (st := st) (m := m) o y hd ha hb h1.a h2.a h1.d h1.apart h2.apart (pieces len) 0 (by rw [Nat.zero_add, pieces_total]),
    m.put_wrote _ _⟩

theorem bits2_plain {o : LaneOp} {q : BitOp} {y : Second} (ho : bitWay o = some (q, y)) (hv : o = .vecAnd ∨ o = .vecOr ∨ o = .vecXor ∨ o = .vecAndnot)
    {d a b : Nat} (hd : ls[d]? = some (.i32 pd)) (ha : ls[a]? = some (.i32 pa)) (hb : ls[b]? = some (.i32 pb))
    (h1 : Room m pa pd (n * s.bytes) (n * s.bytes)) (h2 : Room m pb pd (n * s.bytes) (n * s.bytes)) (hk : Ir.Soft.shape T k = ⟨laneTy g s, n⟩) :
    ∃ m' bs, line most (wordsCode d a b q y 0 (pieces (n * s.bytes))) ⟨ls, st, m⟩ = some ⟨ls, st, m'⟩ ∧ m.Wrote m' pd.toNat bs ∧
      Ir.Soft.lane T o [k, k, k] [.bits (m.slice pa.toNat (n * s.bytes)), .bits (m.slice pb.toNat (n * s.bytes))] = .ok bs := by
  obtain ⟨m', e1, e2⟩ := words_run (most := most) (st := st) q y hd ha hb h1 h2
  refine ⟨m', _, e1, e2, ?_⟩
  have la := Memory.slice_len m pa.toNat (n * s.bytes)
  have lb := Memory.slice_len m pb.toNat (n * s.bytes)
  rcases hv with rfl | rfl | rfl | rfl <;> cases ho
  · exact lanes_bits rfl hk la lb
  · exact lanes_bits rfl hk la lb
  · exact lanes_bits rfl hk la lb
  · exact lanes_andnot hk la lb

theorem not_plain {d a : Nat} (hd : ls[d]? = some (.i32 pd)) (ha : ls[a]? = some (.i32 pa))
    (h1 : Room m pa pd (n * s.bytes) (n * s.bytes)) (hk : Ir.Soft.shape T k = ⟨laneTy g s, n⟩) :
    ∃ m' bs, line most (wordsCode d a a .xor .ones 0 (pieces (n * s.bytes))) ⟨ls, st, m⟩ = some ⟨ls, st, m'⟩ ∧ m.Wrote m' pd.toNat bs ∧
      Ir.Soft.lane T .vecNot [k, k] [.bits (m.slice pa.toNat (n * s.bytes))] = .ok bs := by
  obtain ⟨m', e1, e2⟩ := words_run (most := most) (st := st) .xor .ones hd ha ha h1 h1
  refine ⟨m', _, e1, e2, ?_⟩
  have la := Memory.slice_len m pa.toNat (n * s.bytes)
  rw [lanes_not hk la, la]; rfl

def BitOp.bool : BitOp → Bool → Bool → Bool | .and => (· && ·) | .or => (· || ·) | .xor => (· != ·)

theorem flags_zip (q : BitOp) {b : Nat} (hb : 0 < b) {x y : List UInt8} (hx : x.length = n * b) (hy : y.length = n * b) {p r : Nat → Bool}
    (h1 : Flags b n x p) (h2 : Flags b n y r) : row n b (fun i => if q.bool (p i) (r i) then 256 ^ b - 1 else 0) = List.zipWith q.byte x y := by
  rw [← rows_zip q hb hx hy]
  refine row_congr fun i hi => ?_
  rw [h1 i hi, h2 i hi]
  cases q <;> cases p i <;> cases r i <;> simp [BitOp.bool, BitOp.nat]

theorem full_ne (s : Shape) (p : Bool) : ((if p then 256 ^ s.bytes - 1 else 0) != 0) = p := by cases s <;> cases p <;> decide

theorem flags_ones {b : Nat} : Flags b n (List.replicate (n * b) 0xff) fun _ => true := by
  intro i hi
  have h1 : i * b + b ≤ n * b := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
  rw [cell, List.drop_replicate, List.take_replicate, Nat.min_eq_left (by omega), ones_nat]; rfl

theorem mask2_plain {o : LaneOp} {q : BitOp} {y : Second} (ho : bitWay o = some (q, y)) (hv : o = .maskAnd ∨ o = .maskOr ∨ o = .maskXor)
    {d a b : Nat} (hd : ls[d]? = some (.i32 pd)) (ha : ls[a]? = some (.i32 pa)) (hb : ls[b]? = some (.i32 pb))
    (h1 : Room m pa pd (n * s.bytes) (n * s.bytes)) (h2 : Room m pb pd (n * s.bytes) (n * s.bytes)) (hk : Ir.Soft.shape T k = ⟨laneTy g s, n⟩)
    {p r : Nat → Bool} (hp : Flags s.bytes n (m.slice pa.toNat (n * s.bytes)) p) (hr : Flags s.bytes n (m.slice pb.toNat (n * s.bytes)) r) :
    ∃ m' bs, line most (wordsCode d a b q y 0 (pieces (n * s.bytes))) ⟨ls, st, m⟩ = some ⟨ls, st, m'⟩ ∧ m.Wrote m' pd.toNat bs ∧
      Ir.Soft.lane T o [k, k, k] [.bits (m.slice pa.toNat (n * s.bytes)), .bits (m.slice pb.toNat (n * s.bytes))] = .ok bs := by
  obtain ⟨m', e1, e2⟩ := words_run (most := most) (st := st) q y hd ha hb h1 h2
  refine ⟨m', _, e1, e2, ?_⟩
  have la := Memory.slice_len m pa.toNat (n * s.bytes)
  have lb := Memory.slice_len m pb.toNat (n * s.bytes)
  rcases hv with rfl | rfl | rfl <;> cases ho
  all_goals
    show _ = Except.ok (List.zipWith _ _ (m.slice pb.toNat (n * s.bytes)))
    rw [lane_cell2 rfl hk hk hk, laneTy_bytes, ← flags_zip _ (bytes_pos s) la lb hp hr]
    refine congrArg _ (row_congr fun i hi => ?_)
    rw [hp i hi, hr i hi, full_ne, full_ne, flag, laneTy_bytes]; rfl

theorem maskNot_plain {d a : Nat} (hd : ls[d]? = some (.i32 pd)) (ha : ls[a]? = some (.i32 pa))
    (h1 : Room m pa pd (n * s.bytes) (n * s.bytes)) (hk : Ir.Soft.shape T k = ⟨laneTy g s, n⟩)
    {p : Nat → Bool} (hp : Flags s.bytes n (m.slice pa.toNat (n * s.bytes)) p) :
    ∃ m' bs, line most (wordsCode d a a .xor .ones 0 (pieces (n * s.bytes))) ⟨ls, st, m⟩ = some ⟨ls, st, m'⟩ ∧ m.Wrote m' pd.toNat bs ∧
      Ir.Soft.lane T .maskNot [k, k] [.bits (m.slice pa.toNat (n * s.bytes))] = .ok bs := by
  obtain ⟨m', e1, e2⟩ := words_run (most := most) (st := st) .xor .ones hd ha ha h1 h1
  refine ⟨m', _, e1, e2, ?_⟩
  have la := Memory.slice_len m pa.toNat (n * s.bytes)
  show _ = Except.ok (List.zipWith _ _ (List.replicate (n * s.bytes) 0xff))
  rw [lane_cell1 rfl hk hk, laneTy_bytes, ← flags_zip .xor (bytes_pos s) la (by simp) hp flags_ones]
  refine congrArg _ (row_congr fun i hi => ?_)
  rw [hp i hi, full_ne, flag, laneTy_bytes]
  cases p i <;> rfl

def maskOut (R : Regs) (sm : Shape) (ar j : Nat) : List Instr :=
  [.localSet (R.t j)] ++ ([.localGet R.d, .i32Const 0, .localGet (R.t j), .intBin .i32 .sub] ++
    ((if sm = .b64 then [.cvt .extendS] else []) ++ [.store (laneStore sm) ⟨ar, j * sm.bytes⟩]))

theorem maskOut_line {sm : Shape} {ar j : Nat} {f : Nat → Nat} {p : Bool} (ht : Free R N (R.t j)) (hj : j < n) (hd : pd.toNat + n * sm.bytes ≤ m.size)
    (hp : f j = bitMask sm p) (hl : Held R N pa w pd ls) :
    ∃ ls', Held R N pa w pd ls' ∧ line most (maskOut R sm ar j) ⟨ls, bool p :: st, m.puts pd.toNat sm.bytes f j⟩ =
      some ⟨ls', st, m.puts pd.toNat sm.bytes f (j + 1)⟩ := by
  have k1 := hl.set ht (bool p)
  have st' : R.t j < ls.length := by rw [hl.size]; exact ht.size
  refine ⟨_, k1, ?_⟩
  unfold maskOut
  rw [line_append, line_set st', Option.bind_some, line_append, line_cons (line_get (c := ⟨_, st, _⟩) k1.d)]
  have hq : ∀ st m, line most [.i32Const 0, .localGet (R.t j), .intBin .i32 .sub] ⟨ls.set (R.t j) (bool p), st, m⟩ =
      some ⟨ls.set (R.t j) (bool p), .i32 (0 - if p then 1 else 0) :: st, m⟩ := by
    intro st m
    have h1 : line most [.i32Const 0] ⟨ls.set (R.t j) (bool p), st, m⟩ = some ⟨ls.set (R.t j) (bool p), .i32 0 :: st, m⟩ := rfl
    rw [line_cons h1, line_cons (line_get (c := ⟨_, _, m⟩) (v := bool p) (by rw [List.getElem?_set_self st']))]
    rfl
  rw [hq, Option.bind_some, line_append]
  obtain ⟨v, z, e1, e2, e3⟩ := mask_line (most := most) (ls := ls.set (R.t j) (bool p)) (st := .i32 pd :: st)
    (m := m.puts pd.toNat sm.bytes f j) sm p
  rw [e1, Option.bind_some]
  exact line_store e2 (by rw [laneStore_bytes]; exact Memory.store_puts hd hj (by rw [e3, hp]))

theorem firstN_plain {nv : BitVec 64} (hn : n ≤ 2 ^ 64) (hr : Ir.Soft.shape T kr = ⟨laneTy false s, n⟩) (hf : Fits R N n) {ar : Nat}
    (hd : pd.toNat + n * s.bytes ≤ m.size) (hl : Held R N pa (.i64 nv) pd ls) :
    ∃ ls' m' bs, Held R N pa (.i64 nv) pd ls' ∧
      line most ((List.range n).flatMap fun j => [.localGet R.b, .i64Const (BitVec.ofNat 64 j), .intRel .i64 .gtU] ++ maskOut R s ar j) ⟨ls, st, m⟩ =
        some ⟨ls', st, m'⟩ ∧ m.Wrote m' pd.toNat bs ∧ Ir.Soft.lane T .maskFirstN [kr, ka] [.int nv.toNat] = .ok bs := by
  obtain ⟨ls', h1, h2⟩ := lanes_line (most := most) (R := R) (N := N) (pa := pa) (w := .i64 nv) (pd := pd) (st := st) (m := m) (b := s.bytes)
    (n := n) (f := fun j => bitMask s (decide (j < nv.toNat)))
    (code := fun j => [.localGet R.b, .i64Const (BitVec.ofNat 64 j), .intRel .i64 .gtU] ++ maskOut R s ar j)
    (fun j hj ls hl => by
      obtain ⟨l2, k2, e2⟩ := maskOut_line (most := most) (st := st) (m := m) (ar := ar) (f := fun j => bitMask s (decide (j < nv.toNat)))
        (hf.t j hj) hj hd rfl hl
      refine ⟨l2, k2, ?_⟩
      rw [line_append, line_cons (line_get (c := ⟨ls, st, _⟩) hl.b),
        line_cons (c' := ⟨ls, .i64 (BitVec.ofNat 64 j) :: .i64 nv :: st, _⟩) rfl,
        line_do rfl (st' := bool (decide (j < nv.toNat)) :: st) (by
          simp only [plain, IntRel.eval, BitVec.ult_eq_decide, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega)]), Option.bind_some]
      exact e2) n (Nat.le_refl n) ls hl
  refine ⟨ls', _, _, h1, h2, m.puts_wrote _ n (bytes_pos s) _, ?_⟩
  rw [lane_firstN hr, laneTy_bytes]
  refine congrArg _ (row_low fun i hi => ?_)
  rw [bitMask_low]
  have e : decide ((i : Int) < (nv.toNat : Int)) = decide (i < nv.toNat) := by simp
  rw [e]
  exact Nat.mod_eq_of_lt (by cases s <;> cases decide (i < nv.toNat) <;> decide)

theorem rewiden_plain {sm : Shape} (hr : Ir.Soft.shape T kr = ⟨laneTy false sm, n⟩) (hk : Ir.Soft.shape T k = ⟨laneTy g s, n⟩) (hf : Fits R N n) {ar : Nat}
    (ha : Room m pa pd (n * s.bytes) (n * sm.bytes)) {p : Nat → Bool} (hp : Flags s.bytes n (m.slice pa.toNat (n * s.bytes)) p)
    (hl : Held R N pa w pd ls) :
    ∃ ls' m' bs, Held R N pa w pd ls' ∧
      line most ((List.range n).flatMap fun j => [.localGet R.a, .load .u8 ⟨0, j * s.bytes⟩, .i32Const 1, .intBin .i32 .and] ++ maskOut R sm ar j)
        ⟨ls, st, m⟩ = some ⟨ls', st, m'⟩ ∧ m.Wrote m' pd.toNat bs ∧
      Ir.Soft.lane T .maskRewiden [kr, k] [.bits (m.slice pa.toNat (n * s.bytes))] = .ok bs := by
  obtain ⟨ls', h1, h2⟩ := lanes_line (most := most) (R := R) (N := N) (pa := pa) (w := w) (pd := pd) (st := st) (m := m) (b := sm.bytes)
    (n := n) (f := fun j => bitMask sm (p j))
    (code := fun j => [.localGet R.a, .load .u8 ⟨0, j * s.bytes⟩, .i32Const 1, .intBin .i32 .and] ++ maskOut R sm ar j)
    (fun j hj ls hl => by
      obtain ⟨l2, k2, e2⟩ := maskOut_line (most := most) (st := st) (m := m) (ar := ar) (f := fun j => bitMask sm (p j)) (hf.t j hj) hj ha.d rfl hl
      refine ⟨l2, k2, ?_⟩
      have hb := bytes_pos s
      have h1 : j * s.bytes + s.bytes ≤ n * s.bytes := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
      have hap := ha.apart.part (Nat.le_of_lt hj)
      have hload : (m.puts pd.toNat sm.bytes (fun j => bitMask sm (p j)) j).load (pa.toNat + j * s.bytes) LoadOp.u8.bytes =
          some (Ir.nat (((m.slice pa.toNat (n * s.bytes)).drop (j * s.bytes)).take 1)) := by
        rw [Memory.slice_part m _ (by omega)]
        unfold Memory.load
        have hs := ha.a
        rw [Memory.puts_size, ite_eq_left (by show pa.toNat + j * s.bytes + 1 ≤ _; omega)]
        congr 2
        exact Memory.puts_apart _ _ _ _ _ (by show pa.toNat + j * s.bytes + 1 ≤ _ ∨ _; omega)
      have hbit := mask_bit hb (Memory.slice_len m _ _) hp hj
      rw [line_append, line_cons (line_get (c := ⟨ls, st, _⟩) hl.a), line_cons (line_load (ma := ⟨0, j * s.bytes⟩) hload),
        line_cons (c' := ⟨ls, .i32 1 :: LoadOp.u8.value (Ir.nat (((m.slice pa.toNat (n * s.bytes)).drop (j * s.bytes)).take 1)) :: st, _⟩) rfl,
        line_do rfl (st' := bool (p j) :: st) (by show Eff.ok (.i32 _ :: st) _ = _; rw [hbit]; rfl), Option.bind_some]
      exact e2) n (Nat.le_refl n) ls hl
  refine ⟨ls', _, _, h1, h2, m.puts_wrote _ n (bytes_pos sm) _, ?_⟩
  rw [lane_cell1 rfl hr hk, laneTy_bytes, laneTy_bytes]
  refine congrArg _ (row_low fun i hi => ?_)
  rw [bitMask_low, hp i hi, full_ne]
  exact Nat.mod_eq_of_lt (by cases sm <;> cases p i <;> decide)

theorem splat_plain {g' : Bool} {z : Int} {u : Nat} {mk : BitVec u → Value} (W : Wide s u mk) {x : BitVec u} (hx : x.setWidth s.bits = BitVec.ofInt s.bits z)
    (hr : Ir.Soft.shape T kr = ⟨laneTy g' s, n⟩) {ar : Nat} (hd : pd.toNat + n * s.bytes ≤ m.size) (hl : Held R N pa (mk x) pd ls) :
    ∃ m' bs, line most ((List.range n).flatMap fun j => [.localGet R.d, .localGet R.b, .store (laneStore s) ⟨ar, j * s.bytes⟩]) ⟨ls, st, m⟩ =
        some ⟨ls, st, m'⟩ ∧ m.Wrote m' pd.toNat bs ∧ Ir.Soft.lane T .vecSplat [kr, ka] [.int z] = .ok bs := by
  have key : ∀ j, j ≤ n → line most ((List.range j).flatMap fun j => [.localGet R.d, .localGet R.b, .store (laneStore s) ⟨ar, j * s.bytes⟩]) ⟨ls, st, m⟩ =
      some ⟨ls, st, m.puts pd.toNat s.bytes (fun _ => x.toNat) j⟩ := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [List.range_succ, List.flatMap_append, line_append, ih (by omega), Option.bind_some, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        line_cons (line_get (c := ⟨ls, st, _⟩) hl.d), line_cons (line_get (c := ⟨ls, _, _⟩) hl.b)]
      exact line_store (W.store _) (by rw [laneStore_bytes]; exact Memory.store_puts hd hj rfl)
  refine ⟨_, _, key n (Nat.le_refl n), m.puts_wrote _ n (bytes_pos s) _, ?_⟩
  rw [laneTy_int] at hr
  rw [lane_splat hr _ (by intro bs h; cases h), ← laneTy_int, laneTy_bytes]
  refine congrArg _ (row_low fun i hi => ?_)
  rw [octet_pow, low_same _ _ hx]
  show (tyOf g' s.bits).rep z % _ = _
  rw [rep_eq, Nat.mod_eq_of_lt (BitVec.isLt _)]

end

end Wasm.VecIr
