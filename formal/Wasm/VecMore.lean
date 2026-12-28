import Wasm.VecMem

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes
open Ir (LaneOp TrapKind)
open Ir.Soft (El)

section

variable {R : Regs} {most N n : Nat} {pa pb pd : BitVec 32} {w : Value} {T : Ir.Types} {k kr ka kb : Ir.Key} {g : Bool} {s sd : Shape}
  {ls st : List Value} {m : Memory}

def constOf (s : Shape) (n : Nat) : Instr := if s = .b64 then .i64Const (BitVec.ofNat 64 n) else .i32Const (BitVec.ofNat 32 n)

def absMid (R : Regs) (s : Shape) (j : Nat) : List Instr :=
  [.localTee (R.x j), .drop, .localGet (R.x j), constOf s 0, .localGet (R.x j), .intBin (wordTy s) .sub, .localGet (R.x j), constOf s 0, .intRel (wordTy s) .geS, .select]

theorem wide_const (s : Shape) : ∃ u mk, Wide s u mk ∧ ∀ (n : Nat) (ls st : List Value) (m : Memory),
    line most [constOf s n] ⟨ls, st, m⟩ = some ⟨ls, mk (BitVec.ofNat u n) :: st, m⟩ := by
  by_cases hs : s = .b64
  · subst hs; exact ⟨64, .i64, wide64, fun n ls st m => rfl⟩
  · refine ⟨32, .i32, wide32 hs, fun n ls st m => ?_⟩
    unfold constOf; rw [ite_eq_right hs]; rfl

theorem abs_low {u : Nat} (hu : s.bits ≤ u) (hp : 0 < u) (x : BitVec s.bits) :
    (if IntRel.geS.eval (Vec.ext true u x) (BitVec.ofNat u 0) then Vec.ext true u x else BitVec.ofNat u 0 - Vec.ext true u x).setWidth s.bits = VecUn.abs.eval x := by
  have h0 : IntRel.geS.eval (Vec.ext true u x) (BitVec.ofNat u 0) = decide (0 ≤ num true x) := by
    show (BitVec.ofNat u 0).sle (Vec.ext true u x) = _
    rw [BitVec.sle_eq_decide, ← num_lift hp hu true x]
    simp [num]
  rw [h0]
  simp only [VecUn.eval]
  by_cases h : 0 ≤ num true x
  · rw [ite_eq_left (decide_eq_true h), ext_low true hu]
    have h' : 0 ≤ x.toInt := h
    simp [h']
  · rw [ite_eq_right (by simpa using h)]
    have h' : ¬ 0 ≤ x.toInt := h
    rw [ext_ofInt true u x (.inl rfl)]
    have e : BitVec.ofNat u 0 - BitVec.ofInt u (num true x) = BitVec.ofInt u (- num true x) := by
      rw [show (BitVec.ofNat u 0) = BitVec.ofInt u 0 by simp, ← ofInt_sub, Int.zero_sub]
    rw [e, low_ofInt hu, BitVec.ofInt_neg, ofInt_num]
    simp [h']

theorem abs_plain (hk : Ir.Soft.shape T k = ⟨laneTy true s, n⟩) (hf : Fits R N n) {al ar : Nat}
    (ha : Room m pa pd (n * s.bytes) (n * s.bytes)) (hl : Held R N pa w pd ls) :
    ∃ ls' m' bs, Held R N pa w pd ls' ∧
      line most ((List.range n).flatMap (unLane R (laneLoad true s) (laneStore s) al s.bytes ar s.bytes id (absMid R s))) ⟨ls, st, m⟩ =
        some ⟨ls', st, m'⟩ ∧ m.Wrote m' pd.toNat bs ∧
      Ir.Soft.lane T .vecAbsWrap [k, k] [.bits (m.slice pa.toNat (n * s.bytes))] = .ok bs := by
  obtain ⟨u, mk, W, hc⟩ := wide_const (most := most) s
  have hu := W.low
  obtain ⟨ls', h1, h2⟩ := un_line (R := R) (N := N) (pa := pa) (w := w) (pd := pd) (most := most) (st := st) (m := m) (al := al) (ar := ar) (n := n) (n' := n) (at_ := id)
    (f := fun i => (VecUn.abs.eval (BitVec.ofNat s.bits (cell s.bytes (m.slice pa.toNat (n * s.bytes)) i))).toNat)
    (mid := absMid R s) (laneLoad_bytes true s) (laneStore_bytes s) hf.t (fun j hj => hj) ha.a ha.d ha.apart
    (fun j hj ls m' hl => by
      simp only [id_eq]
      rw [W.load]
      unfold lift
      generalize BitVec.ofNat s.bits (cell s.bytes (m.slice pa.toNat (n * s.bytes)) j) = x
      have k1 := hl.set (hf.x j hj) (mk (Vec.ext true u x))
      have sx : R.x j < ls.length := by rw [hl.size]; exact (hf.x j hj).size
      have hx : (ls.set (R.x j) (mk (Vec.ext true u x)))[R.x j]? = some (mk (Vec.ext true u x)) := by rw [List.getElem?_set_self sx]
      refine ⟨_, mk (if IntRel.geS.eval (Vec.ext true u x) (BitVec.ofNat u 0) then Vec.ext true u x else BitVec.ofNat u 0 - Vec.ext true u x), _, k1, ?_,
        W.store _, ?_⟩
      · unfold absMid
        rw [line_cons (line_tee sx), line_cons (c' := ⟨_, st, m'⟩) rfl, line_cons (line_get (c := ⟨_, st, m'⟩) hx), line_cons (hc 0 _ _ _), line_cons (line_get (c := ⟨_, _, m'⟩) hx),
          line_cons (line_do rfl (W.bin most .sub _ _ _ _ m' rfl)), line_cons (line_get (c := ⟨_, _, m'⟩) hx), line_cons (hc 0 _ _ _),
          line_cons (line_do rfl (W.rel most _ _ _ _ m')), line_select, ← apply_ite mk]
      · rw [octet_pow, low_same _ _ (abs_low hu W.pos x), Nat.mod_eq_of_lt (BitVec.isLt _)]) hl
  refine ⟨ls', _, _, h1, h2, m.puts_wrote _ n (bytes_pos s) _, ?_⟩
  rw [lane_cell1 rfl hk hk, laneTy_bytes]
  refine congrArg _ (row_congr fun i hi => ?_)
  rw [← abs_of s.pos, cell_word]; rfl

theorem absU_plain (hk : Ir.Soft.shape T k = ⟨laneTy false s, n⟩) {l : List UInt8} (hl : l.length = n * s.bytes) :
    Ir.Soft.lane T .vecAbsWrap [k, k] [.bits l] = .ok l := by
  rw [lane_cell1 rfl hk hk, laneTy_bytes]
  refine congrArg _ (Eq.trans (row_congr fun i hi => ?_) (row_cells (bytes_pos s) hl))
  show (tyOf false s.bits).rep (((tyOf false s.bits).wrap (cell s.bytes l i)).natAbs : Int) = _
  have e := wrap_num s.pos false (BitVec.ofNat s.bits (cell s.bytes l i))
  rw [cell_word] at e
  rw [e, rep_eq]
  simp only [num, Bool.false_eq_true, ite_false, Int.natAbs_natCast, ofInt_nat, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact cell_word s l i

def narrowCode (R : Regs) (g : Bool) (s sd : Shape) (al ar n j : Nat) : List Instr :=
  (laneIn (if j < n then R.a else R.b) (laneLoad g s) al s.bytes (if j < n then j else j - n) ++ castMid g s sd) ++ laneOut R (laneStore sd) ar sd.bytes j

theorem narrow_plain {gd : Bool} (hr : Ir.Soft.shape T kr = ⟨laneTy gd sd, n + n⟩) (hk : Ir.Soft.shape T k = ⟨laneTy g s, n⟩) (hf : Fits R N (n + n)) {al ar : Nat}
    (ha : Room m pa pd (n * s.bytes) ((n + n) * sd.bytes)) (hb : Room m pb pd (n * s.bytes) ((n + n) * sd.bytes)) (hl : Held R N pa (.i32 pb) pd ls) :
    ∃ ls' m' bs, Held R N pa (.i32 pb) pd ls' ∧
      line most ((List.range (n + n)).flatMap (narrowCode R g s sd al ar n)) ⟨ls, st, m⟩ = some ⟨ls', st, m'⟩ ∧ m.Wrote m' pd.toNat bs ∧
      Ir.Soft.lane T .vecNarrowWrap [kr, k, k] [.bits (m.slice pa.toNat (n * s.bytes)), .bits (m.slice pb.toNat (n * s.bytes))] = .ok bs := by
  let x := fun j => if j < n then cell s.bytes (m.slice pa.toNat (n * s.bytes)) j else cell s.bytes (m.slice pb.toNat (n * s.bytes)) (j - n)
  obtain ⟨ls', h1, h2⟩ := calc_line (R := R) (N := N) (pa := pa) (w := .i32 pb) (pd := pd) (most := most) (st := st) (m := m) (ar := ar) (n := n + n)
    (calc_ := fun j => laneIn (if j < n then R.a else R.b) (laneLoad g s) al s.bytes (if j < n then j else j - n) ++ castMid g s sd)
    (f := fun j => (BitVec.ofInt sd.bits (num g (BitVec.ofNat s.bits (x j)))).toNat) (laneStore_bytes sd) hf.t ha.d
    (fun j hj ls hl => by
      have hin : line most (laneIn (if j < n then R.a else R.b) (laneLoad g s) al s.bytes (if j < n then j else j - n))
          ⟨ls, st, m.puts pd.toNat sd.bytes (fun j => (BitVec.ofInt sd.bits (num g (BitVec.ofNat s.bits (x j)))).toNat) j⟩ =
          some ⟨ls, (laneLoad g s).value (x j) :: st, m.puts pd.toNat sd.bytes (fun j => (BitVec.ofInt sd.bits (num g (BitVec.ofNat s.bits (x j)))).toNat) j⟩ := by
        by_cases h : j < n
        · have hx : x j = cell s.bytes (m.slice pa.toNat (n * s.bytes)) j := ite_eq_left h
          rw [ite_eq_left h, ite_eq_left h, hx]
          exact laneIn_line hl.a (laneLoad_bytes g s) h ha.a (ha.apart.part (Nat.le_of_lt hj))
        · have hx : x j = cell s.bytes (m.slice pb.toNat (n * s.bytes)) (j - n) := ite_eq_right h
          rw [ite_eq_right h, ite_eq_right h, hx]
          exact laneIn_line hl.b (laneLoad_bytes g s) (by omega) hb.a (hb.apart.part (Nat.le_of_lt hj))
      obtain ⟨v, z, e1, e2, e3⟩ := castMid_line (most := most) (ls := ls) (st := st)
        (m := m.puts pd.toNat sd.bytes (fun j => (BitVec.ofInt sd.bits (num g (BitVec.ofNat s.bits (x j)))).toNat) j) g s sd (x j)
      refine ⟨ls, v, z, hl, ?_, e2, ?_⟩
      · rw [line_append, hin, Option.bind_some, e1]
      · rw [e3, octet_pow, Nat.mod_eq_of_lt (BitVec.isLt _)]) hl
  refine ⟨ls', _, _, h1, h2, m.puts_wrote _ (n + n) (bytes_pos sd) _, ?_⟩
  rw [lane_narrow (.inr rfl) hr hk, laneTy_bytes, laneTy_bytes]
  refine congrArg _ (row_congr fun i hi => ?_)
  show (tyOf gd sd.bits).rep ((tyOf g s.bits).wrap (x i : Nat)) = _
  have e := wrap_num s.pos g (BitVec.ofNat s.bits (x i))
  have hx : (BitVec.ofNat s.bits (x i)).toNat = x i := by
    show (BitVec.ofNat s.bits (if i < n then _ else _)).toNat = if i < n then _ else _
    split <;> exact cell_word s _ _
  rw [hx] at e
  rw [e, rep_eq]

theorem extract_plain {er : El} {a al : Nat} {i : Int} (hr : Ir.Soft.shape T kr = ⟨er, 1⟩) (hk : Ir.Soft.shape T k = ⟨laneTy g s, n⟩) (hi : i.toNat < n)
    (ha : ls[a]? = some (.i32 pa)) (hs : pa.toNat + n * s.bytes ≤ m.size) :
    ∃ v : BitVec s.bits, line most (laneIn a (laneLoad g s) al s.bytes i.toNat) ⟨ls, st, m⟩ = some ⟨ls, (laneLoad g s).value v.toNat :: st, m⟩ ∧
      Ir.Soft.lane T .vecExtract [kr, k, kb] [.bits (m.slice pa.toNat (n * s.bytes)), .int i] = .ok (Ir.bytes er.bytes v.toNat) := by
  refine ⟨BitVec.ofNat s.bits (cell s.bytes (m.slice pa.toNat (n * s.bytes)) i.toNat), ?_, ?_⟩
  · rw [cell_word]; exact laneIn_plain ha (laneLoad_bytes g s) hi hs
  · rw [cell_word, lane_extract hr hk _ _ hi, laneTy_bytes]

def permuteLane (R : Regs) (s : Shape) (al ar : Nat) (ix : Nat → Nat) (j : Nat) : List Instr :=
  unLane R (laneLoad false s) (laneStore s) al s.bytes ar s.bytes ix (fun _ => []) j

theorem permute_line {n' : Nat} (ix : Nat → Nat) (hi : ∀ j, j < n → ix j < n') (hf : Fits R N n) {al ar : Nat}
    (ha : Room m pa pd (n' * s.bytes) (n * s.bytes)) (hl : Held R N pa w pd ls) :
    ∃ ls' m', Held R N pa w pd ls' ∧ line most ((List.range n).flatMap (permuteLane R s al ar ix)) ⟨ls, st, m⟩ = some ⟨ls', st, m'⟩ ∧
      m.Wrote m' pd.toNat (row n s.bytes fun j => cell s.bytes (m.slice pa.toNat (n' * s.bytes)) (ix j)) := by
  obtain ⟨u, mk, W⟩ := wide_any s
  obtain ⟨ls', h1, h2⟩ := un_line (R := R) (N := N) (pa := pa) (w := w) (pd := pd) (most := most) (st := st) (m := m) (al := al) (ar := ar) (at_ := ix)
    (f := fun j => cell s.bytes (m.slice pa.toNat (n' * s.bytes)) (ix j)) (mid := fun _ => []) (laneLoad_bytes false s) (laneStore_bytes s) hf.t hi ha.a ha.d ha.apart
    (fun j hj ls m' hl => by
      refine ⟨ls, _, _, hl, rfl, by rw [W.load]; exact W.store _, ?_⟩
      have h := cell_lt (b := s.bytes) (i := ix j) (bs := m.slice pa.toNat (n' * s.bytes))
      rw [octet_pow] at h ⊢
      rw [ext_test W.low _ 0 h]) hl
  exact ⟨ls', _, h1, h2, m.puts_wrote _ n (bytes_pos s) _⟩

theorem permute_plain {n' : Nat} (ix : Nat → Nat) (hi : ∀ j, j < n → ix j < n') (hf : Fits R N n) {al ar : Nat}
    (hr : Ir.Soft.shape T kr = ⟨laneTy g s, n⟩) (hk : Ir.Soft.shape T k = ⟨laneTy g s, n'⟩)
    (ha : Room m pa pd (n' * s.bytes) (n * s.bytes)) (hl : Held R N pa w pd ls) (ks : List Ir.Key) :
    ∃ ls' m' bs, Held R N pa w pd ls' ∧ line most ((List.range n).flatMap (permuteLane R s al ar ix)) ⟨ls, st, m⟩ = some ⟨ls', st, m'⟩ ∧
      m.Wrote m' pd.toNat bs ∧
      Ir.Soft.lane T .vecPermute (kr :: k :: ks) (.bits (m.slice pa.toNat (n' * s.bytes)) :: (List.range n).map fun i => .int (ix i)) = .ok bs := by
  obtain ⟨ls', m', h1, h2, h3⟩ := permute_line (most := most) (st := st) (al := al) (ar := ar) ix hi hf ha hl
  exact ⟨ls', m', _, h1, h2, h3, by rw [lane_permute hr hk ks _ ix hi, laneTy_bytes]⟩

end

end Wasm.VecIr
