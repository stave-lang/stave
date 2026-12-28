import Wasm.VecEachShift

set_option autoImplicit false

namespace Wasm.VecIr

section

variable {R : Regs} {most N n : Nat} {pa pb pd : BitVec 32} {T : Ir.Types} {k : Ir.Key} {g : Bool} {s : Shape} {ls st : List Value} {m : Memory}

theorem bits_pow (s : Shape) : ∃ i, i ≤ 6 ∧ s.bits = 2 ^ i := by
  cases s
  · exact ⟨3, by decide, rfl⟩
  · exact ⟨4, by decide, rfl⟩
  · exact ⟨5, by decide, rfl⟩
  · exact ⟨6, by decide, rfl⟩

theorem low_mask {u i : Nat} (h : i ≤ u) (x : BitVec u) : (x &&& BitVec.ofNat u (2 ^ i - 1)).toNat = x.toNat % 2 ^ i := by
  have h1 : 2 ^ i - 1 < 2 ^ u := Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos i) (by decide)) (Nat.pow_le_pow_right (by decide) h)
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.and_two_pow_sub_one_eq_mod]

theorem masked_low {u : Nat} (hu : s.bits ≤ u) (g : Bool) (y : BitVec s.bits) :
    (Vec.ext g u y &&& BitVec.ofNat u (s.bits - 1)).toNat = (num g y % (s.bits : Int)).toNat := by
  obtain ⟨i, hi, e⟩ := bits_pow s
  have h8 : 8 ≤ s.bits := by cases s <;> decide
  rw [show s.bits - 1 = 2 ^ i - 1 from by rw [e], show ((s.bits : Nat) : Int) = ((2 ^ i : Nat) : Int) from by rw [e], low_mask (by omega)]
  have h2 : (Vec.ext g u y).toNat = (num g y % ((2 ^ u : Nat) : Int)).toNat := by rw [ext_ofInt g u y (.inr hu), BitVec.toNat_ofInt]
  have hd : ((2 ^ i : Nat) : Int) ∣ ((2 ^ u : Nat) : Int) := Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 (by omega))
  have h3 : (0 : Int) ≤ num g y % ((2 ^ u : Nat) : Int) := Int.emod_nonneg _ (by have := Nat.two_pow_pos u; omega)
  obtain ⟨t, ht⟩ : ∃ t : Nat, num g y % ((2 ^ u : Nat) : Int) = t := ⟨_, (Int.toNat_of_nonneg h3).symm⟩
  rw [h2, ← Int.emod_emod_of_dvd (num g y) hd, ht, Int.toNat_natCast, ← Int.natCast_emod, Int.toNat_natCast]

def wrapMid (R : Regs) (s : Shape) (op : IntBin) (j : Nat) : List Instr :=
  [.localGet (R.y j), constOf s (s.bits - 1), .intBin (wordTy s) .and, .localSet (R.y j), .localGet (R.x j), .localGet (R.y j), .intBin (wordTy s) op]

theorem lane_wrapEach (left : Bool) (hn : n ≠ 1) (hk : Ir.Soft.shape T k = ⟨laneTy g s, n⟩) (a b : List UInt8) :
    Ir.Soft.lane T (if left then .vecShlWrap else .vecShrWrap) [k, k, k] [.bits a, .bits b] =
      .ok (row n s.bytes fun i => Ir.Soft.total (laneTy g s) (if left then .shlWrap else .shrWrap) (cell s.bytes a i) (cell s.bytes b i)) := by
  cases left
  all_goals
    simp only [Bool.false_eq_true, ite_false, ite_true, Ir.Soft.lane, List.headD_cons, List.getD_cons_zero, List.getD_cons_succ, hk, lanes_cell, zipIdx_range, List.map_map,
      hn, laneTy_bytes, pack_lane]
    refine congrArg _ ?_
    rw [List.flatMap_map]
    refine row_congr fun i hi => ?_
    simp only [Function.comp]
    rw [getD_range hi]

theorem wrapEach_plain (left : Bool) (hn : n ≠ 1) (hk : Ir.Soft.shape T k = ⟨laneTy g s, n⟩) (hf : Fits R N n)
    (ha : Room m pa pd (n * s.bytes) (n * s.bytes)) (hb : Room m pb pd (n * s.bytes) (n * s.bytes)) {al ar : Nat} (hl : Held R N pa (.i32 pb) pd ls) :
    ∃ ls' m' bs, Held R N pa (.i32 pb) pd ls' ∧
      line most ((List.range n).flatMap (binLane R (laneLoad g s) (laneStore s) al s.bytes ar s.bytes (wrapMid R s (shiftOp left g)))) ⟨ls, st, m⟩ = some ⟨ls', st, m'⟩ ∧
      m.Wrote m' pd.toNat bs ∧
      Ir.Soft.lane T (if left then .vecShlWrap else .vecShrWrap) [k, k, k] [.bits (m.slice pa.toNat (n * s.bytes)), .bits (m.slice pb.toNat (n * s.bytes))] = .ok bs := by
  obtain ⟨u, mk, W, hc⟩ := wide_const (most := most) s
  have hu := W.low
  let A := fun i => BitVec.ofNat s.bits (cell s.bytes (m.slice pa.toNat (n * s.bytes)) i)
  let B := fun i => BitVec.ofNat s.bits (cell s.bytes (m.slice pb.toNat (n * s.bytes)) i)
  let c := fun i => (num g (B i) % (s.bits : Int)).toNat
  have hcs : ∀ i, c i < s.bits := fun i => by
    have hp := s.pos
    have h1 := Int.emod_nonneg (num g (B i)) (show (s.bits : Int) ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos (num g (B i)) (show (0 : Int) < s.bits by omega)
    show (num g (B i) % (s.bits : Int)).toNat < s.bits
    omega
  obtain ⟨ls', h1, h2⟩ := bin_line (most := most) (st := st) (m := m) (al := al) (ar := ar)
    (f := fun i => (if left then A i <<< c i else if g then (A i).sshiftRight (c i) else A i >>> c i).toNat) (mid := wrapMid R s (shiftOp left g))
    (laneLoad_bytes g s) (laneStore_bytes s) hf.t hf.x hf.y hf.xy ha.a hb.a ha.d ha.apart hb.apart
    (fun j hj ls m' hl hx hy => by
      rw [W.load] at hx hy
      have sy : R.y j < ls.length := by rw [hl.size]; exact (hf.y j hj).size
      let v := Vec.ext g u (B j) &&& BitVec.ofNat u (s.bits - 1)
      have hv : v.toNat = c j := masked_low hu g (B j)
      have k1 := hl.set (hf.y j hj) (mk v)
      refine ⟨_, mk (if left then Vec.ext g u (A j) <<< v.toNat else if g then (Vec.ext g u (A j)).sshiftRight v.toNat else Vec.ext g u (A j) >>> v.toNat), _, k1, ?_, W.store _, ?_⟩
      · unfold wrapMid
        rw [line_cons (line_get (c := ⟨ls, st, m'⟩) hy), line_cons (hc _ _ _ _),
          line_cons (line_do rfl (W.bin most .and _ _ _ _ m' rfl)), line_cons (line_set sy),
          line_cons (line_get (c := ⟨_, st, m'⟩) (by rw [List.getElem?_set_ne (hf.xy j hj).symm]; exact hx)),
          line_cons (line_get (c := ⟨_, _, m'⟩) (List.getElem?_set_self sy))]
        exact line_do rfl (W.bin most _ _ _ _ st m' (shiftOp_eval left g _ _ (by have q := hcs j; rw [← hv] at q; exact Nat.lt_of_lt_of_le q hu)))
      · rw [octet_pow, Nat.mod_eq_of_lt (BitVec.isLt _), hv]
        exact low_same _ _ (shift_low W.pos hu left g _ _)) hl
  refine ⟨ls', _, _, h1, h2, m.puts_wrote _ n (bytes_pos s) _, ?_⟩
  rw [lane_wrapEach left hn hk]
  refine congrArg _ (row_congr fun i hi => ?_)
  have e : cell s.bytes (m.slice pb.toNat (n * s.bytes)) i = (tyOf g s.bits).rep (num g (B i)) := by
    rw [rep_eq, ofInt_num]; exact (cell_word s _ _).symm
  rw [e, ← cell_word s (m.slice pa.toNat (n * s.bytes)) i]
  cases left
  · simp only [Bool.false_eq_true, ite_false]
    exact (total_shr s.pos (bits_dvd s) g (A i) _)
  · simp only [ite_true]
    exact (total_shl s.pos (bits_dvd s) g (A i) _)

end

end Wasm.VecIr
