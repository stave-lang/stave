import Wasm.VecCopy

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes
open Ir (LaneOp TrapKind)
open Ir.Soft (El)

section

variable {R : Regs} {most N n : Nat} {pa pb pd : BitVec 32} {w : Value} {T : Ir.Types} {k kr kb : Ir.Key} {g : Bool} {s : Shape}
  {ls st : List Value} {m : Memory}

theorem free_plain {i : Instr} (h : (match i with | .localGet _ | .localSet _ | .localTee _ => false | _ => true) = true) :
    (∀ x, i ≠ .localGet x) ∧ (∀ x, i ≠ .localSet x) ∧ (∀ x, i ≠ .localTee x) := by
  refine ⟨?_, ?_, ?_⟩ <;> (rintro x rfl; cases h)

theorem line_do {i : Instr} (h : (match i with | .localGet _ | .localSet _ | .localTee _ => false | _ => true) = true) {st' : List Value} {m' : Memory}
    (hp : plain most i st m = .ok st' m') : line most [i] ⟨ls, st, m⟩ = some ⟨ls, st', m'⟩ :=
  line_plain hp (free_plain h).1 (free_plain h).2.1 (free_plain h).2.2

theorem calc_line {so : StoreOp} {ar b' : Nat} {calc_ : Nat → List Instr} {f : Nat → Nat} (hb' : so.bytes = b') (ht : ∀ j, j < n → Free R N (R.t j))
    (hd : pd.toNat + n * b' ≤ m.size)
    (hm : ∀ j, j < n → ∀ ls, Held R N pa w pd ls → ∃ ls' v z, Held R N pa w pd ls' ∧
      line most (calc_ j) ⟨ls, st, m.puts pd.toNat b' f j⟩ = some ⟨ls', v :: st, m.puts pd.toNat b' f j⟩ ∧
      so.number v = some z ∧ z % 256 ^ b' = f j % 256 ^ b') (hl : Held R N pa w pd ls) :
    ∃ ls', Held R N pa w pd ls' ∧
      line most ((List.range n).flatMap fun j => calc_ j ++ laneOut R so ar b' j) ⟨ls, st, m⟩ = some ⟨ls', st, m.puts pd.toNat b' f n⟩ := by
  refine lanes_line (fun j hj ls hl => ?_) n (Nat.le_refl n) ls hl
  obtain ⟨l1, v, z, h1, e1, hv, hz⟩ := hm j hj ls hl
  obtain ⟨l2, h2, e2⟩ := laneOut_line (most := most) (st := st) (al := ar) h1 (ht j hj) hb' hj hd hv hz
  exact ⟨l2, h2, by rw [line_append, e1, Option.bind_some, e2]⟩

def shiftOp (left g : Bool) : IntBin := if left then .shl else if g then .shrS else .shrU

def shiftMid (R : Regs) (s : Shape) (op : IntBin) (j : Nat) : List Instr :=
  [.localSet (R.x j), .localGet (R.x j), .localGet R.b, .intBin (wordTy s) op]

theorem shift_plain (left : Bool) (hk : Ir.Soft.shape T k = ⟨laneTy g s, n⟩) (hb : (Ir.Soft.shape T kb).n = 1) (hf : Fits R N n) {al ar : Nat}
    {z : Int} {c : Nat} (hc : c = (z % (s.bits : Int)).toNat) (hw : w = if s = .b64 then .i64 (BitVec.ofNat 64 c) else .i32 (BitVec.ofNat 32 c))
    (ha : Room m pa pd (n * s.bytes) (n * s.bytes)) (hl : Held R N pa w pd ls) :
    ∃ ls' m' bs, Held R N pa w pd ls' ∧
      line most ((List.range n).flatMap (unLane R (laneLoad g s) (laneStore s) al s.bytes ar s.bytes id (shiftMid R s (shiftOp left g)))) ⟨ls, st, m⟩ =
        some ⟨ls', st, m'⟩ ∧ m.Wrote m' pd.toNat bs ∧
      Ir.Soft.lane T (if left then .vecShlWrap else .vecShrWrap) [k, k, kb] [.bits (m.slice pa.toNat (n * s.bytes)), .int z] = .ok bs := by
  have hcs : c < s.bits := by
    have hp := s.pos
    have h1 := Int.emod_nonneg z (show (s.bits : Int) ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos z (show (0 : Int) < s.bits by omega)
    omega
  obtain ⟨u, mk, W, hmk⟩ : ∃ u mk, Wide s u mk ∧ w = mk (BitVec.ofNat u c) := by
    by_cases hs : s = .b64
    · subst hs; exact ⟨64, .i64, wide64, hw⟩
    · exact ⟨32, .i32, wide32 hs, by rw [hw, ite_eq_right hs]⟩
  have hu := W.low
  have hcu : c < 2 ^ u := Nat.lt_trans (Nat.lt_of_lt_of_le hcs hu) Nat.lt_two_pow_self
  have hev : ∀ x : BitVec u, (shiftOp left g).eval x (BitVec.ofNat u c) = .ok (if left then x <<< c else if g then x.sshiftRight c else x >>> c) := by
    intro x
    have e : (BitVec.ofNat u c).toNat % u = c := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcu, Nat.mod_eq_of_lt (by omega)]
    cases left <;> cases g <;> simp only [shiftOp, Bool.false_eq_true, ite_false, ite_true, IntBin.eval, e]
  obtain ⟨ls', h1, h2⟩ := un_line (R := R) (N := N) (most := most) (st := st) (m := m) (al := al) (ar := ar) (n := n) (n' := n) (at_ := id)
    (f := fun i => let x := lift g u s.bits (cell s.bytes (m.slice pa.toNat (n * s.bytes)) i)
      (if left then x <<< c else if g then x.sshiftRight c else x >>> c).toNat)
    (mid := shiftMid R s (shiftOp left g)) (laneLoad_bytes g s) (laneStore_bytes s) hf.t (fun j hj => hj) ha.a ha.d ha.apart
    (fun j hj ls m' hl => by
      have k1 := hl.set (hf.x j hj) (mk (lift g u s.bits (cell s.bytes (m.slice pa.toNat (n * s.bytes)) j)))
      have sx : R.x j < ls.length := by rw [hl.size]; exact (hf.x j hj).size
      refine ⟨_, _, _, k1, ?_, W.store _, rfl⟩
      unfold shiftMid
      simp only [id_eq]
      rw [W.load, line_cons (line_set sx), line_cons (line_get (c := ⟨_, st, m'⟩) (v := mk _) (by rw [List.getElem?_set_self sx])),
        line_cons (line_get (c := ⟨_, _, m'⟩) (v := w) k1.b), hmk]
      exact line_do rfl (W.bin most _ _ _ _ st m' (hev _))) hl
  exact ⟨ls', _, _, h1, h2, m.puts_wrote _ n (bytes_pos s) _, lanes_shift left hu hk hb _ z hc⟩

theorem amount_mask {u b : Nat} (hb : 2 ^ b < 2 ^ u) (z : Int) :
    BitVec.ofInt u z &&& BitVec.ofNat u (2 ^ b - 1) = BitVec.ofNat u (z % ((2 ^ b : Nat) : Int)).toNat := by
  have hbu : b < u := (Nat.pow_lt_pow_iff_right (by decide)).mp hb
  have hp := Nat.two_pow_pos b
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 2 ^ b - 1) (by omega), Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofInt]
  have h1 := Int.emod_nonneg z (show ((2 ^ b : Nat) : Int) ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos z (show (0 : Int) < ((2 ^ b : Nat) : Int) by omega)
  rw [Nat.mod_eq_of_lt (a := (z % ((2 ^ b : Nat) : Int)).toNat) (by omega)]
  have h3 := Int.emod_nonneg z (show ((2 ^ u : Nat) : Int) ≠ 0 by have := Nat.two_pow_pos u; omega)
  have h4 : ((2 ^ b : Nat) : Int) ∣ ((2 ^ u : Nat) : Int) := by exact_mod_cast Nat.pow_dvd_pow 2 (Nat.le_of_lt hbu)
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod, Int.toNat_of_nonneg h3, Int.toNat_of_nonneg h1, Int.emod_emod_of_dvd z h4]

def countMid (s : Shape) (clz : Bool) : List Instr :=
  .intUn (wordTy s) (if clz then .clz else .popcnt) :: if clz && decide (s.bits < 32) then [.i32Const (BitVec.ofNat 32 (32 - s.bits)), .intBin .i32 .sub] else []

theorem ext_test {u : Nat} (h : s.bits ≤ u) (x i : Nat) (hx : x < 2 ^ s.bits) : (lift false u s.bits x).toNat = x := by
  have := i
  show ((BitVec.ofNat s.bits x).setWidth u).toNat = x
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) h))]

theorem bits_more (b d x : Nat) (hx : x < 2 ^ b) : Ir.bitsOf (b + d) x = Ir.bitsOf b x ++ List.replicate d false := by
  unfold Ir.bitsOf
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.ext_getElem?
  intro i
  by_cases hi : i < d
  · simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some, Function.comp, List.getElem?_replicate, ite_eq_left hi]
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

def lead (b x : Nat) : Nat := ((Ir.bitsOf b x).reverse.takeWhile (!·)).length

theorem lead_more (b d x : Nat) (hx : x < 2 ^ b) : lead (b + d) x = d + lead b x := by
  unfold lead
  rw [bits_more b d x hx, List.reverse_append, List.reverse_replicate, List.takeWhile_append_of_pos (by simp), List.length_append, List.length_replicate]

theorem lead_le (b x : Nat) : lead b x ≤ b := by
  unfold lead
  have h := (List.takeWhile_sublist (fun x : Bool => !x) (l := (Ir.bitsOf b x).reverse)).length_le
  rwa [List.length_reverse, bits_len] at h

theorem pop_more (b d x : Nat) (hx : x < 2 ^ b) : pop (b + d) x = pop b x := by
  unfold pop
  rw [bits_more b d x hx, List.filter_append, List.length_append]
  simp

theorem total_clz {w : Nat} (hw : 0 < w) (g : Bool) (a b : BitVec w) :
    Ir.Soft.total (.int (tyOf g w)) .clz a.toNat b.toNat = lead w a.toNat % 2 ^ w := by
  rw [total_of hw g _ (by decide) (by decide)]
  simp only [Ir.Total.int, rep_num, ofInt_nat, BitVec.toNat_ofNat]; rfl

theorem count_plain (clz : Bool) (hk : Ir.Soft.shape T k = ⟨laneTy g s, n⟩) (hf : Fits R N n) {al ar : Nat}
    (ha : Room m pa pd (n * s.bytes) (n * s.bytes)) (hl : Held R N pa w pd ls) :
    ∃ ls' m' bs, Held R N pa w pd ls' ∧
      line most ((List.range n).flatMap (unLane R (laneLoad false s) (laneStore s) al s.bytes ar s.bytes id fun _ => countMid s clz)) ⟨ls, st, m⟩ =
        some ⟨ls', st, m'⟩ ∧ m.Wrote m' pd.toNat bs ∧
      Ir.Soft.lane T (if clz then .vecClz else .vecPopcount) [k, k] [.bits (m.slice pa.toNat (n * s.bytes))] = .ok bs := by
  obtain ⟨ls', h1, h2⟩ := un_line (R := R) (N := N) (pa := pa) (w := w) (pd := pd) (most := most) (st := st) (m := m) (al := al) (ar := ar) (n := n) (n' := n) (at_ := id)
    (f := fun i => (if clz then lead else pop) s.bits (cell s.bytes (m.slice pa.toNat (n * s.bytes)) i))
    (mid := fun _ => countMid s clz) (laneLoad_bytes false s) (laneStore_bytes s) hf.t (fun j hj => hj) ha.a ha.d ha.apart
    (fun j hj ls m' hl => by
      have hx := cell_lt (b := s.bytes) (i := j) (bs := m.slice pa.toNat (n * s.bytes))
      rw [octet_pow] at hx
      show ∃ ls' v z, _ ∧ line most _ ⟨_, (laneLoad false s).value (cell s.bytes _ j) :: _, _⟩ = _ ∧ _
      generalize cell s.bytes (m.slice pa.toNat (n * s.bytes)) j = x at *
      by_cases hs : s = .b64
      · subst hs
        rw [laneLoad_word]
        have e : (lift false 64 64 x).toNat = x := ext_test (s := .b64) (by decide) x 0 hx
        cases clz
        · refine ⟨ls, .i64 (IntUn.popcnt.eval (lift false 64 64 x)), _, hl, rfl, rfl, ?_⟩
          simp only [IntUn.eval, e, Bool.false_eq_true, ite_false, BitVec.toNat_ofNat]
          exact Nat.mod_mod _ _
        · refine ⟨ls, .i64 (IntUn.clz.eval (lift false 64 64 x)), _, hl, rfl, rfl, ?_⟩
          simp only [IntUn.eval, e, ite_true, BitVec.toNat_ofNat]
          exact Nat.mod_mod _ _
      · have h32 : s.bits ≤ 32 := by cases s <;> first | exact absurd rfl hs | decide
        rw [laneLoad_value false s hs]
        have e : (lift false 32 s.bits x).toNat = x := ext_test h32 x 0 hx
        obtain ⟨d, hd⟩ : ∃ d, 32 = s.bits + d := ⟨32 - s.bits, by omega⟩
        cases clz
        · refine ⟨ls, .i32 (IntUn.popcnt.eval (lift false 32 s.bits x)), _, hl, ?_, laneStore_number s hs _, ?_⟩
          · unfold countMid wordTy; rw [ite_eq_right hs]; rfl
          · simp only [IntUn.eval, e, Bool.false_eq_true, ite_false, BitVec.toNat_ofNat]
            show pop 32 x % 2 ^ 32 % _ = pop s.bits x % _
            have hp := pop_more s.bits d x hx
            rw [← hd] at hp
            have hq := pop_le 32 x
            rw [Nat.mod_eq_of_lt (a := pop 32 x) (by omega), hp]
        · have hp := lead_more s.bits d x hx
          rw [← hd] at hp
          have hq := lead_le s.bits x
          refine ⟨ls, .i32 (BitVec.ofNat 32 (lead s.bits x)), _, hl, ?_, laneStore_number s hs _, ?_⟩
          · unfold countMid wordTy
            rw [ite_eq_right hs]
            simp only [ite_true, Bool.true_and]
            have h0 : line most [.intUn .i32 .clz] ⟨ls, .i32 (lift false 32 s.bits x) :: st, m'⟩ = some ⟨ls, .i32 (BitVec.ofNat 32 (lead 32 x)) :: st, m'⟩ := by
              rw [line_do rfl (st' := .i32 (IntUn.clz.eval (lift false 32 s.bits x)) :: st) (m' := m') rfl]
              simp only [IntUn.eval, e]; rfl
            rw [line_cons h0]
            by_cases h9 : s.bits < 32
            · rw [ite_eq_left (decide_eq_true h9)]
              rw [line_cons (c' := ⟨ls, .i32 (BitVec.ofNat 32 (32 - s.bits)) :: .i32 (BitVec.ofNat 32 (lead 32 x)) :: st, m'⟩) rfl,
                line_do rfl (st' := .i32 (BitVec.ofNat 32 (lead 32 x) - BitVec.ofNat 32 (32 - s.bits)) :: st) (m' := m') rfl]
              congr 4
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
              omega
            · rw [ite_eq_right (by simpa using h9), show lead 32 x = lead s.bits x by omega]; rfl
          · simp only [ite_true, BitVec.toNat_ofNat]
            rw [Nat.mod_eq_of_lt (a := lead s.bits x) (by omega)]) hl
  refine ⟨ls', _, _, h1, h2, m.puts_wrote _ n (bytes_pos s) _, ?_⟩
  cases clz
  · simp only [Bool.false_eq_true, ite_false]
    rw [lane_cell1 rfl hk hk, laneTy_bytes]
    refine congrArg _ (row_low fun i hi => ?_)
    rw [laneTy, ← cell_word s _ i, show (0 : Nat) = (0 : BitVec s.bits).toNat by simp, total_popcount s.pos, octet_pow]
    simp only [VecUn.eval, BitVec.toNat_ofNat]
    exact Nat.mod_mod _ _
  · simp only [ite_true]
    rw [lane_cell1 rfl hk hk, laneTy_bytes]
    refine congrArg _ (row_low fun i hi => ?_)
    rw [laneTy, ← cell_word s _ i, show (0 : Nat) = (0 : BitVec s.bits).toNat by simp, total_clz s.pos, octet_pow, cell_word]
    exact Nat.mod_mod _ _

end

end Wasm.VecIr
