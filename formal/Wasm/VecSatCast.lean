import Wasm.VecSatLane

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes
open Ir (LaneOp TrapKind)
open Ir.Soft (El)

def castHi (g : Bool) (s : Shape) (gd : Bool) (sd : Shape) : Option Int :=
  if (tyOf gd sd.bits).hi < (tyOf g s.bits).hi then some (tyOf gd sd.bits).hi else none

def castLo (g : Bool) (s : Shape) (gd : Bool) (sd : Shape) : Option Int :=
  if g = true ∧ (tyOf g s.bits).lo < (tyOf gd sd.bits).lo then some (tyOf gd sd.bits).lo else none

theorem lo_zero (g : Bool) (w : Nat) : (tyOf g w).lo ≤ 0 := by
  have := half_pos w
  cases g <;> simp only [Ir.IT.lo, tyOf, Bool.false_eq_true, ite_false, ite_true] <;> omega

theorem hi_zero (g : Bool) (w : Nat) : 0 ≤ (tyOf g w).hi := by
  have h1 := half_pos w
  have h2 : (0 : Int) < 2 ^ w := Int.pow_pos (by decide)
  cases g <;> simp only [Ir.IT.hi, tyOf, Bool.false_eq_true, ite_false, ite_true] <;> omega

theorem view_word (g : Bool) (s : Shape) : (tyOf g 64).lo ≤ (tyOf g s.bits).lo ∧ (tyOf g s.bits).hi ≤ (tyOf g 64).hi := by
  cases s <;> cases g <;> decide

section

variable {R : Regs} {most N n : Nat} {pa pb pd : BitVec 32} {w : Value} {T : Ir.Types} {k kr : Ir.Key} {g gd : Bool} {s sd : Shape}
  {ls st : List Value} {m : Memory}

def clampCode (q : Nat) (g : Bool) (s : Shape) (gd : Bool) (sd : Shape) : List Part :=
  .do_ (extCode g s ++ [.localSet q]) :: (limitCode q g (castHi g s gd sd) (castLo g s gd sd) ++ [.do_ (.localGet q :: lowCode gd sd)])

theorem clamp_run {q : Nat} (hq : q < ls.length) (x : Nat) : ∃ z' r v,
    run most (clampCode q g s gd sd) ⟨ls, (laneLoad g s).value x :: st, m⟩ = some ⟨(ls.set q z').set q (.i64 v), r :: st, m⟩ ∧
      ∃ z, (laneStore sd).number r = some z ∧
        z % 256 ^ sd.bytes = (BitVec.ofInt sd.bits ((tyOf gd sd.bits).clamp (num g (BitVec.ofNat s.bits x)))).toNat := by
  have hr := num_range s.pos g (BitVec.ofNat s.bits x)
  have hw := view_word g s
  have hz : InView g (num g (BitVec.ofNat s.bits x)) := ⟨Int.le_trans hw.1 hr.1, Int.le_trans hr.2 hw.2⟩
  have hs : q < (ls.set q (.i64 (BitVec.ofInt 64 (num g (BitVec.ofNat s.bits x))))).length := by rw [List.length_set]; exact hq
  obtain ⟨r, z, e1, e2, e3⟩ := low_line (most := most) (st := st) (m := m)
    (ls := (ls.set q (.i64 (BitVec.ofInt 64 (num g (BitVec.ofNat s.bits x))))).set q (.i64 (BitVec.ofInt 64 ((tyOf gd sd.bits).clamp (num g (BitVec.ofNat s.bits x)))))) gd sd
    (BitVec.ofInt 64 ((tyOf gd sd.bits).clamp (num g (BitVec.ofNat s.bits x))))
  refine ⟨.i64 (BitVec.ofInt 64 (num g (BitVec.ofNat s.bits x))), r, BitVec.ofInt 64 ((tyOf gd sd.bits).clamp (num g (BitVec.ofNat s.bits x))), ?_, z, e2, ?_⟩
  · unfold clampCode
    rw [run_do (c' := ⟨_, st, m⟩) (by rw [line_append, extCode, word_line, Option.bind_some, line_set hq]),
      limit_run (t := tyOf gd sd.bits) (hi := castHi g s gd sd) (lo := castLo g s gd sd) (List.getElem?_set_self hq) hz
        (by
          unfold castHi
          by_cases h : (tyOf gd sd.bits).hi < (tyOf g s.bits).hi
          · rw [ite_eq_left h]
            exact .inl ⟨rfl, Int.le_trans (lo_zero g 64) (hi_zero gd _), Int.le_trans (Int.le_of_lt h) hw.2⟩
          · rw [ite_eq_right h]
            exact .inr ⟨rfl, Int.le_trans hr.2 (Int.not_lt.mp h)⟩)
        (by
          unfold castLo
          by_cases h : g = true ∧ (tyOf g s.bits).lo < (tyOf gd sd.bits).lo
          · rw [ite_eq_left h]
            exact .inl ⟨rfl, h.1, Int.le_trans hw.1 (Int.le_of_lt h.2), Int.le_trans (lo_zero gd _) (hi_zero g 64)⟩
          · rw [ite_eq_right h]
            refine .inr ⟨rfl, ?_⟩
            by_cases hg : g = true
            · exact Int.le_trans (Int.not_lt.mp fun k => h ⟨hg, k⟩) hr.1
            · have hg' : g = false := by simpa using hg
              subst hg'
              exact Int.le_trans (lo_zero gd _) (Int.natCast_nonneg _))
        (lo_hi sd gd), run_one, line_cons (line_get (c := ⟨_, st, m⟩) (List.getElem?_set_self hs)), e1]
  · rw [e3, low_ofInt (by cases sd <;> decide)]

theorem sat_conv (x : Nat) : (Ir.Soft.convert .sat (laneTy g s) (laneTy gd sd) x).getD 0 =
    (tyOf gd sd.bits).rep ((tyOf gd sd.bits).clamp ((tyOf g s.bits).wrap (x : Nat))) := rfl

theorem castSat_plain (hr : Ir.Soft.shape T kr = ⟨laneTy gd sd, n⟩) (hk : Ir.Soft.shape T k = ⟨laneTy g s, n⟩) (hf : Fits R N n) {q : Nat → Nat}
    (hq : ∀ j, j < n → Free R N (q j)) (ha : Room m pa pd (n * s.bytes) (n * sd.bytes)) {al ar : Nat} (hl : Held R N pa w pd ls) :
    ∃ ls' m' bs, Held R N pa w pd ls' ∧
      run most ((List.range n).flatMap fun j => (.do_ (laneIn R.a (laneLoad g s) al s.bytes j) :: clampCode (q j) g s gd sd) ++ [.do_ (laneOut R (laneStore sd) ar sd.bytes j)])
        ⟨ls, st, m⟩ = some ⟨ls', st, m'⟩ ∧ m.Wrote m' pd.toNat bs ∧
      Ir.Soft.lane T .vecCastSat [kr, k] [.bits (m.slice pa.toNat (n * s.bytes))] = .ok bs := by
  let x := fun j => cell s.bytes (m.slice pa.toNat (n * s.bytes)) j
  obtain ⟨ls', h1, h2⟩ := calc_run (R := R) (N := N) (pa := pa) (w := w) (pd := pd) (most := most) (st := st) (m := m) (ar := ar) (n := n)
    (calc_ := fun j => .do_ (laneIn R.a (laneLoad g s) al s.bytes j) :: clampCode (q j) g s gd sd)
    (f := fun j => (BitVec.ofInt sd.bits ((tyOf gd sd.bits).clamp (num g (BitVec.ofNat s.bits (x j))))).toNat) (laneStore_bytes sd) hf.t ha.d
    (fun j hj ls hl => by
      have sq := (hq j hj).size
      rw [← hl.size] at sq
      obtain ⟨z', r, v, e1, z, e2, e3⟩ := clamp_run (most := most) (st := st)
        (m := m.puts pd.toNat sd.bytes (fun j => (BitVec.ofInt sd.bits ((tyOf gd sd.bits).clamp (num g (BitVec.ofNat s.bits (x j))))).toNat) j) (g := g) (s := s) (gd := gd) (sd := sd) sq (x j)
      refine ⟨_, r, z, (hl.set (hq j hj) z').set (hq j hj) (.i64 v), ?_, e2, ?_⟩
      · rw [run_do (laneIn_line hl.a (laneLoad_bytes g s) hj ha.a (ha.apart.part (Nat.le_of_lt hj))), e1]
      · rw [e3, octet_pow, Nat.mod_eq_of_lt (BitVec.isLt _)]) hl
  refine ⟨ls', _, _, h1, h2, m.puts_wrote _ n (bytes_pos sd) _, ?_⟩
  rw [lane_cell1 rfl hr hk, laneTy_bytes, laneTy_bytes]
  refine congrArg _ (row_congr fun i hi => ?_)
  rw [sat_conv, rep_eq, ← cell_word s _ i, wrap_num s.pos g]

theorem narrowSat_plain (hr : Ir.Soft.shape T kr = ⟨laneTy gd sd, n + n⟩) (hk : Ir.Soft.shape T k = ⟨laneTy g s, n⟩) (hf : Fits R N (n + n)) {q : Nat → Nat}
    (hq : ∀ j, j < n + n → Free R N (q j)) (ha : Room m pa pd (n * s.bytes) ((n + n) * sd.bytes)) (hb : Room m pb pd (n * s.bytes) ((n + n) * sd.bytes)) {al ar : Nat}
    (hl : Held R N pa (.i32 pb) pd ls) :
    ∃ ls' m' bs, Held R N pa (.i32 pb) pd ls' ∧
      run most ((List.range (n + n)).flatMap fun j => (.do_ (laneIn (if j < n then R.a else R.b) (laneLoad g s) al s.bytes (if j < n then j else j - n)) ::
        clampCode (q j) g s gd sd) ++ [.do_ (laneOut R (laneStore sd) ar sd.bytes j)]) ⟨ls, st, m⟩ = some ⟨ls', st, m'⟩ ∧ m.Wrote m' pd.toNat bs ∧
      Ir.Soft.lane T .vecNarrowSat [kr, k, k] [.bits (m.slice pa.toNat (n * s.bytes)), .bits (m.slice pb.toNat (n * s.bytes))] = .ok bs := by
  let x := fun j => if j < n then cell s.bytes (m.slice pa.toNat (n * s.bytes)) j else cell s.bytes (m.slice pb.toNat (n * s.bytes)) (j - n)
  let f := fun j => (BitVec.ofInt sd.bits ((tyOf gd sd.bits).clamp (num g (BitVec.ofNat s.bits (x j))))).toNat
  obtain ⟨ls', h1, h2⟩ := calc_run (R := R) (N := N) (pa := pa) (w := .i32 pb) (pd := pd) (most := most) (st := st) (m := m) (ar := ar) (n := n + n)
    (calc_ := fun j => .do_ (laneIn (if j < n then R.a else R.b) (laneLoad g s) al s.bytes (if j < n then j else j - n)) :: clampCode (q j) g s gd sd)
    (f := f) (laneStore_bytes sd) hf.t ha.d
    (fun j hj ls hl => by
      have hin : line most (laneIn (if j < n then R.a else R.b) (laneLoad g s) al s.bytes (if j < n then j else j - n)) ⟨ls, st, m.puts pd.toNat sd.bytes f j⟩ =
          some ⟨ls, (laneLoad g s).value (x j) :: st, m.puts pd.toNat sd.bytes f j⟩ := by
        by_cases h : j < n
        · have hx : x j = cell s.bytes (m.slice pa.toNat (n * s.bytes)) j := ite_eq_left h
          rw [ite_eq_left h, ite_eq_left h, hx]
          exact laneIn_line hl.a (laneLoad_bytes g s) h ha.a (ha.apart.part (Nat.le_of_lt hj))
        · have hx : x j = cell s.bytes (m.slice pb.toNat (n * s.bytes)) (j - n) := ite_eq_right h
          rw [ite_eq_right h, ite_eq_right h, hx]
          exact laneIn_line hl.b (laneLoad_bytes g s) (by omega) hb.a (hb.apart.part (Nat.le_of_lt hj))
      have sq := (hq j hj).size
      rw [← hl.size] at sq
      obtain ⟨z', r, v, e1, z, e2, e3⟩ := clamp_run (most := most) (st := st) (m := m.puts pd.toNat sd.bytes f j) (g := g) (s := s) (gd := gd) (sd := sd) sq (x j)
      refine ⟨_, r, z, (hl.set (hq j hj) z').set (hq j hj) (.i64 v), ?_, e2, ?_⟩
      · rw [run_do hin, e1]
      · rw [e3, octet_pow, Nat.mod_eq_of_lt (BitVec.isLt _)]) hl
  refine ⟨ls', _, _, h1, h2, m.puts_wrote _ (n + n) (bytes_pos sd) _, ?_⟩
  rw [lane_narrow (.inl rfl) hr hk, laneTy_bytes, laneTy_bytes]
  refine congrArg _ (row_congr fun i hi => ?_)
  show (Ir.Soft.convert .sat (laneTy g s) (laneTy gd sd) (x i)).getD 0 = _
  have hx : (BitVec.ofNat s.bits (x i)).toNat = x i := by
    show (BitVec.ofNat s.bits (if i < n then _ else _)).toNat = if i < n then _ else _
    split <;> exact cell_word s _ _
  have e := wrap_num s.pos g (BitVec.ofNat s.bits (x i))
  rw [hx] at e
  rw [sat_conv, rep_eq, e]

end

end Wasm.VecIr
