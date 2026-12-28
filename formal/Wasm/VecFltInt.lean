import Wasm.VecAskCast

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes
open Ir (LaneOp)

section

variable {R : Regs} {most N n : Nat} {pa pb pd : BitVec 32} {w : Value} {ls st : List Value} {m : Memory} {t : FltTy} {T : Ir.Types} {kr k : Ir.Key} {g : Bool} {s : Shape}

def guard32 (q : Nat) (r : IntRel) (k : Int) : List Part :=
  [.do_ [.localGet q, .i32Const (BitVec.ofInt 32 k), .intRel .i32 r], .when_ [.i32Const (BitVec.ofInt 32 k), .localSet q]]

theorem guard32_run {q : Nat} {r : IntRel} {k : Int} {v : BitVec 32} (hq : ls[q]? = some (.i32 v)) (ps : List Part) :
    run most (guard32 q r k ++ ps) ⟨ls, st, m⟩ =
      run most ps ⟨ls.set q (.i32 (if r.eval v (BitVec.ofInt 32 k) then BitVec.ofInt 32 k else v)), st, m⟩ := by
  have hs : q < ls.length := (List.getElem?_eq_some_iff.mp hq).1
  show run most (.do_ _ :: .when_ _ :: ps) _ = _
  rw [run_do (c' := ⟨ls, bool (r.eval v (BitVec.ofInt 32 k)) :: st, m⟩) (by rw [line_cons (line_get (c := ⟨ls, st, m⟩) hq)]; rfl)]
  refine run_cons ?_
  cases r.eval v (BitVec.ofInt 32 k) with
  | true =>
    show line most [.i32Const (BitVec.ofInt 32 k), .localSet q] ⟨ls, st, m⟩ = _
    rw [line_cons (c' := ⟨ls, .i32 (BitVec.ofInt 32 k) :: st, m⟩) rfl, line_set hs]; rfl
  | false =>
    show some (Cfg.mk ls st m) = _
    simp only [Bool.false_eq_true, ite_false]
    rw [set_same hq]

def limit32 (q : Nat) (hi lo : Int) : List Part := .do_ [.localSet q] :: (guard32 q .gtS hi ++ (guard32 q .ltS lo ++ [.do_ [.localGet q]]))

def InWord (z : Int) : Prop := -(2 ^ 31) ≤ z ∧ z < 2 ^ 31

theorem word_int {z : Int} (h : InWord z) : (BitVec.ofInt 32 z).toInt = z := by
  unfold InWord at h
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem limit32_run {q : Nat} {hi lo : Int} {v : BitVec 32} (hq : q < ls.length) (h1 : InWord hi) (h2 : InWord lo) :
    ∃ r1 r : BitVec 32, r.toInt = max lo (min hi v.toInt) ∧ run most (limit32 q hi lo) ⟨ls, .i32 v :: st, m⟩ = some ⟨ls.set q (.i32 r1), .i32 r :: st, m⟩ := by
  have gt : ∀ a b : BitVec 32, IntRel.gtS.eval a b = decide (b.toInt < a.toInt) := fun a b => rel_num true (o := .gt) (r := .gtS) rfl a b
  have lt : ∀ a b : BitVec 32, IntRel.ltS.eval a b = decide (a.toInt < b.toInt) := fun a b => rel_num true (o := .lt) (r := .ltS) rfl a b
  let a : BitVec 32 := if IntRel.gtS.eval v (BitVec.ofInt 32 hi) then BitVec.ofInt 32 hi else v
  let b : BitVec 32 := if IntRel.ltS.eval a (BitVec.ofInt 32 lo) then BitVec.ofInt 32 lo else a
  have ha : a.toInt = min hi v.toInt := by
    show (if IntRel.gtS.eval v (BitVec.ofInt 32 hi) then BitVec.ofInt 32 hi else v).toInt = _
    rw [gt, word_int h1]
    by_cases c : hi < v.toInt
    · rw [ite_eq_left (decide_eq_true c), word_int h1]; omega
    · rw [ite_eq_right (by simpa using c)]; omega
  have hb : b.toInt = max lo (min hi v.toInt) := by
    show (if IntRel.ltS.eval a (BitVec.ofInt 32 lo) then BitVec.ofInt 32 lo else a).toInt = _
    rw [lt, word_int h2, ha]
    by_cases c : min hi v.toInt < lo
    · rw [ite_eq_left (decide_eq_true c), word_int h2]; omega
    · rw [ite_eq_right (by simpa using c), ha]; omega
  refine ⟨b, b, hb, ?_⟩
  unfold limit32
  have l1 : q < (ls.set q (.i32 v)).length := by rw [List.length_set]; exact hq
  have l2 : q < ((ls.set q (.i32 v)).set q (.i32 a)).length := by rw [List.length_set]; exact l1
  rw [run_do (line_set hq), guard32_run (List.getElem?_set_self hq), guard32_run (List.getElem?_set_self l1), run_one,
    line_get (c := ⟨_, st, m⟩) (List.getElem?_set_self l2)]
  rw [List.set_set, List.set_set]

theorem clamp_num {w : Nat} (hw : 0 < w) (g : Bool) (z : Int) : num g (clamp w g z) = max (tyOf g w).lo (min (tyOf g w).hi z) := by
  have hp := Nat.two_pow_pos w
  have e : clamp w g z = BitVec.ofInt w (max (tyOf g w).lo (min (tyOf g w).hi z)) := by cases g <;> rfl
  have hh : (tyOf g w).lo ≤ (tyOf g w).hi := by
    have := num_range hw g (0 : BitVec w)
    omega
  rw [e, num_ofInt hw g (by omega) (by omega)]

def tight (s : Shape) : Bool := s = .b8 || s = .b16

def toIntCode (q : Nat) (t : FltTy) (g : Bool) (s : Shape) : List Part :=
  .do_ [.cvt (.truncSat (intOf s) t (g || tight s))] :: if tight s then limit32 q (tyOf g s.bits).hi (tyOf g s.bits).lo else []

theorem sat_small (hs : tight s = true) (x : Nat) : BitVec.ofInt s.bits (max (tyOf g s.bits).lo (min (tyOf g s.bits).hi (t.sat true x : BitVec 32).toInt)) = t.sat g x := by
  have key : ∀ z z' : Int, max (tyOf g s.bits).lo (min (tyOf g s.bits).hi (max (-(2 ^ 31)) (min (2 ^ 31 - 1) z))) = max (tyOf g s.bits).lo (min (tyOf g s.bits).hi z') →
      BitVec.ofInt s.bits (max (tyOf g s.bits).lo (min (tyOf g s.bits).hi (clamp 32 true z).toInt)) = clamp s.bits g z' := by
    intro z z' h
    have e : (clamp 32 true z).toInt = max (-(2 ^ 31)) (min (2 ^ 31 - 1) z) := clamp_num (by decide) true z
    rw [e, h]
    cases g <;> rfl
  unfold FltTy.sat
  cases hr : t.fmt.read x with
  | nan =>
    dsimp only
    cases s <;> first | (cases g <;> decide) | exact absurd hs (by decide)
  | inf neg =>
    dsimp only
    refine key _ _ ?_
    cases s <;> first | (cases g <;> cases neg <;> decide) | exact absurd hs (by decide)
  | fin neg q e =>
    dsimp only
    refine key _ _ ?_
    generalize Ir.Soft.signed neg (if 0 ≤ e then q * 2 ^ e.toNat else q / 2 ^ (-e).toNat) = z
    cases s <;> first
      | (cases g <;> simp only [tyOf, Ir.IT.lo, Ir.IT.hi, Shape.bits] <;> simp <;> omega)
      | exact absurd hs (by decide)

theorem trunc_line (sg : Bool) (it : IntTy) {x : Nat} (hx : x < 2 ^ t.shape.bits) : line most [.cvt (.truncSat it t sg)] ⟨ls, t.value x :: st, m⟩ =
    some ⟨ls, (match it with | .i32 => .i32 (t.sat sg x) | .i64 => .i64 (t.sat sg x)) :: st, m⟩ := by
  refine line_plain ?_ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
  cases it <;> simp only [plain, Cvt.eval, number_value t hx, Option.map_some]

theorem toInt_run {q : Nat} (hq : q < ls.length) {x : Nat} (hx : x < 2 ^ t.shape.bits) : ∃ ls' r z, (ls' = ls ∨ ∃ v, ls' = ls.set q v) ∧
    run most (toIntCode q t g s) ⟨ls, t.value x :: st, m⟩ = some ⟨ls', r :: st, m⟩ ∧ (laneStore s).number r = some z ∧
      z % 256 ^ s.bytes = (t.sat g x : BitVec s.bits).toNat := by
  unfold toIntCode
  rw [run_do (trunc_line _ _ hx)]
  by_cases hs : tight s = true
  · rw [ite_eq_left hs, hs, Bool.or_true]
    have hw : intOf s = .i32 := by cases s <;> first | rfl | exact absurd hs (by decide)
    have hb : s ≠ .b64 := fun e => by subst e; exact absurd hs (by decide)
    have r1 : InWord (tyOf g s.bits).hi ∧ InWord (tyOf g s.bits).lo := by
      unfold InWord
      cases s <;> first | (cases g <;> decide) | exact absurd hs (by decide)
    obtain ⟨v1, r, e1, e2⟩ := limit32_run (most := most) (st := st) (m := m) (v := (t.sat true x : BitVec 32)) hq r1.1 r1.2
    refine ⟨ls.set q (.i32 v1), .i32 r, r.toNat, .inr ⟨.i32 v1, rfl⟩, ?_, laneStore_number s hb r, ?_⟩
    · rw [hw]; exact e2
    · rw [← sat_small hs x, ← e1, octet_pow]
      have : (BitVec.ofInt 32 r.toInt).toNat = r.toNat := by rw [BitVec.ofInt_toInt]
      cases s <;> first
        | (show r.toNat % 2 ^ 8 = (BitVec.ofInt 8 r.toInt).toNat; rw [BitVec.toNat_ofInt, BitVec.toInt_eq_toNat_cond]; split <;> omega)
        | (show r.toNat % 2 ^ 16 = (BitVec.ofInt 16 r.toInt).toNat; rw [BitVec.toNat_ofInt, BitVec.toInt_eq_toNat_cond]; split <;> omega)
        | exact absurd hs (by decide)
  · rw [ite_eq_right hs]
    have hs' : tight s = false := by simpa using hs
    rw [hs', Bool.or_false]
    cases s
    · exact absurd rfl hs
    · exact absurd rfl hs
    · exact ⟨ls, _, _, .inl rfl, rfl, rfl, Nat.mod_eq_of_lt (t.sat g x : BitVec 32).isLt⟩
    · exact ⟨ls, _, _, .inl rfl, rfl, rfl, Nat.mod_eq_of_lt (t.sat g x : BitVec 64).isLt⟩

theorem castFI_plain {o : LaneOp} (ho : o = .vecCastSat ∨ o = .vecCast ∨ o = .vecCastRound) (hr : Ir.Soft.shape T kr = ⟨laneTy g s, n⟩) (hk : Ir.Soft.shape T k = ⟨fltEl t, n⟩)
    (hf : Fits R N n) {q : Nat → Nat} (hq : ∀ j, j < n → Free R N (q j)) (ha : Room m pa pd (n * t.shape.bytes) (n * s.bytes)) {al ar : Nat} (hl : Held R N pa w pd ls) :
    ∃ ls' m' bs, Held R N pa w pd ls' ∧
      run most ((List.range n).flatMap fun j => (.do_ (laneIn R.a (FltTy.ld t) al t.shape.bytes j) :: toIntCode (q j) t g s) ++ [.do_ (laneOut R (laneStore s) ar s.bytes j)])
        ⟨ls, st, m⟩ = some ⟨ls', st, m'⟩ ∧ m.Wrote m' pd.toNat bs ∧
      Ir.Soft.lane T o [kr, k] [.bits (m.slice pa.toNat (n * t.shape.bytes))] = .ok bs := by
  let x := fun j => cell t.shape.bytes (m.slice pa.toNat (n * t.shape.bytes)) j
  let f := fun j => (t.sat g (x j) : BitVec s.bits).toNat
  obtain ⟨ls', h1, h2⟩ := calc_run (R := R) (N := N) (pa := pa) (w := w) (pd := pd) (most := most) (st := st) (m := m) (ar := ar) (n := n)
    (calc_ := fun j => .do_ (laneIn R.a (FltTy.ld t) al t.shape.bytes j) :: toIntCode (q j) t g s) (f := f) (laneStore_bytes s) hf.t ha.d
    (fun j hj ls hl => by
      have sq := (hq j hj).size
      rw [← hl.size] at sq
      obtain ⟨l1, r, z, e0, e1, e2, e3⟩ := toInt_run (most := most) (st := st) (m := m.puts pd.toNat s.bytes f j) (g := g) (s := s) sq (cell_flt t (m.slice pa.toNat (n * t.shape.bytes)) j)
      refine ⟨l1, r, z, ?_, ?_, e2, ?_⟩
      · rcases e0 with rfl | ⟨v, rfl⟩
        · exact hl
        · exact hl.set (hq j hj) v
      · rw [run_do (laneIn_line hl.a (ld_bytes t) hj ha.a (ha.apart.part (Nat.le_of_lt hj))), ld_value]
        exact e1
      · rw [e3, octet_pow, Nat.mod_eq_of_lt (BitVec.isLt _)]) hl
  refine ⟨ls', _, _, h1, h2, m.puts_wrote _ n (bytes_pos s) _, ?_⟩
  rcases ho with rfl | rfl | rfl
  · rw [lane_cell1 rfl hr hk, laneTy_bytes, fltEl_bytes]
    exact congrArg _ (row_congr fun i _ => sat_ir (.inl rfl) t g s _)
  · rw [lane_cell1 rfl hr hk, laneTy_bytes, fltEl_bytes]
    exact congrArg _ (row_congr fun i _ => sat_ir (.inr (.inl rfl)) t g s _)
  · rw [lane_cell1 rfl hr hk, laneTy_bytes, fltEl_bytes]
    exact congrArg _ (row_congr fun i _ => sat_ir (.inr (.inr rfl)) t g s _)

end

end Wasm.VecIr
