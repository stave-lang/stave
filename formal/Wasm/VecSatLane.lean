import Wasm.VecClamp

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes
open Ir (LaneOp TrapKind)
open Ir.Soft (El)

inductive SatOp | add | sub | mul deriving DecidableEq, Repr

def SatOp.code : SatOp → IntBin | .add => .add | .sub => .sub | .mul => .mul
def SatOp.lane : SatOp → LaneOp | .add => .vecAddSat | .sub => .vecSubSat | .mul => .vecMulSat
def SatOp.total : SatOp → Ir.Total | .add => .addSat | .sub => .subSat | .mul => .mulSat
def SatOp.int : SatOp → Int → Int → Int | .add, a, b => a + b | .sub, a, b => a - b | .mul, a, b => a * b
def SatOp.signed (o : SatOp) (g : Bool) : Bool := g || o == .sub
def SatOp.hi (o : SatOp) (g : Bool) (s : Shape) : Option Int := if g || o != .sub then some (tyOf g s.bits).hi else none
def SatOp.lo (o : SatOp) (g : Bool) (s : Shape) : Option Int := if g || o == .sub then some (tyOf g s.bits).lo else none

theorem SatOp.eval (o : SatOp) (a b : Int) : o.code.eval (BitVec.ofInt 64 a) (BitVec.ofInt 64 b) = .ok (BitVec.ofInt 64 (o.int a b)) := by
  cases o
  · exact congrArg Except.ok (BitVec.ofInt_add _ _).symm
  · exact congrArg Except.ok (ofInt_sub _ _).symm
  · exact congrArg Except.ok (BitVec.ofInt_mul _ _).symm

theorem sat_range (o : SatOp) (s : Shape) (hs : s ≠ .b64) (g : Bool) (x y : BitVec s.bits) :
    InView (o.signed g) (o.int (num g x) (num g y)) ∧ InView (o.signed g) (tyOf g s.bits).hi ∧ InView (o.signed g) (tyOf g s.bits).lo ∧
      (o.hi g s = none → o.int (num g x) (num g y) ≤ (tyOf g s.bits).hi) ∧ (o.lo g s = none → (tyOf g s.bits).lo ≤ o.int (num g x) (num g y)) := by
  have hx := num_range s.pos g x
  have hy := num_range s.pos g y
  unfold InView
  generalize num g x = a at *
  generalize num g y = b at *
  cases s <;> first | exact absurd rfl hs | skip
  all_goals
    cases g <;> cases o <;> simp only [Ir.IT.lo, Ir.IT.hi, tyOf, Shape.bits, SatOp.signed, SatOp.int, SatOp.hi, SatOp.lo, Bool.false_eq_true, ite_false, ite_true] at *
  all_goals
    simp only [show ((2 : Int) ^ 8 - 1) = 255 by decide, show ((2 : Int) ^ (8 - 1) - 1) = 127 by decide, show (-(2 : Int) ^ (8 - 1)) = -128 by decide,
      show ((2 : Int) ^ 16 - 1) = 65535 by decide, show ((2 : Int) ^ (16 - 1) - 1) = 32767 by decide, show (-(2 : Int) ^ (16 - 1)) = -32768 by decide,
      show ((2 : Int) ^ 32 - 1) = 4294967295 by decide, show ((2 : Int) ^ (32 - 1) - 1) = 2147483647 by decide,
      show (-(2 : Int) ^ (32 - 1)) = -2147483648 by decide, show ((2 : Int) ^ 64 - 1) = 18446744073709551615 by decide,
      show ((2 : Int) ^ (64 - 1) - 1) = 9223372036854775807 by decide, show (-(2 : Int) ^ (64 - 1)) = -9223372036854775808 by decide] at *
    simp (config := { decide := true }) only [ite_true, ite_false, false_implies, true_implies, and_true, true_and]
  all_goals
    first
      | omega
      | (have h := box_nat (M := 255) hx.1 hx.2 hy.1 hy.2; omega)
      | (have h := box_nat (M := 65535) hx.1 hx.2 hy.1 hy.2; omega)
      | (have h := box_nat (M := 4294967295) hx.1 hx.2 hy.1 hy.2; omega)
      | (have h := box_int (H := 128) (a := a) (b := b) (by omega) (by omega) (by omega) (by omega); omega)
      | (have h := box_int (H := 32768) (a := a) (b := b) (by omega) (by omega) (by omega) (by omega); omega)
      | (have h := box_int (H := 2147483648) (a := a) (b := b) (by omega) (by omega) (by omega) (by omega); omega)

section

variable {R : Regs} {most N n : Nat} {pa pb pd : BitVec 32} {w : Value} {T : Ir.Types} {k kr : Ir.Key} {g : Bool} {s : Shape}
  {ls st : List Value} {m : Memory}

def extCode (g : Bool) (s : Shape) : List Instr := if s = .b64 then [] else [.cvt (if g then .extendS else .extendU)]

def satCode (R : Regs) (q : Nat → Nat) (g : Bool) (s : Shape) (o : SatOp) (al j : Nat) : List Part :=
  .do_ ((laneIn R.a (laneLoad g s) al s.bytes j ++ [.localSet (R.x j)]) ++ (laneIn R.b (laneLoad g s) al s.bytes j ++ [.localSet (R.y j)])) ::
  .do_ ((.localGet (R.x j) :: extCode g s) ++ (.localGet (R.y j) :: extCode g s) ++ [.intBin .i64 o.code, .localSet (q j)]) ::
  (limitCode (q j) (o.signed g) (o.hi g s) (o.lo g s) ++ [.do_ [.localGet (q j), .cvt .wrap]])

theorem sat_plain (o : SatOp) (hs : s ≠ .b64) (hk : Ir.Soft.shape T k = ⟨laneTy g s, n⟩) (hf : Fits R N n) {q : Nat → Nat} (hq : ∀ j, j < n → Free R N (q j))
    (ha : Room m pa pd (n * s.bytes) (n * s.bytes)) (hb : Room m pb pd (n * s.bytes) (n * s.bytes)) {al ar : Nat} (hl : Held R N pa (.i32 pb) pd ls) :
    ∃ ls' m' bs, Held R N pa (.i32 pb) pd ls' ∧
      run most ((List.range n).flatMap fun j => satCode R q g s o al j ++ [.do_ (laneOut R (laneStore s) ar s.bytes j)]) ⟨ls, st, m⟩ = some ⟨ls', st, m'⟩ ∧
      m.Wrote m' pd.toNat bs ∧
      Ir.Soft.lane T o.lane [k, k, k] [.bits (m.slice pa.toNat (n * s.bytes)), .bits (m.slice pb.toNat (n * s.bytes))] = .ok bs := by
  let x := fun j => BitVec.ofNat s.bits (cell s.bytes (m.slice pa.toNat (n * s.bytes)) j)
  let y := fun j => BitVec.ofNat s.bits (cell s.bytes (m.slice pb.toNat (n * s.bytes)) j)
  let z := fun j => (tyOf g s.bits).clamp (o.int (num g (x j)) (num g (y j)))
  have h32 : s.bits ≤ 32 := by cases s <;> first | exact absurd rfl hs | decide
  obtain ⟨ls', h1, h2⟩ := calc_run (R := R) (N := N) (pa := pa) (w := .i32 pb) (pd := pd) (most := most) (st := st) (m := m) (ar := ar) (n := n)
    (calc_ := satCode R q g s o al) (f := fun j => (BitVec.ofInt s.bits (z j)).toNat) (laneStore_bytes s) hf.t ha.d
    (fun j hj ls hl => by
      generalize hm' : m.puts pd.toNat s.bytes (fun j => (BitVec.ofInt s.bits (z j)).toNat) j = m'
      have i1 := laneIn_line (most := most) (st := st) (al := al) (f := fun j => (BitVec.ofInt s.bits (z j)).toNat) (k := j) hl.a (laneLoad_bytes g s) hj ha.a (ha.apart.part (Nat.le_of_lt hj))
      have k1 := hl.set (hf.x j hj) ((laneLoad g s).value (cell s.bytes (m.slice pa.toNat (n * s.bytes)) j))
      have i2 := laneIn_line (most := most) (st := st) (al := al) (f := fun j => (BitVec.ofInt s.bits (z j)).toNat) (k := j) k1.b (laneLoad_bytes g s) hj hb.a (hb.apart.part (Nat.le_of_lt hj))
      have k2 := k1.set (hf.y j hj) ((laneLoad g s).value (cell s.bytes (m.slice pb.toNat (n * s.bytes)) j))
      have k3 := k2.set (hq j hj) (.i64 (BitVec.ofInt 64 (o.int (num g (x j)) (num g (y j)))))
      have k4 := k3.set (hq j hj) (.i64 (BitVec.ofInt 64 (z j)))
      rw [hm'] at i1 i2
      have sx : R.x j < ls.length := by rw [hl.size]; exact (hf.x j hj).size
      have sy : R.y j < (ls.set (R.x j) ((laneLoad g s).value (cell s.bytes (m.slice pa.toNat (n * s.bytes)) j))).length := by rw [k1.size]; exact (hf.y j hj).size
      have sq := (hq j hj).size
      rw [← k2.size] at sq
      have sq' := (hq j hj).size
      rw [← k3.size] at sq'
      have hr := sat_range o s hs g (x j) (y j)
      refine ⟨_, .i32 ((BitVec.ofInt 64 (z j)).setWidth 32), _, k4, ?_, laneStore_number s hs _, ?_⟩
      · unfold satCode
        rw [run_do (c' := ⟨_, st, m'⟩) (by rw [line_append, line_append, i1, Option.bind_some, line_set sx, Option.bind_some, line_append, i2, Option.bind_some, line_set sy]),
          run_do (c' := ⟨_, st, m'⟩) (by
            rw [line_append, line_append, line_cons (line_get (c := ⟨_, st, m'⟩) (by rw [List.getElem?_set_ne (hf.xy j hj).symm, List.getElem?_set_self sx])), extCode, word_line,
              Option.bind_some, line_cons (line_get (c := ⟨_, _, m'⟩) (by rw [List.getElem?_set_self sy])), word_line, Option.bind_some,
              line_cons (line_do (st' := .i64 (BitVec.ofInt 64 (o.int (num g (x j)) (num g (y j)))) :: st) (m' := m') rfl (by simp only [plain, o.eval]; rfl)), line_set sq]),
          limit_run (t := tyOf g s.bits) (hi := o.hi g s) (lo := o.lo g s) (List.getElem?_set_self sq) hr.1
            (by
              by_cases h : (g || o != .sub) = true
              · exact .inl ⟨by unfold SatOp.hi; rw [ite_eq_left h], hr.2.1⟩
              · have e : o.hi g s = none := by unfold SatOp.hi; rw [ite_eq_right h]
                exact .inr ⟨e, hr.2.2.2.1 e⟩)
            (by
              by_cases h : (g || o == .sub) = true
              · exact .inl ⟨by unfold SatOp.lo; rw [ite_eq_left h], h, hr.2.2.1⟩
              · have e : o.lo g s = none := by unfold SatOp.lo; rw [ite_eq_right h]
                exact .inr ⟨e, hr.2.2.2.2 e⟩)
            (lo_hi s g), run_one, line_cons (line_get (c := ⟨_, st, m'⟩) (List.getElem?_set_self sq'))]
        rfl
      · rw [octet_pow, Nat.mod_eq_of_lt (BitVec.isLt _)]
        exact low_same _ _ (by rw [low_ofInt (by decide), low_ofInt h32])) hl
  refine ⟨ls', _, _, h1, h2, m.puts_wrote _ n (bytes_pos s) _, ?_⟩
  rw [lane_cell2 (f := Ir.Soft.total (laneTy g s) o.total) (by cases o <;> rfl) hk hk hk, laneTy_bytes]
  refine congrArg _ (row_congr fun i hi => ?_)
  rw [← cell_word s _ i, ← cell_word s (m.slice pb.toNat (n * s.bytes)) i, laneTy, total_of s.pos g _ (by cases o <;> decide) (by cases o <;> decide)]
  cases o <;> rfl

end

end Wasm.VecIr
