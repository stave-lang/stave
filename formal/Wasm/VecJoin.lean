import Wasm.VecSums

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes
open Ir (LaneOp TrapKind)
open Ir.Soft (El)

section

variable {most n : Nat} {pa : BitVec 32} {T : Ir.Types} {k kr : Ir.Key} {g : Bool} {s : Shape} {ls st : List Value} {m : Memory}

def joinStep (g : Bool) (s : Shape) (c q : Nat) : LaneOp → Option (List Instr)
  | .vecReduceAddWrap => some [.localGet c, .localGet q, .intBin (wordTy s) .add]
  | .vecReduceAnd => some [.localGet c, .localGet q, .intBin (wordTy s) .and]
  | .vecReduceOr => some [.localGet c, .localGet q, .intBin (wordTy s) .or]
  | .vecReduceMin => some [.localGet q, .localGet c, .localGet q, .localGet c, .intRel (wordTy s) (if g then .ltS else .ltU), .select]
  | .vecReduceMax => some [.localGet q, .localGet c, .localGet q, .localGet c, .intRel (wordTy s) (if g then .gtS else .gtU), .select]
  | _ => none

def exactJoin (o : LaneOp) : Bool := o == .vecReduceMin || o == .vecReduceMax

def Near' (o : LaneOp) (g : Bool) {u w : Nat} (x : BitVec u) (v : BitVec w) : Prop := if exactJoin o then x = Vec.ext g u v else x.setWidth w = v

theorem Near'.ext {o : LaneOp} {u : Nat} (hu : s.bits ≤ u) (v : BitVec s.bits) : Near' o g (Vec.ext g u v) v := by
  unfold Near'
  split
  · rfl
  · exact ext_low g hu v

theorem Near'.low {o : LaneOp} {u : Nat} (hu : s.bits ≤ u) {x : BitVec u} {v : BitVec s.bits} (h : Near' o g x v) : x.setWidth s.bits = v := by
  unfold Near' at h
  split at h
  · rw [h]; exact ext_low g hu v
  · exact h

theorem join_step {o : LaneOp} {code : List Instr} {c q : Nat} {f : Nat → Nat → Nat} (hc : joinStep g s c q o = some code)
    (hf : reduceOf (laneTy g s) o = some f) {u : Nat} {mk : BitVec u → Value} (W : Wide s u mk) {x : BitVec u} {v y : BitVec s.bits}
    (hx : Near' o g x v) (h1 : ls[c]? = some (mk x)) (h2 : ls[q]? = some (mk (Vec.ext g u y))) :
    ∃ x', line most code ⟨ls, st, m⟩ = some ⟨ls, mk x' :: st, m⟩ ∧ Near' o g x' (BitVec.ofNat s.bits (f v.toNat y.toNat)) := by
  have hu := W.low
  have hp := s.pos
  cases o <;> simp only [joinStep] at hc <;> first | contradiction | (cases hc; cases hf)
  · refine ⟨x + Vec.ext g u y, ?_, ?_⟩
    · rw [line_cons (line_get (c := ⟨ls, st, m⟩) h1), line_cons (line_get (c := ⟨ls, _, m⟩) h2)]
      exact line_do rfl (W.bin most _ _ _ _ st m rfl)
    · have hl := hx.low hu
      unfold laneTy
      rw [total_add hp]
      show BitVec.setWidth _ _ = _
      rw [BitVec.setWidth_add _ _ hu, hl, ext_low g hu, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · have hx' : x = Vec.ext g u v := hx
    subst hx'
    refine ⟨Vec.ext g u (if (if g then IntRel.ltS else .ltU).eval (Vec.ext g u y) (Vec.ext g u v) then y else v), ?_, ?_⟩
    · rw [line_cons (line_get (c := ⟨ls, st, m⟩) h2), line_cons (line_get (c := ⟨ls, _, m⟩) h1), line_cons (line_get (c := ⟨ls, _, m⟩) h2),
        line_cons (line_get (c := ⟨ls, _, m⟩) h1), line_cons (line_do rfl (W.rel most _ _ _ _ m)), line_select, ← apply_ite mk, ← apply_ite (Vec.ext g u)]
    · show Vec.ext g u _ = Vec.ext g u _
      congr 1
      have hm := reduce_merges g s (o := .vecReduceMin) rfl rfl
      rw [hm.comm _ _ v.isLt y.isLt, rel_lift W.pos hu (o := .lt) rfl]
      unfold laneTy
      rw [least_of hp, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      cases g <;> rfl
  · have hx' : x = Vec.ext g u v := hx
    subst hx'
    refine ⟨Vec.ext g u (if (if g then IntRel.gtS else .gtU).eval (Vec.ext g u y) (Vec.ext g u v) then y else v), ?_, ?_⟩
    · rw [line_cons (line_get (c := ⟨ls, st, m⟩) h2), line_cons (line_get (c := ⟨ls, _, m⟩) h1), line_cons (line_get (c := ⟨ls, _, m⟩) h2),
        line_cons (line_get (c := ⟨ls, _, m⟩) h1), line_cons (line_do rfl (W.rel most _ _ _ _ m)), line_select, ← apply_ite mk, ← apply_ite (Vec.ext g u)]
    · show Vec.ext g u _ = Vec.ext g u _
      congr 1
      have hm := reduce_merges g s (o := .vecReduceMax) rfl rfl
      rw [hm.comm _ _ v.isLt y.isLt, rel_lift W.pos hu (o := .gt) rfl]
      unfold laneTy
      rw [most_of hp, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      cases g <;> rfl
  · refine ⟨x &&& Vec.ext g u y, ?_, ?_⟩
    · rw [line_cons (line_get (c := ⟨ls, st, m⟩) h1), line_cons (line_get (c := ⟨ls, _, m⟩) h2)]
      exact line_do rfl (W.bin most _ _ _ _ st m rfl)
    · have hl := hx.low hu
      unfold laneTy
      rw [total_and hp]
      show BitVec.setWidth _ _ = _
      rw [BitVec.setWidth_and, hl, ext_low g hu, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · refine ⟨x ||| Vec.ext g u y, ?_, ?_⟩
    · rw [line_cons (line_get (c := ⟨ls, st, m⟩) h1), line_cons (line_get (c := ⟨ls, _, m⟩) h2)]
      exact line_do rfl (W.bin most _ _ _ _ st m rfl)
    · have hl := hx.low hu
      unfold laneTy
      rw [total_or hp]
      show BitVec.setWidth _ _ = _
      rw [BitVec.setWidth_or, hl, ext_low g hu, BitVec.ofNat_toNat, BitVec.setWidth_eq]

def normCode (g : Bool) (s : Shape) : List Instr :=
  match s with
  | .b8 => if g then [.cvt .ext8] else [.i32Const 0xff, .intBin .i32 .and]
  | .b16 => if g then [.cvt .ext16] else [.i32Const 0xffff, .intBin .i32 .and]
  | _ => []

theorem norm_line {u : Nat} {mk : BitVec u → Value} (hw : (u = 64 ∧ s = .b64 ∧ HEq mk Value.i64) ∨ (u = 32 ∧ s ≠ .b64 ∧ HEq mk Value.i32)) (x : BitVec u) :
    line most (normCode g s) ⟨ls, mk x :: st, m⟩ = some ⟨ls, mk (Vec.ext g u (x.setWidth s.bits)) :: st, m⟩ := by
  rcases hw with ⟨rfl, rfl, h⟩ | ⟨rfl, hs, h⟩
  · cases h
    simp only [normCode, line]
    have e : Vec.ext g 64 (x.setWidth Shape.b64.bits) = x := by cases g <;> simp [Vec.ext, Shape.bits]
    rw [e]
  · cases h
    cases s
    · cases g
      · simp only [normCode, Bool.false_eq_true, ite_false]
        rw [line_cons (c' := ⟨ls, .i32 0xff :: .i32 x :: st, m⟩) rfl, line_do rfl (st' := .i32 (x &&& 0xff) :: st) (m' := m) rfl]
        congr 4
        apply BitVec.eq_of_toNat_eq
        simp only [Vec.ext, Bool.false_eq_true, ite_false, Shape.bits, BitVec.toNat_setWidth, BitVec.toNat_and]
        rw [show (0xff : BitVec 32).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
        omega
      · rfl
    · cases g
      · simp only [normCode, Bool.false_eq_true, ite_false]
        rw [line_cons (c' := ⟨ls, .i32 0xffff :: .i32 x :: st, m⟩) rfl, line_do rfl (st' := .i32 (x &&& 0xffff) :: st) (m' := m) rfl]
        congr 4
        apply BitVec.eq_of_toNat_eq
        simp only [Vec.ext, Bool.false_eq_true, ite_false, Shape.bits, BitVec.toNat_setWidth, BitVec.toNat_and]
        rw [show (0xffff : BitVec 32).toNat = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
        omega
      · rfl
    · simp only [normCode, line]
      have e : Vec.ext g 32 (x.setWidth Shape.b32.bits) = x := by cases g <;> simp [Vec.ext, Shape.bits]
      rw [e]
    · exact absurd rfl hs

def joinCode (g : Bool) (s : Shape) (a c q al n : Nat) (step : List Instr) : List Instr :=
  laneIn a (laneLoad g s) al s.bytes 0 ++ [.localSet c] ++
    ((List.range n).flatMap fun j => laneIn a (laneLoad g s) al s.bytes (j + 1) ++ [.localSet q] ++ step ++ [.localSet c]) ++ [.localGet c] ++ normCode g s

theorem wide_kind (s : Shape) : ∃ u mk, Wide s u mk ∧ ((u = 64 ∧ s = .b64 ∧ HEq mk Value.i64) ∨ (u = 32 ∧ s ≠ .b64 ∧ HEq mk Value.i32)) := by
  by_cases hs : s = .b64
  · subst hs; exact ⟨64, .i64, wide64, .inl ⟨rfl, rfl, HEq.rfl⟩⟩
  · exact ⟨32, .i32, wide32 hs, .inr ⟨rfl, hs, HEq.rfl⟩⟩

theorem laneIn_plain {r : Nat} (hr : ls[r]? = some (.i32 pa)) {lo : LoadOp} {al b j : Nat} (hb : lo.bytes = b) (hj : j < n)
    (hs : pa.toNat + n * b ≤ m.size) : line most (laneIn r lo al b j) ⟨ls, st, m⟩ = some ⟨ls, lo.value (cell b (m.slice pa.toNat (n * b)) j) :: st, m⟩ :=
  laneIn_line (q := pa.toNat + n * b) (b' := 0) (k := 0) (f := id) (n := n) hr hb hj hs (.inl (Nat.le_refl _))

theorem reduce_plain {er : El} {i : Nat} (hi : i ≤ 7) {o : LaneOp} {step : List Instr} {a c q al : Nat} {f : Nat → Nat → Nat}
    (hc : joinStep g s c q o = some step) (hf : reduceOf (laneTy g s) o = some f) (hr : Ir.Soft.shape T kr = ⟨er, 1⟩)
    (hk : Ir.Soft.shape T k = ⟨laneTy g s, 2 ^ i⟩) (h1 : a ≠ c) (h2 : a ≠ q) (h3 : c ≠ q) (h4 : c < ls.length) (h5 : q < ls.length)
    (ha : ls[a]? = some (.i32 pa)) (hs : pa.toNat + 2 ^ i * s.bytes ≤ m.size) :
    ∃ ls' u mk v, Wide s u mk ∧ line most (joinCode g s a c q al (2 ^ i - 1) step) ⟨ls, st, m⟩ = some ⟨ls', mk (Vec.ext g u v) :: st, m⟩ ∧
      Ir.Soft.lane T o [kr, k] [.bits (m.slice pa.toNat (2 ^ i * s.bytes))] = .ok (Ir.bytes er.bytes (v : BitVec s.bits).toNat) := by
  obtain ⟨u, mk, W, hw⟩ := wide_kind s
  have hp := Nat.two_pow_pos i
  let x := cell s.bytes (m.slice pa.toNat (2 ^ i * s.bytes))
  have key : ∀ j, j ≤ 2 ^ i - 1 → ∃ ls' y, line most (laneIn a (laneLoad g s) al s.bytes 0 ++ [.localSet c] ++
      ((List.range j).flatMap fun j => laneIn a (laneLoad g s) al s.bytes (j + 1) ++ [.localSet q] ++ step ++ [.localSet c])) ⟨ls, st, m⟩ =
        some ⟨ls', st, m⟩ ∧ ls'.length = ls.length ∧ ls'[a]? = some (.i32 pa) ∧ ls'[c]? = some (mk y) ∧
        Near' o g y (BitVec.ofNat s.bits (chain f x j)) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨ls.set c (mk (lift g u s.bits (x 0))), lift g u s.bits (x 0), ?_, by rw [List.length_set], by rw [List.getElem?_set_ne h1.symm]; exact ha,
        by rw [List.getElem?_set_self h4], Near'.ext W.low _⟩
      rw [List.range_zero, List.flatMap_nil, List.append_nil, line_append, laneIn_plain ha (laneLoad_bytes g s) hp hs, Option.bind_some, W.load]
      exact line_set h4
    | succ j ih =>
      intro hj
      obtain ⟨l1, y, e1, n1, a1, c1, r1⟩ := ih (by omega)
      have g1 : (l1.set q (mk (lift g u s.bits (x (j + 1)))))[c]? = some (mk y) := by rw [List.getElem?_set_ne h3.symm]; exact c1
      have g2 : (l1.set q (mk (lift g u s.bits (x (j + 1)))))[q]? = some (mk (Vec.ext g u (BitVec.ofNat s.bits (x (j + 1))))) := by
        rw [List.getElem?_set_self (by omega)]; rfl
      obtain ⟨y', e2, r2⟩ := join_step (most := most) (st := st) (m := m) hc hf W r1 g1 g2
      refine ⟨(l1.set q (mk (lift g u s.bits (x (j + 1))))).set c (mk y'), y', ?_, by rw [List.length_set, List.length_set]; exact n1,
        by rw [List.getElem?_set_ne h1.symm, List.getElem?_set_ne h2.symm]; exact a1,
        by rw [List.getElem?_set_self (by rw [List.length_set]; omega)], ?_⟩
      · rw [List.range_succ, List.flatMap_append, ← List.append_assoc, line_append, e1, Option.bind_some, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, line_append, line_append, line_append, laneIn_plain a1 (laneLoad_bytes g s) (show j + 1 < 2 ^ i by omega) hs, Option.bind_some, W.load,
          line_set (by omega), Option.bind_some]
        rw [e2, Option.bind_some]
        exact line_set (by rw [List.length_set]; omega)
      · have hm : ∀ z, z < 2 ^ s.bits → (BitVec.ofNat s.bits z).toNat = z := fun z h => by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
        have hx : ∀ i, x i < 2 ^ s.bits := fun l => by
          have h : cell s.bytes (m.slice pa.toNat (2 ^ i * s.bytes)) l < 256 ^ s.bytes := cell_lt
          rw [octet_pow] at h; exact h
        have M := reduce_merges g s (o := o) (by cases o <;> simp only [joinStep] at hc <;> first | contradiction | rfl) hf
        rw [hm _ (chain_keep M hx j), hm _ (hx _)] at r2
        exact r2
  obtain ⟨l1, y, e1, n1, a1, c1, r1⟩ := key (2 ^ i - 1) (Nat.le_refl _)
  have M := reduce_merges g s (o := o) (by cases o <;> simp only [joinStep] at hc <;> first | contradiction | rfl) hf
  have hx : ∀ i, x i < 2 ^ s.bits := fun j => by
    have h : cell s.bytes (m.slice pa.toNat (2 ^ i * s.bytes)) j < 256 ^ s.bytes := cell_lt
    rw [octet_pow] at h; exact h
  refine ⟨l1, u, mk, BitVec.ofNat s.bits (chain f x (2 ^ i - 1)), W, ?_, ?_⟩
  · unfold joinCode
    rw [line_append, line_append, e1, Option.bind_some, line_get (c := ⟨l1, st, m⟩) c1, Option.bind_some, norm_line hw, r1.low W.low]
  · rw [lanes_reduce hi (by cases o <;> simp only [joinStep] at hc <;> first | contradiction | rfl) hf hr hk, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (chain_keep M hx _)]

end

end Wasm.VecIr
