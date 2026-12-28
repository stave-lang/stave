import Wasm.VecNum

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes
open Ir (LaneOp TrapKind)
open Ir.Soft (El)

theorem fits_wide (g : Bool) (z : Int) : (tyOf g 64).fits z = if g then decide (-9223372036854775808 ≤ z) && decide (z ≤ 9223372036854775807) else decide (0 ≤ z) && decide (z ≤ 18446744073709551615) := by
  cases g <;> rfl

theorem xor_apart (p q : Prop) [Decidable p] [Decidable q] : (decide p ^^ decide q) = true ↔ ¬ (p ↔ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem test_fits (sub g : Bool) (a b : BitVec 64) :
    wideTest sub g a b (if sub then a - b else a + b) = !(tyOf g 64).fits (if sub then num g a - num g b else num g a + num g b) := by
  rw [fits_wide]
  have h1 := BitVec.toInt_lt (x := a)
  have h2 := BitVec.le_toInt (x := a)
  have h3 := BitVec.toInt_lt (x := b)
  have h4 := BitVec.le_toInt (x := b)
  have h5 := a.isLt
  have h6 := b.isLt
  cases g with
  | false =>
    show wideTest sub false a b _ = !(decide (0 ≤ (if sub then (a.toNat : Int) - b.toNat else (a.toNat : Int) + b.toNat)) && decide ((if sub then (a.toNat : Int) - b.toNat else (a.toNat : Int) + b.toNat) ≤ 18446744073709551615))
    cases sub
    · show IntRel.ltU.eval (a + b) a = _
      rw [ltU_lt, BitVec.toNat_add, Bool.eq_iff_iff]
      simp only [Bool.false_eq_true, ite_false, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega
    · show IntRel.ltU.eval a b = _
      rw [ltU_lt, Bool.eq_iff_iff]
      simp only [ite_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega
  | true =>
    show wideTest sub true a b _ = !(decide (-9223372036854775808 ≤ (if sub then a.toInt - b.toInt else a.toInt + b.toInt)) && decide ((if sub then a.toInt - b.toInt else a.toInt + b.toInt) ≤ 9223372036854775807))
    cases sub
    · have e : wideTest false true a b (a + b) = ((a.msb ^^ (a + b).msb) && (b.msb ^^ (a + b).msb)) := by
        simp only [wideTest, ite_true, Bool.false_eq_true, ite_false]
        rw [below_zero, BitVec.msb_and, BitVec.msb_xor, BitVec.msb_xor]
      simp only [Bool.false_eq_true, ite_false]
      rw [e, BitVec.msb_eq_toInt, BitVec.msb_eq_toInt, BitVec.msb_eq_toInt, BitVec.toInt_add, Int.bmod_def, Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, xor_apart, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
      generalize a.toInt = x at *
      generalize b.toInt = y at *
      split <;> omega
    · have e : wideTest true true a b (a - b) = ((a.msb ^^ b.msb) && (a.msb ^^ (a - b).msb)) := by
        simp only [wideTest, ite_true]
        rw [below_zero, BitVec.msb_and, BitVec.msb_xor, BitVec.msb_xor]
      simp only [ite_true]
      rw [e, BitVec.msb_eq_toInt, BitVec.msb_eq_toInt, BitVec.msb_eq_toInt, BitVec.toInt_sub, Int.bmod_def, Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, xor_apart, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
      generalize a.toInt = x at *
      generalize b.toInt = y at *
      split <;> omega

section

variable {R : Regs} {most N n : Nat} {pa pb pd : BitVec 32} {w : Value} {T : Ir.Types} {k kr : Ir.Key} {g : Bool} {s : Shape}
  {ls st : List Value} {m : Memory}

def goodLane (o : SatOp) (g : Bool) (s : Shape) (a b : List UInt8) (i : Nat) : Bool :=
  (tyOf g s.bits).fits (o.int (num g (BitVec.ofNat s.bits (cell s.bytes a i))) (num g (BitVec.ofNat s.bits (cell s.bytes b i))))

def sumLane (o : SatOp) (g : Bool) (s : Shape) (a b : List UInt8) (i : Nat) : Nat :=
  (BitVec.ofInt s.bits (o.int (num g (BitVec.ofNat s.bits (cell s.bytes a i))) (num g (BitVec.ofNat s.bits (cell s.bytes b i))))).toNat

theorem lane_checked (o : SatOp) (hr : Ir.Soft.shape T k = ⟨laneTy g s, n⟩) (a b : List UInt8) :
    Ir.Soft.lane T o.checked [kr, k, k] [.bits a, .bits b] =
      .ok (Ir.Soft.option T kr (if (List.range n).all (goodLane o g s a b) then some (row n s.bytes (sumLane o g s a b)) else none)) := by
  have e5 : Ir.Soft.lane T o.checked [kr, k, k] [.bits a, .bits b] =
      .ok (Ir.Soft.option T kr ((Ir.Soft.sequence (((List.range n).map (cell s.bytes a)).zipWith
        (fun a b => (Ir.Soft.arith (.int (tyOf g s.bits)) o.arith a b).toOption) ((List.range n).map (cell s.bytes b)))).map (Ir.Soft.pack ⟨laneTy g s, n⟩))) := by
    cases o <;> simp only [Ir.Soft.lane, SatOp.checked, SatOp.arith, List.headD_cons, List.getD_cons_zero, List.getD_cons_succ, hr, lanes_cell, laneTy_bytes] <;> rfl
  rw [e5, zip_range]
  have e6 : ((List.range n).map fun i => (Ir.Soft.arith (.int (tyOf g s.bits)) o.arith (cell s.bytes a i) (cell s.bytes b i)).toOption) =
      (List.range n).map fun i => if goodLane o g s a b i then some (sumLane o g s a b i) else none := by
    apply List.map_congr_left
    intro i _
    have h := arith_checked s.pos o g (BitVec.ofNat s.bits (cell s.bytes a i)) (BitVec.ofNat s.bits (cell s.bytes b i))
    rw [cell_word, cell_word] at h
    exact h
  rw [e6, all_some]
  cases (List.range n).all (goodLane o g s a b)
  · rfl
  · show Except.ok (Ir.Soft.option T kr (some (Ir.Soft.pack ⟨laneTy g s, n⟩ ((List.range n).map (sumLane o g s a b))))) = _
    rw [pack_row, laneTy_bytes]; rfl

def wideLane (R : Regs) (ok : Nat) (q v : Nat → Nat) (g : Bool) (o : SatOp) (mid : Nat → Nest → Nest) (al ar j : Nat) : Nest :=
  .do_ [.localGet ok] (.when_ (.do_ (twoIn R g g .b64 al j ++ ([.i32Const 0, .localSet (v j)] ++ [.localGet (R.x j), .localGet (R.y j), .intBin .i64 o.code, .localSet (q j)]))
    (mid j (.do_ [.localGet (v j)] (.fork (.do_ [.i32Const 0, .localSet ok] .done) (.do_ [.localGet R.d, .localGet (q j), .store (laneStore .b64) ⟨ar, j * 8⟩] .done) .done)))) .done)

def Tests (most : Nat) (R : Regs) (q v : Nat → Nat) (g : Bool) (o : SatOp) (n : Nat) (st : List Value) (mid : Nat → Nest → Nest) : Prop :=
  ∀ (j : Nat), j < n → (∀ t : Nest, t.closed = true → (mid j t).closed = true) ∧ ∀ (l : List Value) (m : Memory) (a b : BitVec 64) (t : Nest) (P : Cfg → Prop),
    l[R.x j]? = some (.i64 a) → l[R.y j]? = some (.i64 b) → l[v j]? = some (.i32 0) → l[q j]? = some (.i64 (BitVec.ofInt 64 (o.int (num g a) (num g b)))) →
    t.Meets most ⟨l.set (v j) (bool (!(tyOf g 64).fits (o.int (num g a) (num g b)))), st, m⟩ P → (mid j t).Meets most ⟨l, st, m⟩ P

theorem checkedWide_plain (o : SatOp) (hr : Ir.Soft.shape T k = ⟨laneTy g .b64, n⟩) (hf : Fits R N n) {ok : Nat} {q v : Nat → Nat} {mid : Nat → Nest → Nest} (hok : Free R N ok)
    (hq : ∀ j, j < n → Free R N (q j) ∧ Free R N (v j) ∧ q j ≠ v j ∧ q j ≠ ok ∧ v j ≠ ok ∧ R.x j ≠ ok ∧ R.y j ≠ ok ∧ R.x j ≠ q j ∧ R.y j ≠ q j ∧ R.x j ≠ v j ∧ R.y j ≠ v j)
    (hmid : Tests most R q v g o n st mid) (ha : Room m pa pd (n * 8) (n * 8)) (hb : Room m pb pd (n * 8) (n * 8)) {al ar : Nat} (hl : Held R N pa (.i32 pb) pd ls) :
    (Nest.do_ [.i32Const 1, .localSet ok] (Nest.all ((List.range n).map (wideLane R ok q v g o mid al ar)))).Meets most ⟨ls, st, m⟩ fun c =>
      c.stack = st ∧ ∃ (good : Bool) (bs : List UInt8), Held R N pa (.i32 pb) pd c.locals ∧ c.locals[ok]? = some (bool good) ∧
        (∃ part : List UInt8, part.length ≤ n * 8 ∧ m.Wrote c.mem pd.toNat part) ∧ (good = true → m.Wrote c.mem pd.toNat bs) ∧
        Ir.Soft.lane T o.checked [kr, k, k] [.bits (m.slice pa.toNat (n * 8)), .bits (m.slice pb.toNat (n * 8))] = .ok (Ir.Soft.option T kr (if good then some bs else none)) := by
  let p := goodLane o g .b64 (m.slice pa.toNat (n * 8)) (m.slice pb.toNat (n * 8))
  let f := sumLane o g .b64 (m.slice pa.toNat (n * 8)) (m.slice pb.toNat (n * 8))
  let I := fun (j : Nat) (ls : List Value) (m' : Memory) => Held R N pa (.i32 pb) pd ls ∧ ∃ e, e ≤ j ∧ m' = m.puts pd.toNat 8 f e ∧ ls[ok]? = some (bool (e == j)) ∧
    (∀ i, i < e → p i = true) ∧ (e < j → p e = false)
  have so_ : ok < ls.length := by rw [hl.size]; exact hok.size
  refine Meets.line (d := ⟨ls.set ok (bool true), st, m⟩) (by rw [line_cons (c' := ⟨ls, .i32 1 :: st, m⟩) rfl]; exact line_set so_) ?_
  have main := Nest.lanes_meet (most := most) (st := st) (n := n) (I := I) (code := wideLane R ok q v g o mid al ar) (fun j hj ls m1 hi => ?_) n 0 (Nat.zero_add n) (ls.set ok (bool true)) m
    ⟨hl.set hok _, 0, Nat.le_refl 0, rfl, List.getElem?_set_self so_, fun i hi => absurd hi (Nat.not_lt_zero i), fun h => absurd h (Nat.lt_irrefl 0)⟩
  · rw [List.range_eq_range']
    refine Nest.Meets.imp _ ?_ _ main
    rintro ⟨l, s', m'⟩ ⟨h0, h1, e, he, hm, hk, hp, hn⟩
    dsimp only at h0 h1 hm hk ⊢
    have hall : (List.range n).all p = (e == n) := by
      by_cases h : e = n
      · subst h
        rw [beq_self_eq_true, List.all_eq_true]
        exact fun i hi => hp i (List.mem_range.mp hi)
      · rw [show (e == n) = false by simpa using h, List.all_eq_false]
        exact ⟨e, List.mem_range.mpr (by omega), by rw [hn (by omega)]; decide⟩
    refine ⟨h0, e == n, row n 8 f, h1, hk, ⟨row e 8 f, ?_, ?_⟩, ?_, ?_⟩
    · rw [row_len]; exact Nat.mul_le_mul_right _ he
    · rw [hm]; exact m.puts_wrote _ e (by decide) _
    · intro h
      have h' : e = n := by simpa using h
      rw [hm, h']; exact m.puts_wrote _ n (by decide) _
    · have q := lane_checked (kr := kr) (s := .b64) o hr (m.slice pa.toNat (n * 8)) (m.slice pb.toNat (n * 8))
      rw [show (List.range n).all (goodLane o g .b64 (m.slice pa.toNat (n * 8)) (m.slice pb.toNat (n * 8))) = (e == n) from hall] at q
      exact q
  · obtain ⟨hl, e, he, rfl, hk, hp, hn⟩ := hi
    obtain ⟨hcl, hmid⟩ := hmid j hj
    refine Meets.line (line_get (c := ⟨ls, st, _⟩) hk) ⟨?_, _, st, rfl, ?_, ?_⟩
    · rw [Nest.closed, hcl _ rfl]
      cases g <;> cases o <;> rfl
    · intro hy
      have hej : e = j := by
        by_cases h : e = j
        · exact h
        · rw [show (e == j) = false by simpa using h] at hy; exact absurd rfl hy
      subst hej
      obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, qa, qb⟩ := hq e hj
      obtain ⟨l1, k1, e1, x1, y1, keep⟩ := twoIn_keeps (most := most) (st := st) (s := .b64) (g := g) (al := al) hf ha hb hl hj f
      let a := BitVec.ofNat 64 (cell 8 (m.slice pa.toNat (n * 8)) e)
      let b := BitVec.ofNat 64 (cell 8 (m.slice pb.toNat (n * 8)) e)
      have x2 : l1[R.x e]? = some (.i64 a) := by cases g <;> exact x1
      have y2 : l1[R.y e]? = some (.i64 b) := by cases g <;> exact y1
      let z := BitVec.ofInt 64 (o.int (num g a) (num g b))
      have ok1 : l1[ok]? = some (bool true) := by rw [keep ok q6 q7, hk, beq_self_eq_true]
      have sv : v e < l1.length := by rw [k1.size]; exact q2.size
      have k2 := k1.set q2 (.i32 0)
      have sq : q e < (l1.set (v e) (.i32 0)).length := by rw [k2.size]; exact q1.size
      have k3 := k2.set q1 (.i64 z)
      have k4 := k3.set q2 (bool (!p e))
      have hz : o.code.eval a b = .ok z := by
        have h := o.eval (num g a) (num g b)
        rw [ofInt_num, ofInt_num] at h
        exact h
      refine Meets.line (d := ⟨(l1.set (v e) (.i32 0)).set (q e) (.i64 z), st, m.puts pd.toNat 8 f e⟩) ?_ ?_
      · rw [line_append, show line most (twoIn R g g .b64 al e) ⟨ls, st, m.puts pd.toNat 8 f e⟩ = _ from e1, Option.bind_some, line_append, line_cons (c' := ⟨l1, .i32 0 :: st, _⟩) rfl, line_set sv, Option.bind_some,
          line_cons (line_get (c := ⟨_, st, _⟩) (by rw [List.getElem?_set_ne qa.symm]; exact x2)), line_cons (line_get (c := ⟨_, _, _⟩) (by rw [List.getElem?_set_ne qb.symm]; exact y2)),
          line_cons (line_do (st' := .i64 z :: st) (m' := m.puts pd.toNat 8 f e) rfl (by simp only [plain, hz])), line_set sq]
      · refine hmid _ _ a b _ _ ?_ ?_ ?_ (List.getElem?_set_self sq) ?_
        · rw [List.getElem?_set_ne q8.symm, List.getElem?_set_ne qa.symm]; exact x2
        · rw [List.getElem?_set_ne q9.symm, List.getElem?_set_ne qb.symm]; exact y2
        · rw [List.getElem?_set_ne q3]; exact List.getElem?_set_self sv
        · have sv' : v e < ((l1.set (v e) (.i32 0)).set (q e) (.i64 z)).length := by rw [k3.size]; exact q2.size
          refine Meets.line (line_get (c := ⟨_, st, _⟩) (List.getElem?_set_self sv')) ⟨rfl, rfl, _, st, rfl, ?_, ?_⟩
          · intro h1
            have hpe : p e = false := by
              cases h : p e
              · rfl
              · exfalso; apply h1
                show (if (!p e) = true then (1 : BitVec 32) else 0) = 0
                rw [h]; rfl
            have so4 : ok < (((l1.set (v e) (.i32 0)).set (q e) (.i64 z)).set (v e) (bool (!p e))).length := by rw [k4.size]; exact hok.size
            refine Meets.line (by rw [line_cons (c' := ⟨_, .i32 0 :: st, _⟩) rfl]; exact line_set so4) ⟨rfl, k4.set hok (bool false), e, Nat.le_succ e, rfl, ?_, hp, fun _ => hpe⟩
            rw [show (e == e + 1) = false by simp]; exact List.getElem?_set_self so4
          · intro h1
            have hpe : p e = true := by
              cases h : p e
              · exfalso
                have h1' : (if (!p e) = true then (1 : BitVec 32) else 0) = 0 := h1
                rw [h] at h1'; exact absurd h1' (by decide)
              · rfl
            have e7 : line most [.localGet R.d, .localGet (q e), .store (laneStore .b64) ⟨ar, e * 8⟩] ⟨((l1.set (v e) (.i32 0)).set (q e) (.i64 z)).set (v e) (bool (!p e)), st, m.puts pd.toNat 8 f e⟩ =
                some ⟨((l1.set (v e) (.i32 0)).set (q e) (.i64 z)).set (v e) (bool (!p e)), st, m.puts pd.toNat 8 f (e + 1)⟩ := by
              rw [line_cons (line_get (c := ⟨_, st, _⟩) k4.d), line_cons (line_get (c := ⟨_, _, _⟩) (by rw [List.getElem?_set_ne q3.symm]; exact List.getElem?_set_self sq))]
              refine line_store (z := z.toNat) rfl (Memory.store_puts ha.d hj ?_)
              rfl
            refine Meets.line e7 ⟨rfl, k4, e + 1, Nat.le_refl _, rfl, ?_, ?_, fun h => absurd h (Nat.lt_irrefl _)⟩
            · show (((l1.set (v e) (.i32 0)).set (q e) (.i64 z)).set (v e) (bool (!p e)))[ok]? = _
              rw [List.getElem?_set_ne q5, List.getElem?_set_ne q4, List.getElem?_set_ne q5, ok1, beq_self_eq_true]
            · intro i hi
              by_cases h : i = e
              · rw [h]; exact hpe
              · exact hp i (by omega)
    · intro hy
      have hej : e ≠ j := by
        intro h; subst h
        rw [beq_self_eq_true] at hy; exact absurd hy (by decide)
      have hlt : e < j := by omega
      exact ⟨rfl, hl, e, by omega, rfl, by rw [hk, show (e == j) = false by simpa using hej, show (e == j + 1) = false by simp; omega], hp, fun _ => hn hlt⟩

def sumMid (R : Regs) (q v : Nat → Nat) (sub g : Bool) (j : Nat) (t : Nest) : Nest := .do_ (wideTestCode sub g (R.x j) (R.y j) (q j) ++ [.localSet (v j)]) t

theorem sum_tests (sub g : Bool) {q v : Nat → Nat} : Tests most R q v g (if sub then .sub else .add) n st (sumMid R q v sub g) := by
  refine fun j hj => ⟨fun t ht => ?_, fun l m a b t P hx hy hv hq k => ?_⟩
  · rw [sumMid, Nest.closed, ht]; cases sub <;> cases g <;> rfl
  · refine Meets.line ?_ k
    have hs : v j < l.length := (List.getElem?_eq_some_iff.mp hv).1
    have h := test_fits sub g a b
    have hq' : l[q j]? = some (.i64 (if sub then a - b else a + b)) := by
      rw [hq]
      cases sub
      · show some (Value.i64 (BitVec.ofInt 64 (num g a + num g b))) = _
        rw [BitVec.ofInt_add, ofInt_num, ofInt_num]; rfl
      · show some (Value.i64 (BitVec.ofInt 64 (num g a - num g b))) = _
        rw [ofInt_sub, ofInt_num, ofInt_num]; rfl
    rw [line_append, wideTest_line sub g hx hy hq', Option.bind_some, line_set hs, h]
    cases sub <;> rfl

theorem far_product {x y q : Int} (hy : y ≠ 0) (hb : -9223372036854775808 ≤ y ∧ y ≤ 9223372036854775807) (hq : q = ((x * y).bmod (2 ^ 64)).tdiv y) :
    q = x ↔ (x * y).bmod (2 ^ 64) = x * y := by
  constructor
  · intro h
    rw [h] at hq
    have h1 := Int.mul_tdiv_add_tmod ((x * y).bmod (2 ^ 64)) y
    rw [← hq, Int.mul_comm y x] at h1
    have h2 : (((x * y).bmod (2 ^ 64)).tmod y).natAbs < y.natAbs := by
      rw [Int.natAbs_tmod]; exact Nat.mod_lt _ (by omega)
    rw [Int.bmod_def] at h1 h2 ⊢
    generalize x * y = p at *
    generalize Int.tmod _ y = r at *
    split at h1 <;> split <;> omega
  · intro h
    rw [hq, h, Int.mul_tdiv_cancel _ hy]

theorem far_productU {x y : Nat} (hy : y ≠ 0) (hb : y < 2 ^ 64) : (x * y % 2 ^ 64) / y = x ↔ x * y < 2 ^ 64 := by
  constructor
  · intro h
    have h1 := Nat.div_add_mod (x * y % 2 ^ 64) y
    have h2 := Nat.mod_lt (x * y % 2 ^ 64) (Nat.pos_of_ne_zero hy)
    rw [h, Nat.mul_comm y x] at h1
    generalize x * y = p at *
    omega
  · intro h
    rw [Nat.mod_eq_of_lt h, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hy)]

def mulMid (R : Regs) (q v : Nat → Nat) (g : Bool) (j : Nat) (t : Nest) : Nest :=
  .do_ [.localGet (R.y j), .i64Const 0, .intRel .i64 .ne]
    (.when_ (if g then .do_ [.localGet (R.y j), .i64Const (-1), .intRel .i64 .eq, .localGet (R.x j), .i64Const 0x8000000000000000, .intRel .i64 .eq, .intBin .i32 .and]
        (.fork (.do_ [.i32Const 1, .localSet (v j)] .done) (.do_ [.localGet (q j), .localGet (R.y j), .intBin .i64 .divS, .localGet (R.x j), .intRel .i64 .ne, .localSet (v j)] .done) .done)
      else .do_ [.localGet (q j), .localGet (R.y j), .intBin .i64 .divU, .localGet (R.x j), .intRel .i64 .ne, .localSet (v j)] .done) t)

theorem eval_ne (a b : BitVec 64) : IntRel.ne.eval a b = !(a == b) := by cases h : a == b <;> simp_all [IntRel.eval]
theorem eval_eq (a b : BitVec 64) : IntRel.eq.eval a b = (a == b) := by simp [IntRel.eval]

theorem mul_testU (a b : BitVec 64) (hb : b ≠ 0) : IntBin.divU.eval (a * b) b = .ok ((a * b) / b) ∧ (!((a * b) / b == a)) = !(tyOf false 64).fits (num false a * num false b) := by
  have hb' : b.toNat ≠ 0 := fun h => hb (BitVec.eq_of_toNat_eq h)
  refine ⟨by simp only [IntBin.eval]; rw [ite_eq_right hb]; rfl, congrArg _ ?_⟩
  rw [fits_wide, Bool.eq_iff_iff, beq_iff_eq]
  have h := far_productU (x := a.toNat) hb' b.isLt
  have e : (a * b) / b = a ↔ (a.toNat * b.toNat % 2 ^ 64) / b.toNat = a.toNat := by
    rw [← BitVec.toNat_inj, BitVec.toNat_udiv, BitVec.toNat_mul]
  rw [e, h]
  show _ ↔ (decide ((0 : Int) ≤ (a.toNat : Int) * b.toNat) && decide ((a.toNat : Int) * b.toNat ≤ 18446744073709551615)) = true
  rw [← Int.natCast_mul]
  generalize a.toNat * b.toNat = p
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem mul_testS (a b : BitVec 64) (hb : b ≠ 0) (hn : ¬ (b = -1 ∧ a = 0x8000000000000000)) :
    IntBin.divS.eval (a * b) b = .ok ((a * b).sdiv b) ∧ (!((a * b).sdiv b == a)) = !(tyOf true 64).fits (num true a * num true b) := by
  have h2 : ¬ (a * b = BitVec.intMin 64 ∧ b = BitVec.allOnes 64) := by
    rintro ⟨h3, h4⟩
    refine hn ⟨h4, ?_⟩
    have h6 : a * BitVec.allOnes 64 = -a := by rw [show BitVec.allOnes 64 = -(1#64) by decide, BitVec.mul_neg, BitVec.mul_one]
    rw [h4, h6] at h3
    have h5 := congrArg (fun x => -x) h3
    simp only [BitVec.neg_neg] at h5
    rw [h5]; decide
  refine ⟨by simp only [IntBin.eval]; rw [ite_eq_right hb, ite_eq_right h2], congrArg _ ?_⟩
  have h3 : b.toInt ≠ 0 := fun h => hb (BitVec.eq_of_toInt_eq h)
  have h4 := far_product (x := a.toInt) h3 ⟨BitVec.le_toInt (x := b), Int.le_of_lt_add_one (BitVec.toInt_lt (x := b))⟩ rfl
  have h5 : ((a * b).sdiv b).toInt = ((a.toInt * b.toInt).bmod (2 ^ 64)).tdiv b.toInt := by
    rw [BitVec.toInt_sdiv_of_ne_or_ne _ _ (by
      by_cases h : a * b = BitVec.intMin 64
      · exact .inr fun h' => h2 ⟨h, h'⟩
      · exact .inl h), BitVec.toInt_mul]
  rw [fits_wide, Bool.eq_iff_iff, beq_iff_eq]
  have e : (a * b).sdiv b = a ↔ ((a.toInt * b.toInt).bmod (2 ^ 64)).tdiv b.toInt = a.toInt := by
    rw [← BitVec.toInt_inj, h5]
  rw [e, h4]
  show _ ↔ (decide (-9223372036854775808 ≤ a.toInt * b.toInt) && decide (a.toInt * b.toInt ≤ 9223372036854775807)) = true
  generalize a.toInt * b.toInt = p
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [Int.bmod_def]
  split <;> omega

theorem mul_tests (g : Bool) {q v : Nat → Nat} : Tests most R q v g .mul n st (mulMid R q v g) := by
  refine fun j hj => ⟨fun t ht => ?_, fun l m a b t P hx hy hv hq k => ?_⟩
  · rw [mulMid]; cases g <;> simp [Nest.closed, ht, Instr.open_]
  · have hs : v j < l.length := (List.getElem?_eq_some_iff.mp hv).1
    have hq' : l[q j]? = some (.i64 (a * b)) := by
      rw [hq]
      show some (Value.i64 (BitVec.ofInt 64 (num g a * num g b))) = _
      rw [BitVec.ofInt_mul, ofInt_num, ofInt_num]
    unfold mulMid
    refine Meets.line (d := ⟨l, bool (!(b == 0)) :: st, m⟩) (by rw [line_cons (line_get (c := ⟨l, st, m⟩) hy), line_cons (c' := ⟨l, .i64 0 :: .i64 b :: st, m⟩) rfl, ← eval_ne]; rfl) ?_
    refine ⟨by cases g <;> rfl, _, st, rfl, ?_, ?_⟩
    · intro h1
      have hb : b ≠ 0 := by
        intro h; subst h; exact absurd rfl h1
      cases g with
      | false =>
        obtain ⟨e1, e2⟩ := mul_testU a b hb
        refine Meets.line (d := ⟨l.set (v j) (bool (!(tyOf false 64).fits (num false a * num false b))), st, m⟩) ?_ k
        rw [line_cons (line_get (c := ⟨l, st, m⟩) hq'), line_cons (line_get (c := ⟨l, _, m⟩) hy), line_cons (line_do (st' := .i64 ((a * b) / b) :: st) (m' := m) rfl (by simp only [plain, e1])),
          line_cons (line_get (c := ⟨l, _, m⟩) hx), line_cons (c' := ⟨l, bool (IntRel.ne.eval ((a * b) / b) a) :: st, m⟩) rfl, eval_ne, e2]
        exact line_set hs
      | true =>
        have e0 : line most [.localGet (R.y j), .i64Const (-1), .intRel .i64 .eq, .localGet (R.x j), .i64Const 0x8000000000000000, .intRel .i64 .eq, .intBin .i32 .and] ⟨l, st, m⟩ =
            some ⟨l, bool ((b == -1) && (a == 0x8000000000000000)) :: st, m⟩ := by
          rw [line_cons (line_get (c := ⟨l, st, m⟩) hy), line_cons (c' := ⟨l, .i64 (-1) :: .i64 b :: st, m⟩) rfl, line_cons (c' := ⟨l, bool (IntRel.eq.eval b (-1)) :: st, m⟩) rfl,
            line_cons (line_get (c := ⟨l, _, m⟩) hx), line_cons (c' := ⟨l, .i64 0x8000000000000000 :: .i64 a :: bool (IntRel.eq.eval b (-1)) :: st, m⟩) rfl,
            line_cons (c' := ⟨l, bool (IntRel.eq.eval a 0x8000000000000000) :: bool (IntRel.eq.eval b (-1)) :: st, m⟩) rfl, eval_eq, eval_eq]
          exact andBools _ _
        refine Meets.line e0 ⟨rfl, rfl, _, st, rfl, ?_, ?_⟩
        · intro h2
          have h3 : b = -1 ∧ a = 0x8000000000000000 := by
            cases h : ((b == -1) && (a == 0x8000000000000000))
            · rw [h] at h2; exact absurd rfl h2
            · simpa using h
          obtain ⟨rfl, rfl⟩ := h3
          refine Meets.line (d := ⟨l.set (v j) (bool true), st, m⟩) (by rw [line_cons (c' := ⟨l, .i32 1 :: st, m⟩) rfl]; exact line_set hs) ?_
          exact k
        · intro h2
          have h3 : ¬ (b = -1 ∧ a = 0x8000000000000000) := by
            rintro ⟨rfl, rfl⟩; exact absurd h2 (by decide)
          obtain ⟨e1, e2⟩ := mul_testS a b hb h3
          refine Meets.line (d := ⟨l.set (v j) (bool (!(tyOf true 64).fits (num true a * num true b))), st, m⟩) ?_ k
          rw [line_cons (line_get (c := ⟨l, st, m⟩) hq'), line_cons (line_get (c := ⟨l, _, m⟩) hy), line_cons (line_do (st' := .i64 ((a * b).sdiv b) :: st) (m' := m) rfl (by simp only [plain, e1])),
            line_cons (line_get (c := ⟨l, _, m⟩) hx), line_cons (c' := ⟨l, bool (IntRel.ne.eval ((a * b).sdiv b) a) :: st, m⟩) rfl, eval_ne, e2]
          exact line_set hs
    · intro h1
      have hb : b = 0 := by
        cases h : b == 0
        · rw [h] at h1; exact absurd h1 (by decide)
        · simpa using h
      subst hb
      have e3 : (!(tyOf g 64).fits (num g a * num g (0 : BitVec 64))) = false := by
        rw [show num (w := 64) g 0 = 0 by cases g <;> rfl, Int.mul_zero]; cases g <;> rfl
      have e4 : l.set (v j) (bool (!(tyOf g 64).fits (num g a * num g (0 : BitVec 64)))) = l := by rw [e3]; exact set_same hv
      have k' : t.Meets most ⟨l.set (v j) (bool (!(tyOf g 64).fits (num g a * num g (0 : BitVec 64)))), st, m⟩ P := k
      rw [e4] at k'
      exact k'

end

end Wasm.VecIr
