import Wasm.VecFoldF

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes

theorem end_fill (a : BitVec 64) : a.sshiftRight 63 = if a.toInt < 0 then BitVec.allOnes 64 else 0 := by
  have h := shr_ofInt true a 63
  simp only [ite_true] at h
  have h1 := BitVec.toInt_lt (x := a)
  have h2 := BitVec.le_toInt (x := a)
  rw [← h]
  show BitVec.ofInt 64 (a.toInt / 2 ^ 63) = _
  by_cases hn : a.toInt < 0
  · rw [ite_eq_left hn, show a.toInt / 2 ^ 63 = -1 by omega]; decide
  · rw [ite_eq_right hn, show a.toInt / 2 ^ 63 = 0 by omega]; decide

theorem far_end (a : BitVec 64) : a.sshiftRight 63 ^^^ 0x7fffffffffffffff = BitVec.ofInt 64 (if a.toInt < 0 then (tyOf true 64).lo else (tyOf true 64).hi) := by
  rw [end_fill]
  split <;> decide

theorem below_zero (x : BitVec 64) : IntRel.ltS.eval x 0 = x.msb := by
  rw [BitVec.msb_eq_toInt]
  show x.slt 0 = _
  rw [BitVec.slt_eq_decide]; rfl

def wideTest (sub g : Bool) (a b r : BitVec 64) : Bool :=
  if g then IntRel.ltS.eval (if sub then (a ^^^ b) &&& (a ^^^ r) else (a ^^^ r) &&& (b ^^^ r)) 0 else if sub then IntRel.ltU.eval a b else IntRel.ltU.eval r a

def wideEnd (sub g : Bool) (a : BitVec 64) : BitVec 64 := if g then a.sshiftRight 63 ^^^ 0x7fffffffffffffff else if sub then 0 else -1

theorem wide_add (a b : BitVec 64) : (if wideTest false true a b (a + b) then wideEnd false true a else a + b) = BitVec.ofInt 64 ((tyOf true 64).clamp (a.toInt + b.toInt)) := by
  have e : wideTest false true a b (a + b) = ((a.msb ^^ (a + b).msb) && (b.msb ^^ (a + b).msb)) := by
    simp only [wideTest, ite_true, Bool.false_eq_true, ite_false]
    rw [below_zero, BitVec.msb_and, BitVec.msb_xor, BitVec.msb_xor]
  have w : wideEnd false true a = BitVec.ofInt 64 (if a.toInt < 0 then (tyOf true 64).lo else (tyOf true 64).hi) := far_end a
  have h1 := BitVec.toInt_lt (x := a)
  have h2 := BitVec.le_toInt (x := a)
  have h3 := BitVec.toInt_lt (x := b)
  have h4 := BitVec.le_toInt (x := b)
  have hr : (a + b).toInt = (a.toInt + b.toInt).bmod (2 ^ 64) := BitVec.toInt_add a b
  have hs : a + b = BitVec.ofInt 64 (a.toInt + b.toInt) := by rw [BitVec.ofInt_add, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
  have lo : (tyOf true 64).lo = -9223372036854775808 := by decide
  have hi : (tyOf true 64).hi = 9223372036854775807 := by decide
  rw [e, w, BitVec.msb_eq_toInt, BitVec.msb_eq_toInt, BitVec.msb_eq_toInt, hr, hs]
  unfold Ir.IT.clamp
  rw [lo, hi]
  generalize a.toInt = x at *
  generalize b.toInt = y at *
  clear e w hr hs
  rw [Int.bmod_def]
  by_cases p : x < 0 <;> by_cases q : y < 0 <;> by_cases r : (if (x + y) % ((2 ^ 64 : Nat) : Int) < (((2 ^ 64 : Nat) : Int) + 1) / 2 then (x + y) % ((2 ^ 64 : Nat) : Int) else (x + y) % ((2 ^ 64 : Nat) : Int) - ((2 ^ 64 : Nat) : Int)) < 0 <;>
    simp only [p, q, r, decide_true, decide_false, Bool.xor_true, Bool.xor_false, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false] <;>
    refine congrArg _ ?_ <;> split at r <;> omega

theorem wide_sub (a b : BitVec 64) : (if wideTest true true a b (a - b) then wideEnd true true a else a - b) = BitVec.ofInt 64 ((tyOf true 64).clamp (a.toInt - b.toInt)) := by
  have e : wideTest true true a b (a - b) = ((a.msb ^^ b.msb) && (a.msb ^^ (a - b).msb)) := by
    simp only [wideTest, ite_true]
    rw [below_zero, BitVec.msb_and, BitVec.msb_xor, BitVec.msb_xor]
  have w : wideEnd true true a = BitVec.ofInt 64 (if a.toInt < 0 then (tyOf true 64).lo else (tyOf true 64).hi) := far_end a
  have h1 := BitVec.toInt_lt (x := a)
  have h2 := BitVec.le_toInt (x := a)
  have h3 := BitVec.toInt_lt (x := b)
  have h4 := BitVec.le_toInt (x := b)
  have hr : (a - b).toInt = (a.toInt - b.toInt).bmod (2 ^ 64) := BitVec.toInt_sub
  have hs : a - b = BitVec.ofInt 64 (a.toInt - b.toInt) := by rw [ofInt_sub, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
  have lo : (tyOf true 64).lo = -9223372036854775808 := by decide
  have hi : (tyOf true 64).hi = 9223372036854775807 := by decide
  rw [e, w, BitVec.msb_eq_toInt, BitVec.msb_eq_toInt, BitVec.msb_eq_toInt, hr, hs]
  unfold Ir.IT.clamp
  rw [lo, hi]
  generalize a.toInt = x at *
  generalize b.toInt = y at *
  clear e w hr hs
  rw [Int.bmod_def]
  by_cases p : x < 0 <;> by_cases q : y < 0 <;> by_cases r : (if (x - y) % ((2 ^ 64 : Nat) : Int) < (((2 ^ 64 : Nat) : Int) + 1) / 2 then (x - y) % ((2 ^ 64 : Nat) : Int) else (x - y) % ((2 ^ 64 : Nat) : Int) - ((2 ^ 64 : Nat) : Int)) < 0 <;>
    simp only [p, q, r, decide_true, decide_false, Bool.xor_true, Bool.xor_false, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false] <;>
    refine congrArg _ ?_ <;> split at r <;> omega

theorem ltU_lt (a b : BitVec 64) : IntRel.ltU.eval a b = decide (a.toNat < b.toNat) := by
  rw [rel_num false (o := .lt) (r := .ltU) rfl]
  exact decide_eq_decide.mpr Int.ofNat_lt

theorem wide_addU (a b : BitVec 64) : (if wideTest false false a b (a + b) then wideEnd false false a else a + b) = BitVec.ofInt 64 ((tyOf false 64).clamp ((a.toNat : Int) + b.toNat)) := by
  have h1 := a.isLt
  have h2 := b.isLt
  have lo : (tyOf false 64).lo = 0 := by decide
  have hi : (tyOf false 64).hi = 18446744073709551615 := by decide
  simp only [wideTest, wideEnd, Bool.false_eq_true, ite_false]
  rw [ltU_lt, BitVec.toNat_add]
  unfold Ir.IT.clamp
  rw [lo, hi]
  by_cases h : a.toNat + b.toNat < 2 ^ 64
  · rw [Nat.mod_eq_of_lt h, decide_eq_false (by omega), ite_eq_right Bool.false_ne_true, show (max 0 (min (18446744073709551615 : Int) ((a.toNat : Int) + b.toNat))) = ((a.toNat + b.toNat : Nat) : Int) by omega,
      ofInt_nat]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  · rw [decide_eq_true (by omega), ite_eq_left rfl, show (max 0 (min (18446744073709551615 : Int) ((a.toNat : Int) + b.toNat))) = 18446744073709551615 by omega]
    decide

theorem wide_subU (a b : BitVec 64) : (if wideTest true false a b (a - b) then wideEnd true false a else a - b) = BitVec.ofInt 64 ((tyOf false 64).clamp ((a.toNat : Int) - b.toNat)) := by
  have h1 := a.isLt
  have h2 := b.isLt
  have lo : (tyOf false 64).lo = 0 := by decide
  have hi : (tyOf false 64).hi = 18446744073709551615 := by decide
  simp only [wideTest, wideEnd, Bool.false_eq_true, ite_false, ite_true]
  rw [ltU_lt]
  unfold Ir.IT.clamp
  rw [lo, hi]
  by_cases h : a.toNat < b.toNat
  · rw [decide_eq_true h, ite_eq_left rfl, show (max 0 (min (18446744073709551615 : Int) ((a.toNat : Int) - b.toNat))) = 0 by omega]
    rfl
  · rw [decide_eq_false h, ite_eq_right Bool.false_ne_true, show (max 0 (min (18446744073709551615 : Int) ((a.toNat : Int) - b.toNat))) = ((a.toNat - b.toNat : Nat) : Int) by omega, ofInt_nat]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega

section

variable {R : Regs} {most N n : Nat} {pa pb pd : BitVec 32} {T : Ir.Types} {k : Ir.Key} {g : Bool} {ls st : List Value} {m : Memory}

def wideTestCode (sub g : Bool) (x y q : Nat) : List Instr :=
  if g then (if sub then [.localGet x, .localGet y, .intBin .i64 .xor, .localGet x, .localGet q, .intBin .i64 .xor, .intBin .i64 .and, .i64Const 0, .intRel .i64 .ltS]
    else [.localGet x, .localGet q, .intBin .i64 .xor, .localGet y, .localGet q, .intBin .i64 .xor, .intBin .i64 .and, .i64Const 0, .intRel .i64 .ltS])
  else if sub then [.localGet x, .localGet y, .intRel .i64 .ltU] else [.localGet q, .localGet x, .intRel .i64 .ltU]

def wideEndCode (sub g : Bool) (x : Nat) : List Instr :=
  if g then [.localGet x, .i64Const 63, .intBin .i64 .shrS, .i64Const 0x7fffffffffffffff, .intBin .i64 .xor] else [.i64Const (if sub then 0 else -1)]

theorem wideTest_line (sub g : Bool) {x y q : Nat} {a b r : BitVec 64} (hx : ls[x]? = some (.i64 a)) (hy : ls[y]? = some (.i64 b)) (hq : ls[q]? = some (.i64 r)) :
    line most (wideTestCode sub g x y q) ⟨ls, st, m⟩ = some ⟨ls, bool (wideTest sub g a b r) :: st, m⟩ := by
  have two : ∀ (u v : Nat) (p s : BitVec 64) (st : List Value), ls[u]? = some (.i64 p) → ls[v]? = some (.i64 s) → ∀ is,
      line most (.localGet u :: .localGet v :: .intBin .i64 .xor :: is) ⟨ls, st, m⟩ = line most is ⟨ls, .i64 (p ^^^ s) :: st, m⟩ := by
    intro u v p s st h1 h2 is
    rw [line_cons (line_get (c := ⟨ls, st, m⟩) h1), line_cons (line_get (c := ⟨ls, _, m⟩) h2), line_cons (c' := ⟨ls, .i64 (p ^^^ s) :: st, m⟩) rfl]
  cases g
  · cases sub
    · show line most [.localGet q, .localGet x, .intRel .i64 .ltU] _ = _
      rw [line_cons (line_get (c := ⟨ls, st, m⟩) hq), line_cons (line_get (c := ⟨ls, _, m⟩) hx)]; rfl
    · show line most [.localGet x, .localGet y, .intRel .i64 .ltU] _ = _
      rw [line_cons (line_get (c := ⟨ls, st, m⟩) hx), line_cons (line_get (c := ⟨ls, _, m⟩) hy)]; rfl
  · cases sub
    · exact (two x q a r st hx hq _).trans ((two y q b r _ hy hq _).trans rfl)
    · exact (two x y a b st hx hy _).trans ((two x q a r _ hx hq _).trans rfl)

theorem wideEnd_line (sub g : Bool) {x : Nat} {a : BitVec 64} (hx : ls[x]? = some (.i64 a)) :
    line most (wideEndCode sub g x) ⟨ls, st, m⟩ = some ⟨ls, .i64 (wideEnd sub g a) :: st, m⟩ := by
  cases g
  · cases sub <;> rfl
  · show line most [.localGet x, .i64Const 63, .intBin .i64 .shrS, .i64Const 0x7fffffffffffffff, .intBin .i64 .xor] _ = _
    rw [line_cons (line_get (c := ⟨ls, st, m⟩) hx)]; rfl

def wideCode (R : Regs) (q : Nat → Nat) (sub g : Bool) (al j : Nat) : List Part :=
  [.do_ (twoIn R g g .b64 al j),
    .do_ ([.localGet (R.x j), .localGet (R.y j), .intBin .i64 (if sub then .sub else .add), .localSet (q j)] ++ wideTestCode sub g (R.x j) (R.y j) (q j)),
    .when_ (wideEndCode sub g (R.x j) ++ [.localSet (q j)]), .do_ [.localGet (q j)]]

theorem wide_clamp (sub g : Bool) (a b : BitVec 64) :
    (if wideTest sub g a b (if sub then a - b else a + b) then wideEnd sub g a else if sub then a - b else a + b) =
      BitVec.ofInt 64 ((tyOf g 64).clamp (if sub then num g a - num g b else num g a + num g b)) := by
  cases g <;> cases sub <;> simp only [Bool.false_eq_true, ite_true, ite_false]
  · exact wide_addU a b
  · exact wide_subU a b
  · exact wide_add a b
  · exact wide_sub a b

theorem wide_run (sub g : Bool) {q j : Nat} {a b : BitVec 64} (hx : ls[R.x j]? = some (.i64 a)) (hy : ls[R.y j]? = some (.i64 b)) (hq : q < ls.length) (h1 : R.x j ≠ q) (h2 : R.y j ≠ q) :
    run most [.do_ ([.localGet (R.x j), .localGet (R.y j), .intBin .i64 (if sub then .sub else .add), .localSet q] ++ wideTestCode sub g (R.x j) (R.y j) q),
      .when_ (wideEndCode sub g (R.x j) ++ [.localSet q]), .do_ [.localGet q]] ⟨ls, st, m⟩ =
      some ⟨ls.set q (.i64 (BitVec.ofInt 64 ((tyOf g 64).clamp (if sub then num g a - num g b else num g a + num g b)))),
        .i64 (BitVec.ofInt 64 ((tyOf g 64).clamp (if sub then num g a - num g b else num g a + num g b))) :: st, m⟩ := by
  let r := if sub then a - b else a + b
  have gx : (ls.set q (.i64 r))[R.x j]? = some (.i64 a) := by rw [List.getElem?_set_ne h1.symm]; exact hx
  have gy : (ls.set q (.i64 r))[R.y j]? = some (.i64 b) := by rw [List.getElem?_set_ne h2.symm]; exact hy
  have gq : (ls.set q (.i64 r))[q]? = some (.i64 r) := List.getElem?_set_self hq
  have sq : q < (ls.set q (.i64 r)).length := by rw [List.length_set]; exact hq
  have first : line most ([.localGet (R.x j), .localGet (R.y j), .intBin .i64 (if sub then .sub else .add), .localSet q] ++ wideTestCode sub g (R.x j) (R.y j) q) ⟨ls, st, m⟩ =
      some ⟨ls.set q (.i64 r), bool (wideTest sub g a b r) :: st, m⟩ := by
    have e : line most [.intBin .i64 (if sub then .sub else .add)] ⟨ls, .i64 b :: .i64 a :: st, m⟩ = some ⟨ls, .i64 r :: st, m⟩ := by cases sub <;> rfl
    rw [line_append, line_cons (line_get (c := ⟨ls, st, m⟩) hx), line_cons (line_get (c := ⟨ls, _, m⟩) hy), line_cons e, line_set hq, Option.bind_some]
    exact wideTest_line sub g gx gy gq
  have ho : (wideEndCode sub g (R.x j) ++ [Instr.localSet q]).all Instr.open_ = true := by cases sub <;> cases g <;> rfl
  have hv := wide_clamp sub g a b
  rw [← hv]
  by_cases c : wideTest sub g a b r = true
  · rw [ite_eq_left c]
    rw [c] at first
    rw [run_do first]
    have w : Part.run most (.when_ (wideEndCode sub g (R.x j) ++ [.localSet q])) ⟨ls.set q (.i64 r), bool true :: st, m⟩ =
        some ⟨ls.set q (.i64 (wideEnd sub g a)), st, m⟩ := by
      show (if _ then (if (1 : BitVec 32) ≠ 0 then line most _ _ else _) else none) = _
      rw [ite_eq_left ho, ite_eq_left (by decide), line_append, wideEnd_line sub g gx, Option.bind_some, line_set sq, List.set_set]
    rw [run_cons w, run_one]
    exact line_get (c := ⟨_, st, m⟩) (List.getElem?_set_self hq)
  · have c' : wideTest sub g a b r = false := by simpa using c
    rw [ite_eq_right c]
    rw [c'] at first
    rw [run_two (d := ⟨ls.set q (.i64 r), st, m⟩) first rfl ho, run_one]
    exact line_get (c := ⟨_, st, m⟩) gq

theorem satWide_plain (sub : Bool) (hk : Ir.Soft.shape T k = ⟨laneTy g .b64, n⟩) (hf : Fits R N n) {q : Nat → Nat} (hq : ∀ j, j < n → Free R N (q j) ∧ R.x j ≠ q j ∧ R.y j ≠ q j)
    (ha : Room m pa pd (n * 8) (n * 8)) (hb : Room m pb pd (n * 8) (n * 8)) {al ar : Nat} (hl : Held R N pa (.i32 pb) pd ls) :
    ∃ ls' m' bs, Held R N pa (.i32 pb) pd ls' ∧
      run most ((List.range n).flatMap fun j => wideCode R q sub g al j ++ [.do_ (laneOut R (laneStore .b64) ar 8 j)]) ⟨ls, st, m⟩ = some ⟨ls', st, m'⟩ ∧ m.Wrote m' pd.toNat bs ∧
      Ir.Soft.lane T (if sub then .vecSubSat else .vecAddSat) [k, k, k] [.bits (m.slice pa.toNat (n * 8)), .bits (m.slice pb.toNat (n * 8))] = .ok bs := by
  let A := fun j => BitVec.ofNat 64 (cell 8 (m.slice pa.toNat (n * 8)) j)
  let B := fun j => BitVec.ofNat 64 (cell 8 (m.slice pb.toNat (n * 8)) j)
  let z := fun j => BitVec.ofInt 64 ((tyOf g 64).clamp (if sub then num g (A j) - num g (B j) else num g (A j) + num g (B j)))
  obtain ⟨ls', h1, h2⟩ := calc_run (R := R) (N := N) (pa := pa) (w := .i32 pb) (pd := pd) (most := most) (st := st) (m := m) (ar := ar) (n := n) (so := laneStore .b64) (b' := 8)
    (calc_ := wideCode R q sub g al) (f := fun j => (z j).toNat) rfl hf.t ha.d
    (fun j hj ls hl => by
      obtain ⟨l1, k1, e1, x1, y1⟩ := two_brings (most := most) (st := st) (s := .b64) (ga := g) (gb := g) (al := al) hf ha hb hj (fun j => (z j).toNat) ls hl
      obtain ⟨f1, f2, f3⟩ := hq j hj
      have x2 : l1[R.x j]? = some (.i64 (A j)) := by cases g <;> exact x1
      have y2 : l1[R.y j]? = some (.i64 (B j)) := by cases g <;> exact y1
      refine ⟨l1.set (q j) (.i64 (z j)), .i64 (z j), (z j).toNat, k1.set f1 _, ?_, rfl, rfl⟩
      unfold wideCode
      exact (run_do e1).trans (wide_run sub g x2 y2 (by rw [k1.size]; exact f1.size) f2 f3)) hl
  refine ⟨ls', _, _, h1, h2, m.puts_wrote _ n (by decide) _, ?_⟩
  rw [lane_cell2 (f := Ir.Soft.total (laneTy g .b64) (if sub then .subSat else .addSat)) (by cases sub <;> rfl) hk hk hk, laneTy_bytes]
  refine congrArg _ (row_congr fun i hi => ?_)
  rw [← cell_word .b64 _ i, ← cell_word .b64 (m.slice pb.toNat (n * 8)) i, laneTy, total_of Shape.b64.pos g _ (by cases sub <;> decide) (by cases sub <;> decide)]
  cases sub <;> rfl

end

end Wasm.VecIr
