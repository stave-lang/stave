import Wasm.VecCheckedWide

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes

section

variable {R : Regs} {most N n : Nat} {pa pb pd : BitVec 32} {T : Ir.Types} {k : Ir.Key} {g : Bool} {ls st : List Value} {m : Memory}

theorem clamp_keep {t : Ir.IT} {z : Int} (h : t.fits z = true) : t.clamp z = z := by
  unfold Ir.IT.fits at h
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  unfold Ir.IT.clamp; omega

theorem clamp_highU (a b : BitVec 64) (h : (tyOf false 64).fits (num false a * num false b) = false) : BitVec.ofInt 64 ((tyOf false 64).clamp (num false a * num false b)) = -1 := by
  rw [fits_wide] at h
  have h0 : (0 : Int) ≤ num false a * num false b := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  generalize num false a * num false b = z at *
  have e : (tyOf false 64).clamp z = 18446744073709551615 := by
    unfold Ir.IT.clamp
    rw [show (tyOf false 64).lo = 0 by decide, show (tyOf false 64).hi = 18446744073709551615 by decide]
    simp only [Bool.false_eq_true, ite_false, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
    omega
  rw [e]; decide

theorem clamp_far (a b : BitVec 64) (h : (tyOf true 64).fits (num true a * num true b) = false) :
    BitVec.ofInt 64 ((tyOf true 64).clamp (num true a * num true b)) = (a ^^^ b).sshiftRight 63 ^^^ 0x7fffffffffffffff := by
  rw [far_end]
  refine congrArg _ ?_
  rw [fits_wide] at h
  have hs : ((a ^^^ b).toInt < 0) ↔ ¬ (a.toInt < 0 ↔ b.toInt < 0) := by
    have e : (a ^^^ b).msb = (a.msb ^^ b.msb) := BitVec.msb_xor
    rw [BitVec.msb_eq_toInt, BitVec.msb_eq_toInt, BitVec.msb_eq_toInt] at e
    rw [← xor_apart, ← e, decide_eq_true_eq]
  have hp : a.toInt * b.toInt < 0 ∨ a.toInt * b.toInt = 0 ∨ 0 < a.toInt * b.toInt := by omega
  have h1 : a.toInt * b.toInt < 0 → ¬ (a.toInt < 0 ↔ b.toInt < 0) := by
    intro h2 h3
    by_cases h4 : a.toInt < 0
    · have := Int.mul_nonneg_of_nonpos_of_nonpos (Int.le_of_lt h4) (Int.le_of_lt (h3.mp h4)); omega
    · have h5 : ¬ b.toInt < 0 := fun h => h4 (h3.mpr h)
      have := Int.mul_nonneg (a := a.toInt) (b := b.toInt) (by omega) (by omega); omega
  have h2 : 0 < a.toInt * b.toInt → (a.toInt < 0 ↔ b.toInt < 0) := by
    intro h3
    by_cases h4 : a.toInt < 0 <;> by_cases h5 : b.toInt < 0
    · exact iff_of_true h4 h5
    · have := Int.mul_nonpos_of_nonpos_of_nonneg (a := a.toInt) (b := b.toInt) (by omega) (by omega); omega
    · have := Int.mul_nonpos_of_nonneg_of_nonpos (a := a.toInt) (b := b.toInt) (by omega) (by omega); omega
    · exact iff_of_false h4 h5
  show (tyOf true 64).clamp (a.toInt * b.toInt) = _
  have h' : ((if true = true then decide (-9223372036854775808 ≤ a.toInt * b.toInt) && decide (a.toInt * b.toInt ≤ 9223372036854775807) else
      decide (0 ≤ a.toInt * b.toInt) && decide (a.toInt * b.toInt ≤ 18446744073709551615)) = false) := h
  unfold Ir.IT.clamp
  rw [show (tyOf true 64).lo = -9223372036854775808 by decide, show (tyOf true 64).hi = 9223372036854775807 by decide]
  simp only [ite_true, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h'
  by_cases hx : (a ^^^ b).toInt < 0
  · have h3 := hs.mp hx
    rw [ite_eq_left hx]
    have : ¬ 0 < a.toInt * b.toInt := fun h => h3 (h2 h)
    omega
  · have h3 := fun h => hx (hs.mpr h)
    rw [ite_eq_right hx]
    have : ¬ a.toInt * b.toInt < 0 := fun h => h3 (h1 h)
    omega

def satMid (R : Regs) (q : Nat → Nat) (g : Bool) (j : Nat) (t : Nest) : Nest :=
  .do_ [.localGet (R.x j), .localGet (R.y j), .intBin .i64 .mul, .localSet (q j), .localGet (R.y j), .i64Const 0, .intRel .i64 .ne]
    (.when_ (if g then .do_ [.localGet (R.y j), .i64Const (-1), .intRel .i64 .eq, .localGet (R.x j), .i64Const 0x8000000000000000, .intRel .i64 .eq, .intBin .i32 .and]
        (.fork (.do_ [.i64Const 0x7fffffffffffffff, .localSet (q j)] .done) (.do_ [.localGet (q j), .localGet (R.y j), .intBin .i64 .divS, .localGet (R.x j), .intRel .i64 .ne]
          (.when_ (.do_ [.localGet (R.x j), .localGet (R.y j), .intBin .i64 .xor, .i64Const 63, .intBin .i64 .shrS, .i64Const 0x7fffffffffffffff, .intBin .i64 .xor, .localSet (q j)] .done) .done)) .done)
      else .do_ [.localGet (q j), .localGet (R.y j), .intBin .i64 .divU, .localGet (R.x j), .intRel .i64 .ne] (.when_ (.do_ [.i64Const (-1), .localSet (q j)] .done) .done)) t)

theorem sat_mid {q : Nat → Nat} {j : Nat} {l : List Value} {a b : BitVec 64} {t : Nest} {P : Cfg → Prop} (hx : l[R.x j]? = some (.i64 a)) (hy : l[R.y j]? = some (.i64 b)) (hq : q j < l.length)
    (h1 : R.x j ≠ q j) (h2 : R.y j ≠ q j) (k : t.Meets most ⟨l.set (q j) (.i64 (BitVec.ofInt 64 ((tyOf g 64).clamp (num g a * num g b)))), st, m⟩ P) : (satMid R q g j t).Meets most ⟨l, st, m⟩ P := by
  let L := l.set (q j) (.i64 (a * b))
  have gx : L[R.x j]? = some (.i64 a) := by rw [List.getElem?_set_ne h1.symm]; exact hx
  have gy : L[R.y j]? = some (.i64 b) := by rw [List.getElem?_set_ne h2.symm]; exact hy
  have gq : L[q j]? = some (.i64 (a * b)) := List.getElem?_set_self hq
  have hs : q j < L.length := by rw [List.length_set]; exact hq
  have low : BitVec.ofInt 64 (num g a * num g b) = a * b := by rw [BitVec.ofInt_mul, ofInt_num, ofInt_num]
  have same : (tyOf g 64).fits (num g a * num g b) = true → t.Meets most ⟨L, st, m⟩ P := by
    intro h
    rw [clamp_keep h, low] at k; exact k
  unfold satMid
  refine Meets.line (d := ⟨L, bool (!(b == 0)) :: st, m⟩) (by
    rw [line_cons (line_get (c := ⟨l, st, m⟩) hx), line_cons (line_get (c := ⟨l, _, m⟩) hy), line_cons (c' := ⟨l, .i64 (a * b) :: st, m⟩) rfl, line_cons (line_set hq),
      line_cons (line_get (c := ⟨_, st, m⟩) gy), line_cons (c' := ⟨_, .i64 0 :: .i64 b :: st, m⟩) rfl, ← eval_ne]; rfl) ?_
  refine ⟨by cases g <;> rfl, _, st, rfl, ?_, ?_⟩
  · intro h3
    have hb : b ≠ 0 := by
      intro h; subst h; exact absurd rfl h3
    have yes : ∀ {p : Bool}, (if p = true then (1 : BitVec 32) else 0) ≠ 0 → p = true := fun {p} h => by cases p; exact absurd rfl h; rfl
    have no : ∀ {p : Bool}, (if p = true then (1 : BitVec 32) else 0) = 0 → p = false := fun {p} h => by cases p; rfl; exact absurd h (by decide)
    cases g with
    | false =>
      obtain ⟨e1, e2⟩ := mul_testU a b hb
      refine Meets.line (d := ⟨L, bool (!(tyOf false 64).fits (num false a * num false b)) :: st, m⟩) ?_ ⟨rfl, _, st, rfl, fun h4 => ?_, fun h4 => ?_⟩
      · rw [line_cons (line_get (c := ⟨L, st, m⟩) gq), line_cons (line_get (c := ⟨L, _, m⟩) gy), line_cons (line_do (st' := .i64 ((a * b) / b) :: st) (m' := m) rfl (by simp only [plain, e1])),
          line_cons (line_get (c := ⟨L, _, m⟩) gx), line_cons (c' := ⟨L, bool (IntRel.ne.eval ((a * b) / b) a) :: st, m⟩) rfl, eval_ne, e2]
        rfl
      · have h5 : (tyOf false 64).fits (num false a * num false b) = false := by simpa using yes h4
        rw [clamp_highU a b h5] at k
        refine Meets.line (d := ⟨L.set (q j) (.i64 (-1)), st, m⟩) (by rw [line_cons (c' := ⟨L, .i64 (-1) :: st, m⟩) rfl]; exact line_set hs) ?_
        rw [show L.set (q j) (.i64 (-1)) = l.set (q j) (.i64 (-1)) from List.set_set ..]
        exact k
      · exact same (by simpa using no h4)
    | true =>
      have e0 : line most [.localGet (R.y j), .i64Const (-1), .intRel .i64 .eq, .localGet (R.x j), .i64Const 0x8000000000000000, .intRel .i64 .eq, .intBin .i32 .and] ⟨L, st, m⟩ =
          some ⟨L, bool ((b == -1) && (a == 0x8000000000000000)) :: st, m⟩ := by
        rw [line_cons (line_get (c := ⟨L, st, m⟩) gy), line_cons (c' := ⟨L, .i64 (-1) :: .i64 b :: st, m⟩) rfl, line_cons (c' := ⟨L, bool (IntRel.eq.eval b (-1)) :: st, m⟩) rfl,
          line_cons (line_get (c := ⟨L, _, m⟩) gx), line_cons (c' := ⟨L, .i64 0x8000000000000000 :: .i64 a :: bool (IntRel.eq.eval b (-1)) :: st, m⟩) rfl,
          line_cons (c' := ⟨L, bool (IntRel.eq.eval a 0x8000000000000000) :: bool (IntRel.eq.eval b (-1)) :: st, m⟩) rfl, eval_eq, eval_eq]
        exact andBools _ _
      refine Meets.line e0 ⟨rfl, rfl, _, st, rfl, ?_, ?_⟩
      · intro h4
        have h5 : b = -1 ∧ a = 0x8000000000000000 := by simpa using yes h4
        obtain ⟨rfl, rfl⟩ := h5
        refine Meets.line (d := ⟨L.set (q j) (.i64 0x7fffffffffffffff), st, m⟩) (by rw [line_cons (c' := ⟨L, .i64 0x7fffffffffffffff :: st, m⟩) rfl]; exact line_set hs) ?_
        rw [show L.set (q j) (.i64 0x7fffffffffffffff) = l.set (q j) (.i64 0x7fffffffffffffff) from List.set_set ..]
        have e : BitVec.ofInt 64 ((tyOf true 64).clamp (num true (0x8000000000000000 : BitVec 64) * num true (-1 : BitVec 64))) = 0x7fffffffffffffff := by decide
        rw [e] at k; exact k
      · intro h4
        have h5 : ¬ (b = -1 ∧ a = 0x8000000000000000) := by
          rintro ⟨rfl, rfl⟩; exact absurd h4 (by decide)
        obtain ⟨e1, e2⟩ := mul_testS a b hb h5
        refine Meets.line (d := ⟨L, bool (!(tyOf true 64).fits (num true a * num true b)) :: st, m⟩) ?_ ⟨rfl, _, st, rfl, fun h6 => ?_, fun h6 => ?_⟩
        · rw [line_cons (line_get (c := ⟨L, st, m⟩) gq), line_cons (line_get (c := ⟨L, _, m⟩) gy), line_cons (line_do (st' := .i64 ((a * b).sdiv b) :: st) (m' := m) rfl (by simp only [plain, e1])),
            line_cons (line_get (c := ⟨L, _, m⟩) gx), line_cons (c' := ⟨L, bool (IntRel.ne.eval ((a * b).sdiv b) a) :: st, m⟩) rfl, eval_ne, e2]
          rfl
        · have h7 : (tyOf true 64).fits (num true a * num true b) = false := by simpa using yes h6
          rw [clamp_far a b h7] at k
          refine Meets.line (d := ⟨L.set (q j) (.i64 ((a ^^^ b).sshiftRight 63 ^^^ 0x7fffffffffffffff)), st, m⟩) ?_ ?_
          · rw [line_cons (line_get (c := ⟨L, st, m⟩) gx), line_cons (line_get (c := ⟨L, _, m⟩) gy), line_cons (c' := ⟨L, .i64 (a ^^^ b) :: st, m⟩) rfl,
              line_cons (c' := ⟨L, .i64 63 :: .i64 (a ^^^ b) :: st, m⟩) rfl, line_cons (c' := ⟨L, .i64 ((a ^^^ b).sshiftRight 63) :: st, m⟩) rfl,
              line_cons (c' := ⟨L, .i64 0x7fffffffffffffff :: .i64 ((a ^^^ b).sshiftRight 63) :: st, m⟩) rfl, line_cons (c' := ⟨L, .i64 ((a ^^^ b).sshiftRight 63 ^^^ 0x7fffffffffffffff) :: st, m⟩) rfl]
            exact line_set hs
          · rw [show L.set (q j) (.i64 ((a ^^^ b).sshiftRight 63 ^^^ 0x7fffffffffffffff)) = l.set (q j) (.i64 ((a ^^^ b).sshiftRight 63 ^^^ 0x7fffffffffffffff)) from List.set_set ..]
            exact k
        · exact same (by simpa using no h6)
  · intro h3
    have hb : b = 0 := by
      cases h : b == 0
      · rw [h] at h3; exact absurd h3 (by decide)
      · simpa using h
    refine same ?_
    rw [hb, show num (w := 64) g 0 = 0 by cases g <;> rfl, Int.mul_zero]; cases g <;> rfl

def satWideLane (R : Regs) (q : Nat → Nat) (g : Bool) (al ar j : Nat) : Nest :=
  .do_ (twoIn R g g .b64 al j) (satMid R q g j (.do_ ([.localGet (q j)] ++ laneOut R (laneStore .b64) ar 8 j) .done))

theorem mulSatWide_plain (hk : Ir.Soft.shape T k = ⟨laneTy g .b64, n⟩) (hf : Fits R N n) {q : Nat → Nat} (hq : ∀ j, j < n → Free R N (q j) ∧ R.x j ≠ q j ∧ R.y j ≠ q j)
    (ha : Room m pa pd (n * 8) (n * 8)) (hb : Room m pb pd (n * 8) (n * 8)) {al ar : Nat} (hl : Held R N pa (.i32 pb) pd ls) :
    (Nest.all ((List.range n).map (satWideLane R q g al ar))).Meets most ⟨ls, st, m⟩ fun c => c.stack = st ∧ Held R N pa (.i32 pb) pd c.locals ∧ ∃ bs, m.Wrote c.mem pd.toNat bs ∧
      Ir.Soft.lane T .vecMulSat [k, k, k] [.bits (m.slice pa.toNat (n * 8)), .bits (m.slice pb.toNat (n * 8))] = .ok bs := by
  let A := fun j => BitVec.ofNat 64 (cell 8 (m.slice pa.toNat (n * 8)) j)
  let B := fun j => BitVec.ofNat 64 (cell 8 (m.slice pb.toNat (n * 8)) j)
  let z := fun j => BitVec.ofInt 64 ((tyOf g 64).clamp (num g (A j) * num g (B j)))
  let I := fun (j : Nat) (ls : List Value) (m' : Memory) => Held R N pa (.i32 pb) pd ls ∧ m' = m.puts pd.toNat 8 (fun j => (z j).toNat) j
  have main := Nest.lanes_meet (most := most) (st := st) (n := n) (I := I) (code := satWideLane R q g al ar) (fun j hj ls m1 hi => ?_) n 0 (Nat.zero_add n) ls m ⟨hl, rfl⟩
  · rw [List.range_eq_range']
    refine Nest.Meets.imp _ ?_ _ main
    rintro ⟨l, s', m'⟩ ⟨h0, h1, h2⟩
    dsimp only at h0 h1 h2 ⊢
    refine ⟨h0, h1, _, by rw [h2]; exact m.puts_wrote _ n (by decide) _, ?_⟩
    rw [lane_cell2 (f := Ir.Soft.total (laneTy g .b64) .mulSat) rfl hk hk hk, laneTy_bytes]
    refine congrArg _ (row_congr fun i hi => ?_)
    rw [← cell_word .b64 _ i, ← cell_word .b64 (m.slice pb.toNat (n * 8)) i, laneTy, total_of Shape.b64.pos g _ (by decide) (by decide)]
    rfl
  · obtain ⟨hl, rfl⟩ := hi
    obtain ⟨l1, k1, e1, x1, y1⟩ := two_brings (most := most) (st := st) (s := .b64) (ga := g) (gb := g) (al := al) hf ha hb hj (fun j => (z j).toNat) ls hl
    obtain ⟨f1, f2, f3⟩ := hq j hj
    have x2 : l1[R.x j]? = some (.i64 (A j)) := by cases g <;> exact x1
    have y2 : l1[R.y j]? = some (.i64 (B j)) := by cases g <;> exact y1
    have sq : q j < l1.length := by rw [k1.size]; exact f1.size
    refine Meets.line e1 (sat_mid x2 y2 sq f2 f3 ?_)
    obtain ⟨l2, k2, e2⟩ := laneOut_line (most := most) (st := st) (al := ar) (so := laneStore .b64) (b := 8) (f := fun j => (z j).toNat) (m := m) (v := .i64 (z j)) (z := (z j).toNat)
      (k1.set f1 (.i64 (z j))) (hf.t j hj) rfl hj ha.d rfl rfl
    refine Meets.line (d := ⟨l2, st, m.puts pd.toNat 8 (fun j => (z j).toNat) (j + 1)⟩) ?_ ⟨rfl, k2, rfl⟩
    rw [line_append, line_get (c := ⟨_, st, _⟩) (List.getElem?_set_self sq), Option.bind_some]
    exact e2

end

end Wasm.VecIr
