import Wasm.VecAt

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes
open Ir (LaneOp TrapKind)
open Ir.Soft (El)

def SatOp.checked : SatOp → LaneOp | .add => .vecCheckedAdd | .sub => .vecCheckedSub | .mul => .vecCheckedMul
def SatOp.arith : SatOp → Ir.Arith | .add => .add | .sub => .sub | .mul => .mul

theorem all_some {α β : Type} (p : α → Bool) (f : α → β) : ∀ l : List α,
    Ir.Soft.sequence (l.map fun i => if p i then some (f i) else none) = if l.all p then some (l.map f) else none
  | [] => rfl
  | x :: l => by
    have ih := all_some p f l
    unfold Ir.Soft.sequence at ih ⊢
    rw [List.map_cons, List.mapM_cons, ih, List.all_cons, List.map_cons]
    cases p x <;> cases l.all p <;> rfl

theorem arith_checked {w : Nat} (hw : 0 < w) (o : SatOp) (g : Bool) (a b : BitVec w) :
    (Ir.Soft.arith (.int (tyOf g w)) o.arith a.toNat b.toNat).toOption =
      if (tyOf g w).fits (o.int (num g a) (num g b)) then some (BitVec.ofInt w (o.int (num g a) (num g b))).toNat else none := by
  unfold Ir.Soft.arith
  simp only [wrap_num hw]
  have e : o.arith.run (tyOf g w) (num g a) (num g b) = (tyOf g w).keep (o.int (num g a) (num g b)) := by cases o <;> rfl
  rw [e, Ir.IT.keep]
  cases (tyOf g w).fits (o.int (num g a) (num g b))
  · rfl
  · show some ((tyOf g w).rep _) = _
    rw [rep_eq]; rfl

section

variable {R : Regs} {most N n : Nat} {pa pb pd : BitVec 32} {w : Value} {T : Ir.Types} {k kr : Ir.Key} {g : Bool} {s : Shape}
  {ls st : List Value} {m : Memory}

theorem andBools (p q : Bool) : line most [.intBin .i32 .and] ⟨ls, bool q :: bool p :: st, m⟩ = some ⟨ls, bool (p && q) :: st, m⟩ := by
  cases p <;> cases q <;> rfl

def okCode (o : SatOp) (g : Bool) (s : Shape) (q : Nat) : List Instr :=
  if g then [.i64Const (BitVec.ofInt 64 (tyOf g s.bits).lo), .intRel .i64 .geS, .localGet q, .i64Const (BitVec.ofInt 64 (tyOf g s.bits).hi), .intRel .i64 .leS, .intBin .i32 .and]
  else if o = .sub then [.i64Const (BitVec.ofInt 64 (tyOf g s.bits).lo), .intRel .i64 .geS] else [.i64Const (BitVec.ofInt 64 (tyOf g s.bits).hi), .intRel .i64 .leU]

theorem ok_line (o : SatOp) (hs : s ≠ .b64) (x y : BitVec s.bits) {q : Nat} (hq : ls[q]? = some (.i64 (BitVec.ofInt 64 (o.int (num g x) (num g y))))) :
    line most (okCode o g s q) ⟨ls, .i64 (BitVec.ofInt 64 (o.int (num g x) (num g y))) :: st, m⟩ = some ⟨ls, bool ((tyOf g s.bits).fits (o.int (num g x) (num g y))) :: st, m⟩ := by
  have h := sat_range o s hs g x y
  generalize o.int (num g x) (num g y) = z at *
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold okCode Ir.IT.fits
  cases g with
  | true =>
    rw [show o.signed true = true from rfl] at h1 h2 h3
    have e1 : IntRel.geS.eval (BitVec.ofInt 64 z) (BitVec.ofInt 64 (tyOf true s.bits).lo) = decide ((tyOf true s.bits).lo ≤ z) := by
      rw [rel_num true (o := .ge) (r := .geS) rfl, num_view h1, num_view h3]
    have e2 : IntRel.leS.eval (BitVec.ofInt 64 z) (BitVec.ofInt 64 (tyOf true s.bits).hi) = decide (z ≤ (tyOf true s.bits).hi) := by
      rw [rel_num true (o := .le) (r := .leS) rfl, num_view h1, num_view h2]
    rw [ite_eq_left rfl, ← e1, ← e2, line_cons (c' := ⟨ls, .i64 (BitVec.ofInt 64 (tyOf true s.bits).lo) :: .i64 (BitVec.ofInt 64 z) :: st, m⟩) rfl,
      line_cons (c' := ⟨ls, bool (IntRel.geS.eval (BitVec.ofInt 64 z) (BitVec.ofInt 64 (tyOf true s.bits).lo)) :: st, m⟩) rfl, line_cons (line_get (c := ⟨ls, _, m⟩) hq),
      line_cons (c' := ⟨ls, .i64 (BitVec.ofInt 64 (tyOf true s.bits).hi) :: .i64 (BitVec.ofInt 64 z) :: bool (IntRel.geS.eval (BitVec.ofInt 64 z) (BitVec.ofInt 64 (tyOf true s.bits).lo)) :: st, m⟩) rfl,
      line_cons (c' := ⟨ls, bool (IntRel.leS.eval (BitVec.ofInt 64 z) (BitVec.ofInt 64 (tyOf true s.bits).hi)) :: bool (IntRel.geS.eval (BitVec.ofInt 64 z) (BitVec.ofInt 64 (tyOf true s.bits).lo)) :: st, m⟩) rfl]
    exact andBools _ _
  | false =>
    rw [ite_eq_right (by decide)]
    by_cases ho : o = .sub
    · subst ho
      rw [show SatOp.signed .sub false = true from rfl] at h1 h2 h3
      have e1 : IntRel.geS.eval (BitVec.ofInt 64 z) (BitVec.ofInt 64 (tyOf false s.bits).lo) = decide ((tyOf false s.bits).lo ≤ z) := by
        rw [rel_num true (o := .ge) (r := .geS) rfl, num_view h1, num_view h3]
      rw [ite_eq_left rfl, decide_eq_true (h4 rfl), Bool.and_true, ← e1]
      rfl
    · have hv : (o.signed false) = false := by cases o <;> first | rfl | exact absurd rfl ho
      have hn : o.lo false s = none := by cases o <;> first | rfl | exact absurd rfl ho
      rw [hv] at h1 h2
      have e2 : IntRel.leU.eval (BitVec.ofInt 64 z) (BitVec.ofInt 64 (tyOf false s.bits).hi) = decide (z ≤ (tyOf false s.bits).hi) := by
        rw [rel_num false (o := .le) (r := .leU) rfl, num_view h1, num_view h2]
      rw [ite_eq_right ho, decide_eq_true (h5 hn), Bool.true_and, ← e2]
      rfl

theorem twoIn_keeps (hf : Fits R N n) {b' : Nat} (ha : Room m pa pd (n * s.bytes) (n * b')) (hb : Room m pb pd (n * s.bytes) (n * b')) (hl : Held R N pa (.i32 pb) pd ls)
    {j al : Nat} (hj : j < n) (f : Nat → Nat) : ∃ ls', Held R N pa (.i32 pb) pd ls' ∧
      line most (twoIn R g g s al j) ⟨ls, st, m.puts pd.toNat b' f j⟩ = some ⟨ls', st, m.puts pd.toNat b' f j⟩ ∧
      ls'[R.x j]? = some ((laneLoad g s).value (cell s.bytes (m.slice pa.toNat (n * s.bytes)) j)) ∧
      ls'[R.y j]? = some ((laneLoad g s).value (cell s.bytes (m.slice pb.toNat (n * s.bytes)) j)) ∧
      ∀ i, R.x j ≠ i → R.y j ≠ i → ls'[i]? = ls[i]? := by
  have k1 := hl.set (hf.x j hj) ((laneLoad g s).value (cell s.bytes (m.slice pa.toNat (n * s.bytes)) j))
  have k2 := k1.set (hf.y j hj) ((laneLoad g s).value (cell s.bytes (m.slice pb.toNat (n * s.bytes)) j))
  have sx : R.x j < ls.length := by rw [hl.size]; exact (hf.x j hj).size
  have sy : R.y j < (ls.set (R.x j) ((laneLoad g s).value (cell s.bytes (m.slice pa.toNat (n * s.bytes)) j))).length := by rw [k1.size]; exact (hf.y j hj).size
  refine ⟨_, k2, ?_, by rw [List.getElem?_set_ne (hf.xy j hj).symm, List.getElem?_set_self sx], by rw [List.getElem?_set_self sy], fun i h1 h2 => by rw [List.getElem?_set_ne h2, List.getElem?_set_ne h1]⟩
  unfold twoIn
  rw [line_append, line_append, laneIn_line hl.a (laneLoad_bytes g s) hj ha.a (ha.apart.part (Nat.le_of_lt hj)), Option.bind_some, line_set sx, Option.bind_some,
    line_append, laneIn_line k1.b (laneLoad_bytes g s) hj hb.a (hb.apart.part (Nat.le_of_lt hj)), Option.bind_some, line_set sy]

theorem trees_loop {I : Nat → List Value → Memory → Prop} {code : Nat → List Tree} (h : ∀ j, j < n → ∀ ls m, I j ls m → ∃ ls' m', I (j + 1) ls' m' ∧ goTrees most (code j) ⟨ls, st, m⟩ = some ⟨ls', st, m'⟩) :
    ∀ k, k ≤ n → ∀ ls m, I 0 ls m → ∃ ls' m', I k ls' m' ∧ goTrees most ((List.range k).flatMap code) ⟨ls, st, m⟩ = some ⟨ls', st, m'⟩
  | 0, _, ls, m, hi => ⟨ls, m, hi, rfl⟩
  | k + 1, hk, ls, m, hi => by
    obtain ⟨l1, m1, h1, e1⟩ := trees_loop h k (by omega) ls m hi
    obtain ⟨l2, m2, h2, e2⟩ := h k hk l1 m1 h1
    refine ⟨l2, m2, h2, ?_⟩
    rw [List.range_succ, List.flatMap_append, walk_append, e1, Option.bind_some]
    simpa using e2

def checkLane (R : Regs) (ok : Nat) (q c : Nat → Nat) (g : Bool) (s : Shape) (o : SatOp) (al ar j : Nat) : List Tree :=
  [.flat_ [.do_ [.localGet ok]],
    .within [.do_ (twoIn R g g s al j ++ ((.localGet (R.x j) :: extCode g s) ++ ((.localGet (R.y j) :: extCode g s) ++ ([.intBin .i64 o.code, .localTee (q j)] ++ (okCode o g s (q j) ++ [.localTee (c j)]))))),
      .either [.localGet R.d, .localGet (q j), .cvt .wrap, .store (laneStore s) ⟨ar, j * s.bytes⟩] [.i32Const 0, .localSet ok]]]

theorem checked_plain (o : SatOp) (hs : s ≠ .b64) (hr : Ir.Soft.shape T k = ⟨laneTy g s, n⟩) (hf : Fits R N n) {ok : Nat} {q c : Nat → Nat} (hok : Free R N ok)
    (hq : ∀ j, j < n → Free R N (q j) ∧ Free R N (c j) ∧ q j ≠ c j ∧ q j ≠ ok ∧ c j ≠ ok ∧ R.x j ≠ ok ∧ R.y j ≠ ok)
    (ha : Room m pa pd (n * s.bytes) (n * s.bytes)) (hb : Room m pb pd (n * s.bytes) (n * s.bytes)) {al ar : Nat} (hl : Held R N pa (.i32 pb) pd ls) :
    ∃ (ls' : List Value) (m' : Memory) (good : Bool) (bs : List UInt8), Held R N pa (.i32 pb) pd ls' ∧ ls'[ok]? = some (bool good) ∧
      goTrees most (.flat_ [.do_ [.i32Const 1, .localSet ok]] :: (List.range n).flatMap (checkLane R ok q c g s o al ar)) ⟨ls, st, m⟩ = some ⟨ls', st, m'⟩ ∧
      (∃ part : List UInt8, part.length ≤ n * s.bytes ∧ m.Wrote m' pd.toNat part) ∧ (good = true → m.Wrote m' pd.toNat bs) ∧
      Ir.Soft.lane T o.checked [kr, k, k] [.bits (m.slice pa.toNat (n * s.bytes)), .bits (m.slice pb.toNat (n * s.bytes))] = .ok (Ir.Soft.option T kr (if good then some bs else none)) := by
  let x := fun j => BitVec.ofNat s.bits (cell s.bytes (m.slice pa.toNat (n * s.bytes)) j)
  let y := fun j => BitVec.ofNat s.bits (cell s.bytes (m.slice pb.toNat (n * s.bytes)) j)
  let z := fun j => o.int (num g (x j)) (num g (y j))
  let p := fun j => (tyOf g s.bits).fits (z j)
  let f := fun j => (BitVec.ofInt s.bits (z j)).toNat
  have h32 : s.bits ≤ 32 := by cases s <;> first | exact absurd rfl hs | decide
  let I := fun (j : Nat) (ls : List Value) (m' : Memory) => Held R N pa (.i32 pb) pd ls ∧ ∃ e, e ≤ j ∧ m' = m.puts pd.toNat s.bytes f e ∧ ls[ok]? = some (bool (e == j)) ∧
    (∀ i, i < e → p i = true) ∧ (e < j → p e = false)
  have so_ : ok < ls.length := by rw [hl.size]; exact hok.size
  obtain ⟨ls', m', ⟨h1, e, he, hm, hk, hp, hn⟩, h3⟩ := trees_loop (most := most) (st := st) (n := n) (I := I) (code := checkLane R ok q c g s o al ar) (fun j hj ls m1 hi => by
      obtain ⟨hl, e, he, rfl, hk, hp, hn⟩ := hi
      have hread : run most [.do_ [.localGet ok]] ⟨ls, st, m.puts pd.toNat s.bytes f e⟩ = some ⟨ls, bool (e == j) :: st, m.puts pd.toNat s.bytes f e⟩ := by
        rw [run_one]; exact line_get (c := ⟨ls, st, _⟩) hk
      have hcl : ([.do_ (twoIn R g g s al j ++ ((.localGet (R.x j) :: extCode g s) ++ ((.localGet (R.y j) :: extCode g s) ++ ([.intBin .i64 o.code, .localTee (q j)] ++ (okCode o g s (q j) ++ [.localTee (c j)]))))),
          .either [.localGet R.d, .localGet (q j), .cvt .wrap, .store (laneStore s) ⟨ar, j * s.bytes⟩] [.i32Const 0, .localSet ok]] : List Part).all Part.closed = true := by
        cases g <;> cases o <;> cases s <;> rfl
      unfold checkLane
      rw [walk_flat hread]
      by_cases hej : e = j
      · subst hej
        obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hq e hj
        obtain ⟨l1, k1, e1, x1, y1, keep⟩ := twoIn_keeps (most := most) (st := st) (s := s) (g := g) (al := al) hf ha hb hl hj f
        have ok1 : l1[ok]? = some (bool true) := by rw [keep ok q6 q7, hk, beq_self_eq_true]
        have k2 := k1.set q1 (.i64 (BitVec.ofInt 64 (z e)))
        have k3 := k2.set q2 (bool (p e))
        have s1 : q e < l1.length := by rw [k1.size]; exact q1.size
        have s2 : c e < (l1.set (q e) (.i64 (BitVec.ofInt 64 (z e)))).length := by rw [k2.size]; exact q2.size
        have s3 : ok < ((l1.set (q e) (.i64 (BitVec.ofInt 64 (z e)))).set (c e) (bool (p e))).length := by rw [k3.size]; exact hok.size
        have ok3 : ((l1.set (q e) (.i64 (BitVec.ofInt 64 (z e)))).set (c e) (bool (p e)))[ok]? = some (bool true) := by
          rw [List.getElem?_set_ne q5, List.getElem?_set_ne q4]; exact ok1
        have gq : ((l1.set (q e) (.i64 (BitVec.ofInt 64 (z e)))).set (c e) (bool (p e)))[q e]? = some (.i64 (BitVec.ofInt 64 (z e))) := by
          rw [List.getElem?_set_ne q3.symm]; exact List.getElem?_set_self s1
        have hpre : line most (twoIn R g g s al e ++ ((.localGet (R.x e) :: extCode g s) ++ ((.localGet (R.y e) :: extCode g s) ++ ([.intBin .i64 o.code, .localTee (q e)] ++ (okCode o g s (q e) ++ [.localTee (c e)])))))
            ⟨ls, st, m.puts pd.toNat s.bytes f e⟩ = some ⟨(l1.set (q e) (.i64 (BitVec.ofInt 64 (z e)))).set (c e) (bool (p e)), bool (p e) :: st, m.puts pd.toNat s.bytes f e⟩ := by
          rw [line_append, e1, Option.bind_some, line_append, line_cons (line_get (c := ⟨l1, st, _⟩) x1), extCode, word_line, Option.bind_some, line_append,
            line_cons (line_get (c := ⟨l1, _, _⟩) y1), word_line, Option.bind_some, line_append,
            line_cons (line_do (st' := .i64 (BitVec.ofInt 64 (z e)) :: st) (m' := m.puts pd.toNat s.bytes f e) rfl (by simp only [plain, o.eval]; rfl)), line_tee s1, Option.bind_some,
            line_append, ok_line o hs (x e) (y e) (List.getElem?_set_self s1), Option.bind_some]
          exact line_tee s2
        have h1n : (bool true : Value) = .i32 1 := rfl
        rw [show (e == e) = true from beq_self_eq_true e, h1n, walk_in hcl (by decide), run_do hpre, either_run _ rfl]
        cases hpe : p e with
        | true =>
          rw [hpe] at k3 ok3 gq
          refine ⟨_, m.puts pd.toNat s.bytes f (e + 1), ⟨k3, e + 1, Nat.le_refl _, rfl, by rw [ok3, beq_self_eq_true], ?_, fun h => absurd h (Nat.lt_irrefl _)⟩, ?_⟩
          · intro i hi
            by_cases h : i = e
            · rw [h]; exact hpe
            · exact hp i (by omega)
          · rw [ite_eq_left rfl, line_cons (line_get (c := ⟨_, st, _⟩) k3.d), line_cons (line_get (c := ⟨_, _, _⟩) gq),
              line_cons (c' := ⟨_, .i32 ((BitVec.ofInt 64 (z e)).setWidth 32) :: .i32 pd :: st, _⟩) rfl]
            rw [line_store (laneStore_number s hs _) (by
              rw [laneStore_bytes]
              refine Memory.store_puts ha.d hj ?_
              show _ = (BitVec.ofInt s.bits (z e)).toNat % 256 ^ s.bytes
              rw [octet_pow, Nat.mod_eq_of_lt (BitVec.isLt _)]
              exact low_same _ _ (by rw [low_ofInt (by decide), low_ofInt h32]))]
            rfl
        | false =>
          rw [hpe] at k3 s3
          refine ⟨_, m.puts pd.toNat s.bytes f e, ⟨k3.set hok (bool false), e, Nat.le_succ e, rfl, ?_, hp, fun _ => hpe⟩, ?_⟩
          · rw [List.getElem?_set_self s3, show (e == e + 1) = false by simp]
          · rw [ite_eq_right (by decide), line_cons (c' := ⟨_, .i32 0 :: st, _⟩) rfl, line_set s3]
            rfl
      · have hlt : e < j := by omega
        rw [show (e == j) = false by simpa using hej, show (bool false : Value) = .i32 0 from rfl, walk_out hcl]
        exact ⟨ls, _, ⟨hl, e, by omega, rfl, by rw [hk, show (e == j) = false by simpa using hej, show (e == j + 1) = false by simp; omega], hp, fun _ => hn hlt⟩, rfl⟩)
    n (Nat.le_refl n) (ls.set ok (bool true)) m ⟨hl.set hok _, 0, Nat.le_refl 0, rfl, List.getElem?_set_self so_, fun i hi => absurd hi (Nat.not_lt_zero i), fun h => absurd h (Nat.lt_irrefl 0)⟩
  have hall : (List.range n).all p = (e == n) := by
    by_cases h : e = n
    · subst h
      rw [beq_self_eq_true, List.all_eq_true]
      exact fun i hi => hp i (List.mem_range.mp hi)
    · rw [show (e == n) = false by simpa using h, List.all_eq_false]
      exact ⟨e, List.mem_range.mpr (by omega), by rw [hn (by omega)]; decide⟩
  refine ⟨ls', m', e == n, row n s.bytes f, h1, hk, ?_, ⟨row e s.bytes f, ?_, ?_⟩, ?_, ?_⟩
  · rw [walk_flat (c' := ⟨ls.set ok (bool true), st, m⟩)]
    · exact h3
    · rw [run_one, line_cons (c' := ⟨ls, .i32 1 :: st, m⟩) rfl]; exact line_set so_
  · rw [row_len]; exact Nat.mul_le_mul_right _ he
  · rw [hm]; exact m.puts_wrote _ e (bytes_pos s) _
  · intro h
    have h' : e = n := by simpa using h
    rw [hm, h']; exact m.puts_wrote _ n (bytes_pos s) _
  · have e5 : Ir.Soft.lane T o.checked [kr, k, k] [.bits (m.slice pa.toNat (n * s.bytes)), .bits (m.slice pb.toNat (n * s.bytes))] =
        .ok (Ir.Soft.option T kr ((Ir.Soft.sequence (((List.range n).map (cell s.bytes (m.slice pa.toNat (n * s.bytes)))).zipWith
          (fun a b => (Ir.Soft.arith (.int (tyOf g s.bits)) o.arith a b).toOption) ((List.range n).map (cell s.bytes (m.slice pb.toNat (n * s.bytes)))))).map (Ir.Soft.pack ⟨laneTy g s, n⟩))) := by
      cases o <;> simp only [Ir.Soft.lane, SatOp.checked, SatOp.arith, List.headD_cons, List.getD_cons_zero, List.getD_cons_succ, hr, lanes_cell, laneTy_bytes] <;> rfl
    rw [e5, zip_range]
    have e6 : ((List.range n).map fun i => (Ir.Soft.arith (.int (tyOf g s.bits)) o.arith (cell s.bytes (m.slice pa.toNat (n * s.bytes)) i) (cell s.bytes (m.slice pb.toNat (n * s.bytes)) i)).toOption) =
        (List.range n).map fun i => if p i then some (f i) else none := by
      apply List.map_congr_left
      intro i _
      rw [← cell_word s _ i, ← cell_word s (m.slice pb.toNat (n * s.bytes)) i]
      exact arith_checked s.pos o g _ _
    rw [e6, all_some, hall]
    cases e == n
    · rfl
    · show Except.ok (Ir.Soft.option T kr (some (Ir.Soft.pack ⟨laneTy g s, n⟩ ((List.range n).map f)))) = _
      rw [pack_row, laneTy_bytes]; rfl

end

end Wasm.VecIr
