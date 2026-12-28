import Wasm.VecSwap

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes
open Ir (LaneOp)

section

variable {most N n : Nat} {pa pd : BitVec 32} {T : Ir.Types} {kr k ks : Ir.Key} {ls st : List Value} {m : Memory} {t : FltTy} {l : Nat → Nat}

def Has (t : FltTy) (l : Nat → Nat) (n : Nat) (x : Nat → Nat) (ls : List Value) : Prop :=
  ∀ i, i < n → ∃ y, ls[l i]? = some (t.value y) ∧ y < 2 ^ t.shape.bits ∧ Near t (x i) y

def Slots (l : Nat → Nat) (n : Nat) (ls : List Value) : Prop := (∀ i, i < n → l i < ls.length) ∧ ∀ i j, i < n → j < n → l i = l j → i = j

def foldLevel (l : Nat → Nat) (op : Instr) (n : Nat) : List Instr :=
  (List.range n).flatMap fun j => [.localGet (l j), .localGet (l (n + j)), op, .localSet (l j)]

theorem foldLevel_meets {op : FltBin} (hj : Joins t (op.eval t.fmt)) {x : Nat → Nat} (hs : Slots l (n + n) ls) (h : Has t l (n + n) x ls) :
    Meets most (foldLevel l (.fltBin t op) n) ⟨ls, st, m⟩ fun c => c.stack = st ∧ c.mem = m ∧ c.locals.length = ls.length ∧ Has t l n (fun i => op.eval t.fmt (x i) (x (n + i))) c.locals := by
  let I := fun (j : Nat) (ls' : List Value) (m' : Memory) => m' = m ∧ ls'.length = ls.length ∧ Has t l j (fun i => op.eval t.fmt (x i) (x (n + i))) ls' ∧
    ∀ i, j ≤ i → i < n + n → ls'[l i]? = ls[l i]?
  refine (meets_loop (n := n) (I := I) (st := st) (fun j hj1 ls' m' hi => ?_) n (Nat.le_refl n) ls m ⟨rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero _), fun _ _ _ => rfl⟩).imp ?_
  · obtain ⟨rfl, h1, h2, h3⟩ := hi
    obtain ⟨y1, a1, b1, c1⟩ := h j (by omega)
    obtain ⟨y2, a2, b2, c2⟩ := h (n + j) (by omega)
    have g1 := (h3 j (Nat.le_refl j) (by omega)).trans a1
    have g2 := (h3 (n + j) (by omega) (by omega)).trans a2
    have sj : l j < ls'.length := by rw [h1]; exact hs.1 j (by omega)
    refine Meets.append [.fltBin t op, .localSet (l j)] [.localGet (l j), .localGet (l (n + j))] _ (Meets.line (d := ⟨ls', t.value y2 :: t.value y1 :: st, m'⟩) ?_ ?_)
    · rw [line_cons (line_get (c := ⟨ls', st, m'⟩) g1)]
      exact line_get (c := ⟨ls', _, m'⟩) g2
    · refine Meets.append [.localSet (l j)] [.fltBin t op] _ (fltBin_meets op b1 b2 fun z z1 z2 => ?_)
      refine Meets.line (d := ⟨ls'.set (l j) (t.value z), st, m'⟩) (line_set sj) ⟨rfl, rfl, by rw [List.length_set]; exact h1, fun i hi => ?_, fun i h4 h5 => ?_⟩
      · by_cases e : i = j
        · subst e; exact ⟨z, List.getElem?_set_self sj, z1, hj.near c1 c2 z2⟩
        · obtain ⟨y, q1, q2⟩ := h2 i (by omega)
          refine ⟨y, ?_, q2⟩
          rw [List.getElem?_set_ne (fun q => e (hs.2 j i (by omega) (by omega) q).symm)]; exact q1
      · rw [List.getElem?_set_ne (fun q => by have := hs.2 j i (by omega) h5 q; omega)]
        exact h3 i (by omega) h5
  · rintro ⟨l1, s1, m1⟩ ⟨h1, h2, h3, h4, _⟩
    exact ⟨h1, h2, h3, h4⟩

def foldCode (l : Nat → Nat) (op : Instr) : Nat → List Instr
  | 0 => []
  | k + 1 => foldLevel l op (2 ^ k) ++ foldCode l op k

theorem foldCode_meets {op : FltBin} (hj : Joins t (op.eval t.fmt)) (d k : Nat) : ∀ {ls : List Value} {x : Nat → Nat}, Slots l (2 ^ k) ls → Has t l (2 ^ k) x ls →
    Meets most (foldCode l (.fltBin t op) k ++ [.localGet (l 0)]) ⟨ls, st, m⟩ fun c => c.mem = m ∧ c.locals.length = ls.length ∧
      ∃ y, c.stack = t.value y :: st ∧ y < 2 ^ t.shape.bits ∧ Near t (Ir.Soft.tree (op.eval t.fmt) (k + d) ((List.range (2 ^ k)).map x)) y := by
  induction k with
  | zero =>
    intro ls x hs h
    obtain ⟨y, a, b, c⟩ := h 0 (by decide)
    refine Meets.line (d := ⟨ls, t.value y :: st, m⟩) (line_get (c := ⟨ls, st, m⟩) a) ⟨rfl, rfl, y, rfl, b, ?_⟩
    rw [show (List.range (2 ^ 0)).map x = [x 0] from rfl, tree_one]; exact c
  | succ k ih =>
    intro ls x hs h
    have e : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    rw [e] at hs h
    unfold foldCode
    rw [List.append_assoc]
    refine Meets.append _ _ _ ((foldLevel_meets hj hs h).imp ?_)
    rintro ⟨l1, s1, m1⟩ ⟨h1, h2, h3, h4⟩
    cases h1; cases h2
    refine (ih ⟨fun i hi => by rw [h3]; exact hs.1 i (by omega), fun i j hi hj => hs.2 i j (by omega) (by omega)⟩ h4).imp ?_
    rintro c ⟨g1, g2, y, g3, g4, g5⟩
    refine ⟨g1, g2.trans h3, y, g3, g4, ?_⟩
    rw [show k + 1 + d = (k + d) + 1 by omega, e, tree_step _ _ _ (Nat.two_pow_pos k)]
    exact g5

def foldFirst (l : Nat → Nat) (t : FltTy) (op : Instr) (a al n : Nat) : List Instr :=
  (List.range n).flatMap fun j => laneIn a (FltTy.ld t) al t.shape.bytes j ++ (laneIn a (FltTy.ld t) al t.shape.bytes (n + j) ++ [op, .localSet (l j)])

theorem foldFirst_meets {op : FltBin} {a al : Nat} (hs : Slots l n ls) (hal : ∀ i, i < n → l i ≠ a) (ha : ls[a]? = some (.i32 pa))
    (hm : pa.toNat + (n + n) * t.shape.bytes ≤ m.size) :
    Meets most (foldFirst l t (.fltBin t op) a al n) ⟨ls, st, m⟩ fun c => c.stack = st ∧ c.mem = m ∧ c.locals.length = ls.length ∧
      Has t l n (fun i => op.eval t.fmt (cell t.shape.bytes (m.slice pa.toNat ((n + n) * t.shape.bytes)) i) (cell t.shape.bytes (m.slice pa.toNat ((n + n) * t.shape.bytes)) (n + i))) c.locals := by
  let x := cell t.shape.bytes (m.slice pa.toNat ((n + n) * t.shape.bytes))
  have hx := cell_flt t (m.slice pa.toNat ((n + n) * t.shape.bytes))
  let I := fun (j : Nat) (ls' : List Value) (m' : Memory) => m' = m ∧ ls'.length = ls.length ∧ Has t l j (fun i => op.eval t.fmt (x i) (x (n + i))) ls' ∧ ls'[a]? = some (.i32 pa)
  refine (meets_loop (n := n) (I := I) (st := st) (fun j hj1 ls' m' hi => ?_) n (Nat.le_refl n) ls m ⟨rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero _), ha⟩).imp ?_
  · obtain ⟨rfl, h1, h2, h3⟩ := hi
    have sj : l j < ls'.length := by rw [h1]; exact hs.1 j hj1
    refine Meets.append _ _ _ (Meets.line (laneIn_plain h3 (ld_bytes t) (show j < n + n by omega) hm) ?_)
    refine Meets.append _ _ _ (Meets.line (laneIn_plain h3 (ld_bytes t) (show n + j < n + n by omega) hm) ?_)
    rw [ld_value, ld_value]
    refine Meets.append [.localSet (l j)] [.fltBin t op] _ (fltBin_meets op (hx j) (hx (n + j)) fun z z1 z2 => ?_)
    refine Meets.line (d := ⟨ls'.set (l j) (t.value z), st, m'⟩) (line_set sj) ⟨rfl, rfl, by rw [List.length_set]; exact h1, fun i hi => ?_, ?_⟩
    · by_cases e : i = j
      · subst e; exact ⟨z, List.getElem?_set_self sj, z1, z2⟩
      · obtain ⟨y, q1, q2⟩ := h2 i (by omega)
        refine ⟨y, ?_, q2⟩
        rw [List.getElem?_set_ne (fun q => e (hs.2 j i hj1 (by omega) q).symm)]; exact q1
    · rw [List.getElem?_set_ne (hal j hj1)]; exact h3
  · rintro ⟨l1, s1, m1⟩ ⟨h1, h2, h3, h4, _⟩
    exact ⟨h1, h2, h3, h4⟩

theorem reduceAddF_plain {i a al : Nat} (hi : i ≤ 6) (hr : Ir.Soft.shape T kr = ⟨fltEl t, 1⟩) (hk : Ir.Soft.shape T k = ⟨fltEl t, 2 ^ (i + 1)⟩)
    (hs : Slots l (2 ^ i) ls) (hal : ∀ j, j < 2 ^ i → l j ≠ a) (ha : ls[a]? = some (.i32 pa)) (hm : pa.toNat + 2 ^ (i + 1) * t.shape.bytes ≤ m.size) :
    Meets most (foldFirst l t (.fltBin t .add) a al (2 ^ i) ++ (foldCode l (.fltBin t .add) i ++ [.localGet (l 0)])) ⟨ls, st, m⟩ fun c => c.mem = m ∧ c.locals.length = ls.length ∧
      ∃ y z, c.stack = t.value y :: st ∧ y < 2 ^ t.shape.bits ∧ Near t z y ∧
        Ir.Soft.lane T .vecReduceAdd [kr, k] [.bits (m.slice pa.toNat (2 ^ (i + 1) * t.shape.bytes))] = .ok (Ir.bytes t.shape.bytes z) := by
  have e : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by rw [Nat.pow_succ]; omega
  rw [e] at hk hm ⊢
  refine Meets.append _ _ _ ((foldFirst_meets (op := .add) hs hal ha hm).imp ?_)
  rintro ⟨l1, s1, m1⟩ ⟨h1, h2, h3, h4⟩
  cases h1; cases h2
  refine (foldCode_meets (op := .add) (add_joins t) (6 - i) i ⟨fun j hj => by rw [h3]; exact hs.1 j hj, hs.2⟩ h4).imp ?_
  rintro c ⟨g1, g2, y, g3, g4, g5⟩
  refine ⟨g1, g2.trans h3, y, _, g3, g4, g5, ?_⟩
  rw [lane_reduce (f := t.fmt.add) rfl hr hk, fltEl_bytes, show i + (6 - i) = 6 by omega, show 7 = 6 + 1 from rfl, tree_step _ _ _ (Nat.two_pow_pos i)]
  rfl

def orderCode (t : FltTy) (seed : List Instr) (c q a al n : Nat) : List Instr :=
  seed ++ ([.localSet c] ++ ((List.range n).flatMap (fun j => laneIn a (FltTy.ld t) al t.shape.bytes j ++ ([.localSet q, .localGet c, .localGet q, .fltBin t .add] ++ [.localSet c])) ++ [.localGet c]))

theorem ordered_plain {seed : List Instr} {c q a al z0 : Nat} (hr : Ir.Soft.shape T kr = ⟨fltEl t, 1⟩) (hk : Ir.Soft.shape T k = ⟨fltEl t, n⟩) (hks : Ir.Soft.shape T ks = ⟨fltEl t, 1⟩)
    (hz : z0 < 2 ^ t.shape.bits) (hseed : ∀ ls' st m', ls' = ls → line most seed ⟨ls', st, m'⟩ = some ⟨ls', t.value z0 :: st, m'⟩)
    (hc : c < ls.length) (hq : q < ls.length) (hcq : c ≠ q) (hca : c ≠ a) (hqa : q ≠ a) (ha : ls[a]? = some (.i32 pa)) (hm : pa.toNat + n * t.shape.bytes ≤ m.size) :
    Meets most (orderCode t seed c q a al n) ⟨ls, st, m⟩ fun d => d.mem = m ∧ d.locals.length = ls.length ∧ ∃ y z, d.stack = t.value y :: st ∧ y < 2 ^ t.shape.bits ∧ Near t z y ∧
      Ir.Soft.lane T .vecReduceAddOrdered [kr, k, ks] [.bits (m.slice pa.toNat (n * t.shape.bytes)), .bits (Ir.bytes t.shape.bytes z0)] = .ok (Ir.bytes t.shape.bytes z) := by
  let x := cell t.shape.bytes (m.slice pa.toNat (n * t.shape.bytes))
  have hx := cell_flt t (m.slice pa.toNat (n * t.shape.bytes))
  let S := fun j => ((List.range j).map x).foldl t.fmt.add z0
  let I := fun (j : Nat) (ls' : List Value) (m' : Memory) => m' = m ∧ ls'.length = ls.length ∧ ls'[a]? = some (.i32 pa) ∧ ∃ y, ls'[c]? = some (t.value y) ∧ y < 2 ^ t.shape.bits ∧ Near t (S j) y
  unfold orderCode
  refine Meets.append _ _ _ (Meets.line (hseed ls st m rfl) ?_)
  refine Meets.append _ _ _ (Meets.line (d := ⟨ls.set c (t.value z0), st, m⟩) (line_set hc) ?_)
  refine Meets.append _ _ _ ((meets_loop (n := n) (I := I) (st := st) (fun j hj1 ls' m' hi => ?_) n (Nat.le_refl n) (ls.set c (t.value z0)) m
    ⟨rfl, List.length_set, by rw [List.getElem?_set_ne hca]; exact ha, z0, List.getElem?_set_self hc, hz, near_self t hz⟩).imp ?_)
  · obtain ⟨rfl, h1, h2, y, h3, h4, h5⟩ := hi
    refine Meets.append _ _ _ (Meets.line (laneIn_plain h2 (ld_bytes t) hj1 hm) ?_)
    rw [ld_value]
    refine Meets.append _ _ _ (add_meets (op := .add) h4 (hx j) h3 (by rw [h1]; exact hq) hcq fun z z1 z2 => ?_)
    refine Meets.line (d := ⟨(ls'.set q (t.value (x j))).set c (t.value z), st, m'⟩) (line_set (by rw [List.length_set, h1]; exact hc)) ⟨rfl, rfl, by rw [List.length_set, List.length_set]; exact h1,
      by rw [List.getElem?_set_ne hca, List.getElem?_set_ne hqa]; exact h2, z, List.getElem?_set_self (by rw [List.length_set, h1]; exact hc), z1, ?_⟩
    have e : S (j + 1) = t.fmt.add (S j) (x j) := by
      show ((List.range (j + 1)).map x).foldl t.fmt.add z0 = _
      rw [List.range_succ, List.map_append, List.foldl_append]; rfl
    rw [e]
    exact (add_joins t).near h5 (near_self t (hx j)) z2
  · rintro ⟨l1, s1, m1⟩ ⟨rfl, rfl, h2, _, y, h3, h4, h5⟩
    refine Meets.line (d := ⟨l1, t.value y :: s1, m1⟩) (line_get (c := ⟨l1, s1, m1⟩) h3) ⟨rfl, h2, y, S n, rfl, h4, h5, ?_⟩
    have hz0 : cell t.shape.bytes (Ir.bytes t.shape.bytes z0) 0 = z0 := by
      have e := cell_row (b := t.shape.bytes) (n := 1) (f := fun _ => z0) (i := 0) (by decide)
      rw [octet_pow, Nat.mod_eq_of_lt hz] at e
      rw [show Ir.bytes t.shape.bytes z0 = row 1 t.shape.bytes fun _ => z0 by simp [row]]; exact e
    simp only [Ir.Soft.lane, List.headD_cons, List.getD_cons_zero, List.getD_cons_succ, hr, hk, hks, lanes_cell, fltEl_bytes]
    rw [show (List.range 1).map (cell t.shape.bytes (Ir.bytes t.shape.bytes z0)) = [z0] from congrArg (fun v => [v]) hz0]
    simp [Ir.Soft.pack, fltEl_bytes]
    rfl

end

end Wasm.VecIr
