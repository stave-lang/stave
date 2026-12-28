import Wasm.VecMulWide

set_option autoImplicit false

namespace Wasm.VecIr

open Ir (LaneOp)
open Ir.Soft (El)

structure Selects (bad : Nat → Bool) (K : Nat → Int) (f : Nat → Nat → Nat) : Prop where
  both : ∀ a b, bad (f a b) = (bad a || bad b)
  one : ∀ a b, bad a = false → bad b = false → f a b = a ∨ f a b = b
  left : ∀ a b, bad a = false → bad b = false → K (f a b) ≤ K a
  right : ∀ a b, bad a = false → bad b = false → K (f a b) ≤ K b

def Chosen (bad : Nat → Bool) (K : Nat → Int) (l : List Nat) (r : Nat) : Prop :=
  (∃ x ∈ l, bad x = true) ∧ bad r = true ∨ (∀ x ∈ l, bad x = false) ∧ r ∈ l ∧ ∀ x ∈ l, K r ≤ K x

section

variable {bad : Nat → Bool} {K : Nat → Int} {f : Nat → Nat → Nat}

theorem Chosen.good {l : List Nat} {r : Nat} (h : Chosen bad K l r) (hb : bad r = false) : (∀ x ∈ l, bad x = false) ∧ r ∈ l ∧ ∀ x ∈ l, K r ≤ K x := by
  rcases h with ⟨_, h⟩ | h
  · rw [h] at hb; cases hb
  · exact h

theorem chosen_fold (S : Selects bad K f) : ∀ (ys pre : List Nat) (r : Nat), Chosen bad K pre r → Chosen bad K (pre ++ ys) (ys.foldl f r)
  | [], pre, r, h => by rw [List.append_nil]; exact h
  | y :: ys, pre, r, h => by
    have h2 : Chosen bad K (pre ++ [y]) (f r y) := by
      have hb := S.both r y
      rcases h with ⟨⟨x, hx, h1⟩, h2⟩ | ⟨h1, h2, h3⟩
      · exact .inl ⟨⟨x, List.mem_append_left _ hx, h1⟩, by rw [hb, h2]; rfl⟩
      · by_cases hy : bad y = true
        · exact .inl ⟨⟨y, by simp, hy⟩, by rw [hb, hy, Bool.or_true]⟩
        · have hy' : bad y = false := by simpa using hy
          have hr := h1 r h2
          refine .inr ⟨?_, ?_, ?_⟩
          · intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact h1 x hx
            · rw [List.mem_singleton.mp hx]; exact hy'
          · rcases S.one r y hr hy' with e | e
            · rw [e]; exact List.mem_append_left _ h2
            · rw [e]; simp
          · intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact Int.le_trans (S.left r y hr hy') (h3 x hx)
            · rw [List.mem_singleton.mp hx]; exact S.right r y hr hy'
    have h3 := chosen_fold S ys _ _ h2
    rw [List.append_assoc] at h3
    exact h3

theorem chosen_tree (S : Selects bad K f) : ∀ (i n : Nat) (l : List Nat), i ≤ n → l.length = 2 ^ i → Chosen bad K l (Ir.Soft.tree f n l)
  | 0, n, l, _, hl => by
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (show l.length = 1 from hl)
    rw [tree_one]
    cases h : bad x
    · exact .inr ⟨by simpa using h, by simp, by simp⟩
    · exact .inl ⟨⟨x, by simp, h⟩, h⟩
  | i + 1, 0, l, h, _ => absurd h (by omega)
  | i + 1, n + 1, l, h, hl => by
    have hp := Nat.two_pow_pos i
    have hh : l.length / 2 = 2 ^ i := by rw [hl, Nat.pow_succ]; omega
    have hlen : l.length = 2 ^ i + 2 ^ i := by rw [hl, Nat.pow_succ]; omega
    rw [Ir.Soft.tree, ite_eq_right (by omega), hh]
    have hz : ((l.take (2 ^ i)).zipWith f (l.drop (2 ^ i))).length = 2 ^ i := by simp [hlen]
    have ih := chosen_tree S i n _ (by omega) hz
    have pair : ∀ x ∈ l, ∃ a b, f a b ∈ (l.take (2 ^ i)).zipWith f (l.drop (2 ^ i)) ∧ a ∈ l ∧ b ∈ l ∧ (x = a ∨ x = b) := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      by_cases hk2 : k < 2 ^ i
      · refine ⟨l[k], l[2 ^ i + k], List.mem_iff_getElem.mpr ⟨k, by omega, by rw [List.getElem_zipWith, List.getElem_take, List.getElem_drop]⟩, List.getElem_mem _, List.getElem_mem _, .inl rfl⟩
      · refine ⟨l[k - 2 ^ i], l[2 ^ i + (k - 2 ^ i)], List.mem_iff_getElem.mpr ⟨k - 2 ^ i, by omega, by rw [List.getElem_zipWith, List.getElem_take, List.getElem_drop]⟩, List.getElem_mem _, List.getElem_mem _, .inr ?_⟩
        congr 1; omega
    have back : ∀ y ∈ (l.take (2 ^ i)).zipWith f (l.drop (2 ^ i)), ∃ a ∈ l, ∃ b ∈ l, y = f a b := by
      intro y hy
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
      rw [List.getElem_zipWith]
      exact ⟨_, List.mem_of_mem_take (List.getElem_mem _), _, List.mem_of_mem_drop (List.getElem_mem _), rfl⟩
    rcases ih with ⟨⟨y, hy, h1⟩, h2⟩ | ⟨h1, h2, h3⟩
    · obtain ⟨a, ha, b, hb, rfl⟩ := back y hy
      rw [S.both, Bool.or_eq_true] at h1
      refine .inl ⟨?_, h2⟩
      rcases h1 with h1 | h1
      · exact ⟨a, ha, h1⟩
      · exact ⟨b, hb, h1⟩
    · have fine : ∀ x ∈ l, bad x = false := by
        intro x hx
        obtain ⟨a, b, hm, _, _, hx⟩ := pair x hx
        have h4 := h1 _ hm
        rw [S.both, Bool.or_eq_false_iff] at h4
        rcases hx with rfl | rfl
        · exact h4.1
        · exact h4.2
      refine .inr ⟨fine, ?_, ?_⟩
      · obtain ⟨a, ha, b, hb, e⟩ := back _ h2
        rw [e]
        rcases S.one a b (fine a ha) (fine b hb) with e | e <;> rw [e]
        · exact ha
        · exact hb
      · intro x hx
        obtain ⟨a, b, hm, ha, hb, hx⟩ := pair x hx
        have h4 := h3 _ hm
        rcases hx with rfl | rfl
        · exact Int.le_trans h4 (S.left _ _ (fine _ ha) (fine _ hb))
        · exact Int.le_trans h4 (S.right _ _ (fine _ ha) (fine _ hb))

theorem chosen_same {l : List Nat} {r s : Nat} (hi : ∀ a ∈ l, ∀ b ∈ l, K a = K b → a = b) (h1 : Chosen bad K l r) (h2 : Chosen bad K l s) : r = s ∨ bad r = true ∧ bad s = true := by
  rcases h1 with ⟨⟨x, hx, e⟩, h1⟩ | ⟨h1, h3, h4⟩
  · rcases h2 with ⟨_, h2⟩ | ⟨h2, _⟩
    · exact .inr ⟨h1, h2⟩
    · rw [h2 x hx] at e; cases e
  · rcases h2 with ⟨⟨x, hx, e⟩, _⟩ | ⟨_, h5, h6⟩
    · rw [h1 x hx] at e; cases e
    · exact .inl (hi r h3 s h5 (Int.le_antisymm (h4 s h5) (h6 r h3)))

end

section

variable {ls st : List Value} {m : Memory} {most : Nat} {t : FltTy} {pa : BitVec 32} {T : Ir.Types} {kr k : Ir.Key}

def chainCode (t : FltTy) (op : FltBin) (c q a al n : Nat) : List Instr :=
  laneIn a (FltTy.ld t) al t.shape.bytes 0 ++ ([.localSet c] ++ ((List.range n).flatMap (fun j => laneIn a (FltTy.ld t) al t.shape.bytes (j + 1) ++ ([.localSet q, .localGet c, .localGet q, .fltBin t op] ++ [.localSet c])) ++ [.localGet c]))

theorem chain_meets {op : FltBin} (hj : Joins t (op.eval t.fmt)) {c q a al n : Nat} (hc : c < ls.length) (hq : q < ls.length) (hcq : c ≠ q) (hca : c ≠ a) (hqa : q ≠ a) (ha : ls[a]? = some (.i32 pa))
    (hm : pa.toNat + (n + 1) * t.shape.bytes ≤ m.size) :
    Meets most (chainCode t op c q a al n) ⟨ls, st, m⟩ fun d => d.mem = m ∧ d.locals.length = ls.length ∧ ∃ y, d.stack = t.value y :: st ∧ y < 2 ^ t.shape.bits ∧
      Near t (((List.range n).map fun j => cell t.shape.bytes (m.slice pa.toNat ((n + 1) * t.shape.bytes)) (j + 1)).foldl (op.eval t.fmt) (cell t.shape.bytes (m.slice pa.toNat ((n + 1) * t.shape.bytes)) 0)) y := by
  let x := cell t.shape.bytes (m.slice pa.toNat ((n + 1) * t.shape.bytes))
  have hx := cell_flt t (m.slice pa.toNat ((n + 1) * t.shape.bytes))
  let S := fun j => ((List.range j).map fun j => x (j + 1)).foldl (op.eval t.fmt) (x 0)
  let I := fun (j : Nat) (ls' : List Value) (m' : Memory) => m' = m ∧ ls'.length = ls.length ∧ ls'[a]? = some (.i32 pa) ∧ ∃ y, ls'[c]? = some (t.value y) ∧ y < 2 ^ t.shape.bits ∧ Near t (S j) y
  unfold chainCode
  refine Meets.append _ _ _ (Meets.line (laneIn_plain ha (ld_bytes t) (Nat.succ_pos n) hm) ?_)
  rw [ld_value]
  refine Meets.append _ _ _ (Meets.line (d := ⟨ls.set c (t.value (x 0)), st, m⟩) (line_set hc) ?_)
  refine Meets.append _ _ _ ((meets_loop (n := n) (I := I) (st := st) (fun j hj1 ls' m' hi => ?_) n (Nat.le_refl n) (ls.set c (t.value (x 0))) m
    ⟨rfl, List.length_set, by rw [List.getElem?_set_ne hca]; exact ha, x 0, List.getElem?_set_self hc, hx 0, near_self t (hx 0)⟩).imp ?_)
  · obtain ⟨rfl, h1, h2, y, h3, h4, h5⟩ := hi
    refine Meets.append _ _ _ (Meets.line (laneIn_plain h2 (ld_bytes t) (Nat.succ_lt_succ hj1) hm) ?_)
    rw [ld_value]
    refine Meets.append _ _ _ (add_meets (op := op) h4 (hx (j + 1)) h3 (by rw [h1]; exact hq) hcq fun z z1 z2 => ?_)
    refine Meets.line (d := ⟨(ls'.set q (t.value (x (j + 1)))).set c (t.value z), st, m'⟩) (line_set (by rw [List.length_set, h1]; exact hc)) ⟨rfl, rfl, by rw [List.length_set, List.length_set]; exact h1,
      by rw [List.getElem?_set_ne hca, List.getElem?_set_ne hqa]; exact h2, z, List.getElem?_set_self (by rw [List.length_set, h1]; exact hc), z1, ?_⟩
    have e : S (j + 1) = op.eval t.fmt (S j) (x (j + 1)) := by
      show ((List.range (j + 1)).map fun j => x (j + 1)).foldl (op.eval t.fmt) (x 0) = _
      rw [List.range_succ, List.map_append, List.foldl_append]; rfl
    rw [e]
    exact hj.near h5 (near_self t (hx (j + 1))) z2
  · rintro ⟨l1, s1, m1⟩ ⟨rfl, rfl, h2, _, y, h3, h4, h5⟩
    exact Meets.line (d := ⟨l1, t.value y :: s1, m1⟩) (line_get (c := ⟨l1, s1, m1⟩) h3) ⟨rfl, h2, y, rfl, h4, h5⟩

end

end Wasm.VecIr
