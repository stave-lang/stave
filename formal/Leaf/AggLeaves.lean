import Leaf.AggWords

set_option autoImplicit false

namespace Leaf.Agg

open A64Leaf (isScalarTy scalarByteWidth)
open Leaf (bytes_length bytes_get)

abbrev LeafAt (T : Ir.Types) (ls : List (Ir.Ty × Nat)) (vs : List Ir.Val) (x : Nat) (b : UInt8) : Prop :=
  ∃ (i : Nat) (t : Ir.Ty) (o : Nat) (v : Ir.Val) (k : Nat), ls[i]? = some (t, o) ∧ vs[i]? = some v ∧ x = o + k ∧
    (T.encode 1 t v)[k]? = some (some b)

theorem LeafAt.left {T : Ir.Types} {ls ls' : List (Ir.Ty × Nat)} {vs vs' : List Ir.Val} {x : Nat} {b : UInt8}
    (h : LeafAt T ls vs x b) : LeafAt T (ls ++ ls') (vs ++ vs') x b := by
  obtain ⟨i, t, o, v, k, h1, h2, h3, h4⟩ := h
  exact ⟨i, t, o, v, k, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h1).1]; exact h1,
    by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h2).1]; exact h2, h3, h4⟩

theorem LeafAt.right {T : Ir.Types} {ls ls' : List (Ir.Ty × Nat)} {vs vs' : List Ir.Val} {x : Nat} {b : UInt8}
    (hl : ls.length = vs.length) (h : LeafAt T ls' vs' x b) : LeafAt T (ls ++ ls') (vs ++ vs') x b := by
  obtain ⟨i, t, o, v, k, h1, h2, h3, h4⟩ := h
  exact ⟨ls.length + i, t, o, v, k, by rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact h1,
    by rw [List.getElem?_append_right (by omega), show ls.length + i - vs.length = i by omega]; exact h2, h3, h4⟩

theorem enc_length (T : Ir.Types) (n : Nat) (t : Ir.Ty) (v : Ir.Val) : (T.encode (n + 1) t v).length = (T.lay t).size := by
  unfold Ir.Types.encode
  exact fit_length _ _

theorem enc_wide {T : Ir.Types} {t u : Ir.Ty} {s : Bool} (hk : T.key t = .ref s u ∨ T.key t = .ptr s u) (hw : T.wide u = true)
    (n : Nat) (a k : BitVec 64) : T.encode (n + 1) t (.fat a k) =
      Ir.fit (T.lay t).size (Ir.cells (Ir.bytes 8 a.toNat ++ Ir.bytes 8 k.toNat)) := by
  unfold Ir.Types.encode
  dsimp only
  rcases hk with h | h <;> rw [h] <;> dsimp only <;> rw [ite_eq_left hw]

theorem fit_full {n : Nat} {c : Ir.Cells} (h : c.length = n) : Ir.fit n c = c := by
  unfold Ir.fit
  rw [h, Nat.sub_self, List.replicate_zero, List.append_nil, ← h, List.take_length]

theorem enc_ptr {T : Ir.Types} {t : Ir.Ty} (h : isPtr T t = true) (n : Nat) (a : BitVec 64) :
    T.encode (n + 1) t (.addr a) = Ir.cells (Ir.bytes 8 a.toNat) := by
  obtain ⟨s, u, hk, hw, _, hz⟩ := ptr_key h
  unfold Ir.Types.encode
  dsimp only
  rw [hk]
  dsimp only
  rw [ite_eq_right (by rw [hw]; decide), hz]
  exact fit_full (by simp [Ir.cells, bytes_length])

theorem enc_len {T : Ir.Types} {t : Ir.Ty} (h : isLen T t = true) (n : Nat) (k : BitVec 64) :
    T.encode (n + 1) t (.int k.toNat) = Ir.cells (Ir.bytes 8 k.toNat) := by
  obtain ⟨hk, hz⟩ := len_key h
  unfold Ir.Types.encode
  dsimp only
  rw [hk]
  dsimp only
  rw [ite_eq_left (by rfl : Ir.Key.isInt (.int false .size) = true), hz]
  have e : (Ir.Key.int false .size).it.rep (Ir.Val.int (k.toNat : Int)).toInt = k.toNat := by
    change ((k.toNat : Int) % ((2 ^ 64 : Nat) : Int)).toNat = k.toNat
    rw [← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt k.isLt]
  rw [e]
  exact fit_full (by simp [Ir.cells, bytes_length])

theorem fat_leaves {T : Ir.Types} {K : Kit} (hK : K.ok T = true) {t u : Ir.Ty} {s : Bool}
    (hk : T.key t = .ref s u ∨ T.key t = .ptr s u) (hw : T.wide u = true) (hz : (T.lay t).size = 16) (n o : Nat) (a k : BitVec 64)
    {j : Nat} {b : UInt8} (h : (T.encode (n + 1) t (.fat a k))[j]? = some (some b)) :
    LeafAt T [(K.ptr, o), (K.len, o + 8)] [.addr a, .int k.toNat] (o + j) b := by
  simp only [Kit.ok, Bool.and_eq_true] at hK
  rw [enc_wide hk hw, hz] at h
  obtain ⟨h1, h2⟩ := fit_get.mp h
  unfold Ir.cells at h2
  rw [List.map_append] at h2
  by_cases hj : j < 8
  · rw [List.getElem?_append_left (by simpa [bytes_length] using hj)] at h2
    exact ⟨0, _, _, _, j, rfl, rfl, rfl, by rw [enc_ptr hK.1.2]; exact h2⟩
  · rw [List.getElem?_append_right (by simpa [bytes_length] using hj)] at h2
    simp only [List.length_map, bytes_length] at h2
    exact ⟨1, _, _, _, j - 8, rfl, rfl, by omega, by rw [enc_len hK.1.1.2]; exact h2⟩

theorem all_cells {T : Ir.Types} {g : Ir.Ty → Nat → Option (List (Ir.Ty × Nat))} {h : Ir.Ty → Option Shape} {m n o : Nat}
    (H : ∀ {u : Ir.Ty} {q : Nat} {ls : List (Ir.Ty × Nat)} {s : Shape} {v : Ir.Val} {vs : List Ir.Val}, g u q = some ls →
      h u = some s → pieces s v = some vs → ls.length = vs.length ∧ ∀ (j : Nat) (b : UInt8),
        (T.encode (m + 1) u v)[j]? = some (some b) → LeafAt T ls vs (q + j) b) :
    ∀ {us : List Ir.Ty} {qs : List Nat} {cur : Nat} {ls : List (Ir.Ty × Nat)} {ss : List Shape} {xs vs : List Ir.Val},
      leafAll T g n o us qs cur = some ls → allOf h us = some ss → pieces (Shape.ofList ss) (.agg xs) = some vs →
      ls.length = vs.length ∧ Spread (T.encode (m + 1)) cur (slotted us qs xs) ∧
        ∀ (i : Nat) (u : Ir.Ty) (q : Nat) (v : Ir.Val), (slotted us qs xs)[i]? = some ((u, q), v) → ∀ (j : Nat) (b : UInt8),
          (T.encode (m + 1) u v)[j]? = some (some b) → LeafAt T ls vs (o + q + j) b
  | [], [], cur, ls, ss, xs, vs, h1, h2, h3 => by
    cases h1; cases h2
    cases xs with
    | nil => cases h3; exact ⟨rfl, trivial, fun i u q v h => by simp [slotted] at h⟩
    | cons => cases h3
  | [], _ :: _, _, _, _, _, _, h1, _, _ => by cases h1
  | _ :: _, [], _, _, _, _, _, h1, _, _ => by cases h1
  | u :: us, q :: qs, cur, ls, ss, xs, vs, h1, h2, h3 => by
    simp only [leafAll] at h1
    split at h1
    · rename_i hc
      split at h1
      · rename_i a b e1 e2
        cases h1
        simp only [allOf] at h2
        split at h2
        · rename_i s ss' e3 e4
          cases h2
          cases xs with
          | nil => cases h3
          | cons x xs =>
            simp only [Shape.ofList, pieces] at h3
            split at h3
            · rename_i c d e5 e6
              cases h3
              obtain ⟨p1, p2⟩ := H e1 e3 e5
              obtain ⟨p3, p4, p5⟩ := all_cells H e2 e4 e6
              refine ⟨by rw [List.length_append, List.length_append, p1, p3], ⟨hc.1, by rw [enc_length]; exact p4⟩,
                fun i u' q' v hi j b hj => ?_⟩
              cases i with
              | zero => cases hi; exact (p2 j b hj).left
              | succ i => exact (p5 i u' q' v hi j b hj).right p1
            · cases h3
        · cases h2
      · cases h1
    · cases h1

theorem slotted_inside {T : Ir.Types} {g : Ir.Ty → Nat → Option (List (Ir.Ty × Nat))} {m n o : Nat} :
    ∀ {us : List Ir.Ty} {qs : List Nat} {cur : Nat} {ls : List (Ir.Ty × Nat)} (xs : List Ir.Val),
      leafAll T g n o us qs cur = some ls → Inside (T.encode (m + 1)) n (slotted us qs xs)
  | [], _, _, _, _, _ => fun i t o v h => by simp [slotted] at h
  | _ :: _, [], _, _, _, _ => fun i t o v h => by simp [slotted] at h
  | _ :: _, _ :: _, _, _, [], _ => fun i t o v h => by simp [slotted] at h
  | u :: us, q :: qs, cur, ls, x :: xs, h => by
    simp only [leafAll] at h
    split at h
    · rename_i hc
      split at h
      · rename_i a b e1 e2
        intro i t' o' v hi
        cases i with
        | zero => cases hi; rw [enc_length]; exact hc.2
        | succ i => exact slotted_inside xs e2 i t' o' v hi
      · cases h
    · cases h

theorem struct_leaves {T : Ir.Types} {g : Ir.Ty → Nat → Option (List (Ir.Ty × Nat))} {h : Ir.Ty → Option Shape} {m o : Nat}
    (H : ∀ {u : Ir.Ty} {q : Nat} {ls : List (Ir.Ty × Nat)} {s : Shape} {v : Ir.Val} {vs : List Ir.Val}, g u q = some ls →
      h u = some s → pieces s v = some vs → ls.length = vs.length ∧ ∀ (j : Nat) (b : UInt8),
        (T.encode (m + 1) u v)[j]? = some (some b) → LeafAt T ls vs (q + j) b)
    {us : List Ir.Ty} {qs : List Nat} {n : Nat} {ls : List (Ir.Ty × Nat)} {ss : List Shape} {v : Ir.Val} {vs : List Ir.Val}
    (h1 : leafAll T g n o us qs 0 = some ls) (h2 : allOf h us = some ss) (h3 : pieces (Shape.ofList ss) v = some vs) :
    ls.length = vs.length ∧ ∃ xs, v = .agg xs ∧ ∀ (j : Nat) (b : UInt8),
      (Ir.fit n (Ir.fields (T.encode (m + 1)) 0 (slotted us qs xs)))[j]? = some (some b) → LeafAt T ls vs (o + j) b := by
  obtain ⟨xs, rfl⟩ : ∃ xs, v = .agg xs := by
    cases ss <;> cases v <;> first | exact ⟨_, rfl⟩ | cases h3
  obtain ⟨p1, p2, p3⟩ := all_cells H h1 h2 h3
  refine ⟨p1, xs, rfl, fun j b hj => ?_⟩
  obtain ⟨i, t, q, v, k, e1, e2, e3⟩ := fields_only p2 (fit_get.mp hj).2
  rw [Nat.zero_add] at e2
  rw [e2, ← Nat.add_assoc]
  exact p3 i t q v e1 k b e3

theorem leaf_cells {T : Ir.Types} {K : Kit} (hK : K.ok T = true) : ∀ (n : Nat) {m : Nat}, n ≤ m →
    ∀ {t : Ir.Ty} {o : Nat} {ls : List (Ir.Ty × Nat)} {s : Shape} {v : Ir.Val} {vs : List Ir.Val},
      leavesOf T K n t o = some ls → shapeOf T n t = some s → pieces s v = some vs →
        ls.length = vs.length ∧ ∀ (j : Nat) (b : UInt8), (T.encode m t v)[j]? = some (some b) → LeafAt T ls vs (o + j) b
  | 0, _, _, _, _, _, _, _, _, h, _, _ => by cases h
  | n + 1, 0, h, _, _, _, _, _, _, _, _, _ => by cases h
  | n + 1, m + 1, hm, t, o, ls, s, v, vs, h1, h2, h3 => by
    have deep : ∀ {us : List Ir.Ty} {qs : List Nat} {z : Nat} {ss : List Shape}, 
        leafAll T (leavesOf T K n) z o us qs 0 = some ls → allOf (shapeOf T n) us = some ss →
        pieces (Shape.ofList ss) v = some vs → ls.length = vs.length ∧ ∃ xs, v = .agg xs ∧ ∀ (j : Nat) (b : UInt8),
          (Ir.fit z (Ir.fields (T.encode m) 0 (slotted us qs xs)))[j]? = some (some b) → LeafAt T ls vs (o + j) b := by
      intro us qs z ss e1 e2 e3
      cases m with
      | zero =>
        obtain rfl : n = 0 := by omega
        cases us with
        | nil =>
          cases qs with
          | nil =>
            cases e1; cases e2
            cases v with
            | agg xs =>
              cases xs with
              | nil => cases e3; exact ⟨rfl, [], rfl, fun j b hj => by
                  have := (fit_get.mp hj).2
                  cases this⟩
              | cons => cases e3
            | _ => cases e3
          | cons => cases e1
        | cons u us => simp only [allOf, shapeOf] at e2; cases e2
      | succ m => exact struct_leaves (fun a b c => leaf_cells hK n (by omega) a b c) e1 e2 e3
    simp only [leavesOf] at h1
    simp only [shapeOf] at h2
    split at h1
    · rename_i hs
      rw [ite_eq_left hs] at h2
      cases h1; cases h2; cases h3
      exact ⟨rfl, fun j b hj => ⟨0, _, _, _, j, rfl, rfl, rfl, by rw [encode_scalar hs 0 m]; exact hj⟩⟩
    · rename_i hs
      rw [ite_eq_right hs] at h2
      split at h1
      · rename_i c u hk
        rw [hk] at h2
        dsimp only at h2
        split at h1
        · rename_i hw
          rw [ite_eq_left hw] at h2
          cases h1; cases h2
          simp only [Bool.and_eq_true, beq_iff_eq] at hw
          cases v <;> first | cases h3 | skip
          exact ⟨rfl, fun j b hj => fat_leaves hK (.inl hk) hw.1 hw.2 m o _ _ hj⟩
        · cases h1
      · rename_i c u hk
        rw [hk] at h2
        dsimp only at h2
        split at h1
        · rename_i hw
          rw [ite_eq_left hw] at h2
          cases h1; cases h2
          simp only [Bool.and_eq_true, beq_iff_eq] at hw
          cases v <;> first | cases h3 | skip
          exact ⟨rfl, fun j b hj => fat_leaves hK (.inr hk) hw.1 hw.2 m o _ _ hj⟩
        · cases h1
      · rename_i us hk
        rw [hk] at h2
        simp only [Option.map_eq_some_iff] at h2
        obtain ⟨ss, e2, rfl⟩ := h2
        obtain ⟨p1, xs, rfl, p2⟩ := deep h1 e2 h3
        refine ⟨p1, fun j b hj => p2 j b ?_⟩
        unfold Ir.Types.encode at hj
        dsimp only at hj
        rw [hk] at hj
        exact hj
      · rename_i d as hk
        rw [hk] at h2
        dsimp only at h2
        split at h1
        · rename_i us hsh
          rw [hsh] at h2
          simp only [Option.map_eq_some_iff] at h2
          obtain ⟨ss, e2, rfl⟩ := h2
          obtain ⟨p1, xs, rfl, p2⟩ := deep h1 e2 h3
          refine ⟨p1, fun j b hj => p2 j b ?_⟩
          unfold Ir.Types.encode at hj
          dsimp only at hj
          rw [hk] at hj
          dsimp only at hj
          rw [hsh] at hj
          exact hj
        · cases h1
      · cases h1

end Leaf.Agg
