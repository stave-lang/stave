import A64Leaf.WholeDefs

set_option autoImplicit false

namespace A64Leaf

theorem applyMemWrite_byte_at (mem : BitVec 64 → Option (BitVec 8))
    (mw : A64.MemWidth) (addr val : BitVec 64) (j : Nat) (hj : j < mw.bytes) :
    applyMemWrite mem mw addr val (addr + BitVec.ofNat 64 j) =
      some (((val >>> (8 * j)).setWidth 8)) := by
  have hne : ∀ a b : Nat, a < 8 → b < 8 → a ≠ b →
      addr + BitVec.ofNat 64 a ≠ addr + BitVec.ofNat 64 b := by
    intro a b ha hb hab heq
    have htn := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at htn
    omega
  have hbv_shift : ∀ (v : BitVec 64) (k : Nat), k < 8 →
      ((v >>> (8 * k)).setWidth 8) =
      (if k < 4 then ((v.setWidth 32) >>> (8 * k)).setWidth 8
       else (((v >>> 32).setWidth 32) >>> (8 * (k - 4))).setWidth 8) := by
    intro v k hk
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h4 : k < 4
    · simp only [h4, ite_true, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
        BitVec.getLsbD_ushiftRight, show 8 * k + i < 32 by omega]
    · simp only [h4, ite_false, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
        BitVec.getLsbD_ushiftRight, show 8 * (k - 4) + i < 32 by omega]
      congr 1; omega
  cases mw with
  | b =>
    cases j with
    | zero => simp [applyMemWrite, applyByteAt]
    | succ _ => simp [A64.MemWidth.bytes] at hj
  | h =>
    match j, hj with
    | 0, _ =>
      have h01 : addr ≠ addr + 1#64 := by simpa using hne 0 1 (by omega) (by omega) (by omega)
      simp only [applyMemWrite, applyByteAt, BitVec.add_zero, h01, ite_false, ite_true]
      congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [hi]
    | 1, _ =>
      simp only [applyMemWrite, applyByteAt, ite_true]
      congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, show 8 + i < 16 by omega]
  | w =>
    match j, hj with
    | 0, _ =>
      have h01 : addr ≠ addr + 1#64 := by simpa using hne 0 1 (by omega) (by omega) (by omega)
      have h02 : addr ≠ addr + 2#64 := by simpa using hne 0 2 (by omega) (by omega) (by omega)
      have h03 : addr ≠ addr + 3#64 := by simpa using hne 0 3 (by omega) (by omega) (by omega)
      simp only [applyMemWrite, applyByteAt, BitVec.add_zero, h03, h02, h01, ite_false, ite_true]
      congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
    | 1, _ =>
      have h12 := hne 1 2 (by omega) (by omega) (by omega)
      have h13 := hne 1 3 (by omega) (by omega) (by omega)
      simp only [applyMemWrite, applyByteAt, BitVec.ofNat_eq_ofNat, h13, h12, ite_false, ite_true]
      congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, show 8 + i < 32 by omega]
    | 2, _ =>
      have h23 := hne 2 3 (by omega) (by omega) (by omega)
      simp only [applyMemWrite, applyByteAt, BitVec.ofNat_eq_ofNat, h23, ite_false, ite_true]
      congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, show 16 + i < 32 by omega]
    | 3, _ =>
      simp only [applyMemWrite, applyByteAt, BitVec.ofNat_eq_ofNat, ite_true]
      congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, show 24 + i < 32 by omega]
  | x =>
    have hj8 : j < 8 := hj
    rw [hbv_shift val j hj8]
    match j, hj8 with
    | 0, _ =>
      simp only [applyMemWrite, applyByteAt, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
      repeat rw [ite_eq_right (by simpa using hne 0 _ (by omega) (by omega) (by omega))]
      simp only [ite_true, show 0 < 4 by omega, Nat.mul_zero, BitVec.ushiftRight_zero]
    | 1, _ =>
      simp only [applyMemWrite, applyByteAt, BitVec.ofNat_eq_ofNat]
      repeat rw [ite_eq_right (by exact hne 1 _ (by omega) (by omega) (by omega))]
      simp only [ite_true, show 1 < 4 by omega]
    | 2, _ =>
      simp only [applyMemWrite, applyByteAt, BitVec.ofNat_eq_ofNat]
      repeat rw [ite_eq_right (by exact hne 2 _ (by omega) (by omega) (by omega))]
      simp only [ite_true, show 2 < 4 by omega]
    | 3, _ =>
      simp only [applyMemWrite, applyByteAt, BitVec.ofNat_eq_ofNat]
      repeat rw [ite_eq_right (by exact hne 3 _ (by omega) (by omega) (by omega))]
      simp only [ite_true, show 3 < 4 by omega]
    | 4, _ =>
      simp only [applyMemWrite, applyByteAt, BitVec.ofNat_eq_ofNat]
      repeat rw [ite_eq_right (by exact hne 4 _ (by omega) (by omega) (by omega))]
      simp only [ite_true, show ¬(4 < 4) by omega, ite_false, show 4 - 4 = 0 by omega, Nat.mul_zero, BitVec.ushiftRight_zero]
    | 5, _ =>
      simp only [applyMemWrite, applyByteAt, BitVec.ofNat_eq_ofNat]
      repeat rw [ite_eq_right (by exact hne 5 _ (by omega) (by omega) (by omega))]
      simp only [ite_true, show ¬(5 < 4) by omega, ite_false, show 5 - 4 = 1 by omega]
    | 6, _ =>
      simp only [applyMemWrite, applyByteAt, BitVec.ofNat_eq_ofNat]
      repeat rw [ite_eq_right (by exact hne 6 _ (by omega) (by omega) (by omega))]
      simp only [ite_true, show ¬(6 < 4) by omega, ite_false, show 6 - 4 = 2 by omega]
    | 7, _ =>
      simp only [applyMemWrite, applyByteAt, BitVec.ofNat_eq_ofNat]
      simp only [ite_true, show ¬(7 < 4) by omega, ite_false, show 7 - 4 = 3 by omega]


def byteOf (v : BitVec 64) (j : Nat) : BitVec 8 := (v >>> (8 * j)).setWidth 8

def HasBytes (a : A64.State) (L : Layout) (ra : Int) (n : Nat) (v : BitVec 64) : Prop :=
  v.toNat < 2 ^ (8 * n) ∧ ∀ j : Nat, j < n → a.mem (L.entrySp + BitVec.ofInt 64 ra + BitVec.ofNat 64 j) = some (byteOf v j)

theorem place_shift (p : BitVec 64) (ra : Int) (d j : Nat) :
    p + BitVec.ofInt 64 (ra + (d : Int)) + BitVec.ofNat 64 j = p + BitVec.ofInt 64 ra + BitVec.ofNat 64 (d + j) := by
  have h1 : BitVec.ofInt 64 (ra + (d : Int)) = BitVec.ofInt 64 ra + BitVec.ofNat 64 d := by
    rw [BitVec.ofInt_add]; congr 1
  rw [h1, BitVec.ofNat_add]
  simp only [BitVec.add_assoc]

theorem high_off {v : BitVec 64} {k i : Nat} (h : v.toNat < 2 ^ k) (hi : k ≤ i) : v.getLsbD i = false := by
  rw [BitVec.getLsbD, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hi))]

theorem byteOf_bit (v : BitVec 64) (j i : Nat) (hi : i < 8) : (byteOf v j).getLsbD i = v.getLsbD (8 * j + i) := by
  unfold byteOf
  simp [BitVec.getLsbD_ushiftRight, hi]

theorem byteOf_congr {v w : BitVec 64} {j k : Nat} (h : ∀ i, i < 8 → v.getLsbD (8 * j + i) = w.getLsbD (8 * k + i)) :
    byteOf v j = byteOf w k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [byteOf_bit _ _ _ hi, byteOf_bit _ _ _ hi, h i hi]

theorem zext_bit (k : Nat) (v : BitVec 64) (i : Nat) (hi : i < 64) : (zextBv k v).getLsbD i = (decide (i < k) && v.getLsbD i) := by
  unfold zextBv
  split
  · rw [decide_eq_true (by omega), Bool.true_and]
  · simp [BitVec.getLsbD_setWidth, hi]

theorem zext_small (k : Nat) (v : BitVec 64) : (zextBv k v).toNat < 2 ^ k := by
  unfold zextBv
  split
  · exact Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) (by omega))
  · rename_i h
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt _ (Nat.two_pow_pos k))

theorem HasBytes.part {a : A64.State} {L : Layout} {rw' : Int} {m d n : Nat} {v x : BitVec 64} (hm : m ≤ 8) (hd : d + n ≤ m)
    (h : ∀ j : Nat, j < m → a.mem (L.entrySp + BitVec.ofInt 64 rw' + BitVec.ofNat 64 j) = some (byteOf v j))
    (hx : x = zextBv (8 * n) (v >>> (8 * d))) : HasBytes a L (rw' + (d : Int)) n x := by
  subst hx
  refine ⟨zext_small _ _, fun j hj => ?_⟩
  rw [place_shift, h (d + j) (by omega)]
  refine congrArg some (byteOf_congr fun i hi => ?_)
  rw [zext_bit _ _ _ (by omega), decide_eq_true (by omega), Bool.true_and, BitVec.getLsbD_ushiftRight]
  congr 1; omega

theorem HasBytes.both {a : A64.State} {L : Layout} {ra : Int} {n : Nat} {x y : BitVec 64} (hn : 2 * n ≤ 8) (h1 : HasBytes a L ra n x)
    (h2 : HasBytes a L (ra + (n : Int)) n y) : HasBytes a L ra (2 * n) (x ||| (y <<< (8 * n))) := by
  constructor
  · rw [BitVec.toNat_or]
    apply Nat.or_lt_two_pow
    · exact Nat.lt_of_lt_of_le h1.1 (Nat.pow_le_pow_right (by decide) (by omega))
    · rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      refine Nat.lt_of_le_of_lt (Nat.mod_le _ _) ?_
      have := Nat.mul_lt_mul_of_pos_right h2.1 (Nat.two_pow_pos (8 * n))
      rw [← Nat.pow_add] at this
      rwa [show 8 * (2 * n) = 8 * n + 8 * n by omega]
  · intro j hj
    by_cases hc : j < n
    · rw [h1.2 j hc]
      refine congrArg some (byteOf_congr fun i hi => ?_)
      rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, decide_eq_true (show 8 * j + i < 8 * n by omega)]
      simp
    · have := h2.2 (j - n) (by omega)
      rw [place_shift, show n + (j - n) = j by omega] at this
      rw [this]
      refine congrArg some (byteOf_congr fun i hi => ?_)
      rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, high_off h1.1 (by omega), decide_eq_true (show 8 * j + i < 64 by omega),
        decide_eq_false (show ¬8 * j + i < 8 * n by omega)]
      simp only [Bool.false_or, Bool.not_false, Bool.true_and]
      congr 1; omega

theorem eval_partE (ρ : SymEnv) (d : Nat) (mw : A64.MemWidth) (v : SymExpr) (hd : d < 8) :
    evalSymExpr ρ (partE d mw v) = zextBv (8 * mw.bytes) (evalSymExpr ρ v >>> (8 * d)) := by
  unfold partE
  rw [eval_simpConst]
  split
  · rename_i h
    subst h
    simp [evalSymExpr, evalSymUn, A64.State.maskWidth]
  · have : (8 * d) % 18446744073709551616 % 64 = 8 * d := by omega
    simp [evalSymExpr, evalSymUn, evalSymBin, A64.State.maskWidth, this]

theorem bothE_some {k : Nat} {o1 o2 : Option SymExpr} {e : SymExpr} (h : bothE k o1 o2 = some e) :
    ∃ x y, o1 = some x ∧ o2 = some y ∧ e = simpConst (.bin .or .x x (.bin .lsl .x y (.const (BitVec.ofNat 64 k)))) := by
  unfold bothE at h
  split at h
  · cases h; exact ⟨_, _, rfl, rfl, rfl⟩
  · cases h

theorem eval_bothE (ρ : SymEnv) (k : Nat) (hk : k < 64) (x y : SymExpr) :
    evalSymExpr ρ (simpConst (.bin .or .x x (.bin .lsl .x y (.const (BitVec.ofNat 64 k))))) =
      (evalSymExpr ρ x ||| (evalSymExpr ρ y <<< k)) := by
  rw [eval_simpConst]
  have : k % 18446744073709551616 % 64 = k := by omega
  simp [evalSymExpr, evalSymBin, A64.State.maskWidth, this]

theorem place_at (p : BitVec 64) (ra : Int) (j : Nat) :
    p + BitVec.ofInt 64 ra + BitVec.ofNat 64 j = p + BitVec.ofInt 64 (ra + (j : Int)) := by
  have h := place_shift p ra j 0
  rwa [Nat.add_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, eq_comm] at h

def Clear (L : Layout) (ra : Int) (n : Nat) : Prop :=
  ra + (n : Int) ≤ -16 ∧ ∀ p : Int, ra ≤ p → p < ra + (n : Int) → L.localsSpan.contains (L.entrySp + BitVec.ofInt 64 p) 1 = true

theorem Clear.sub {L : Layout} {ra rb : Int} {n m : Nat} (h : Clear L ra n) (h1 : ra ≤ rb) (h2 : rb + (m : Int) ≤ ra + (n : Int)) :
    Clear L rb m :=
  ⟨by have := h.1; omega, fun p h3 h4 => h.2 p (by omega) (by omega)⟩

theorem Clear.of {L : Layout} {ra : Int} {n : Nat} (h1 : ra + (n : Int) ≤ -16)
    (h : L.localsSpan.contains (L.entrySp + BitVec.ofInt 64 ra) n = true) : Clear L ra n := by
  refine ⟨h1, fun p h3 h4 => ?_⟩
  have := Span.contains_byte (j := (p - ra).toNat) h (by omega)
  rwa [place_at, show ra + ((p - ra).toNat : Int) = p by omega] at this

structure OneWrite.Done (w : OneWrite) (L : Layout) (ρ : SymEnv) (lo : Int) (a : A64.State) (rest : A64.MemWidth → Int → Option SymExpr) : Prop where
  size : w.size ≤ 8
  mine : ∀ j : Nat, j < w.size → a.mem (L.entrySp + BitVec.ofInt 64 w.start + BitVec.ofNat 64 j) = some (byteOf (evalSymExpr ρ w.val) j)
  other : ∀ (mw : A64.MemWidth) (ra : Int) (e : SymExpr), lo ≤ ra → Clear L ra mw.bytes → w.apart mw ra = true → rest mw ra = some e →
    HasBytes a L ra mw.bytes (evalSymExpr ρ e)

section
variable {w : OneWrite} {L : Layout} {ρ : SymEnv} {lo : Int} {a : A64.State} {rest : A64.MemWidth → Int → Option SymExpr}

theorem OneWrite.Done.cover (H : w.Done L ρ lo a rest) {mw : A64.MemWidth} {ra : Int} (h : w.covers mw ra = true) :
    HasBytes a L ra mw.bytes (evalSymExpr ρ (partE (ra - w.start).toNat mw w.val)) := by
  unfold OneWrite.covers at h
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  have hs := H.size
  have hp : 0 < mw.bytes := by cases mw <;> decide
  have he : ra = w.start + ((ra - w.start).toNat : Int) := by omega
  have := HasBytes.part (n := mw.bytes) (d := (ra - w.start).toNat) hs (by omega) H.mine (eval_partE ρ _ mw w.val (by omega))
  rwa [← he] at this

theorem loadB_ok (H : w.Done L ρ lo a rest) {ra : Int} {e : SymExpr} (h1 : lo ≤ ra) (h2 : Clear L ra 1) (h : loadB w rest ra = some e) :
    HasBytes a L ra 1 (evalSymExpr ρ e) := by
  unfold loadB at h
  split at h
  · rename_i hc; cases h; exact H.cover hc
  · split at h
    · rename_i hc; exact H.other .b ra e h1 h2 hc h
    · cases h

theorem loadH_ok (H : w.Done L ρ lo a rest) {ra : Int} {e : SymExpr} (h1 : lo ≤ ra) (h2 : Clear L ra 2) (h : loadH w rest ra = some e) :
    HasBytes a L ra 2 (evalSymExpr ρ e) := by
  unfold loadH at h
  split at h
  · rename_i hc; cases h; exact H.cover hc
  · split at h
    · rename_i hc; exact H.other .h ra e h1 h2 hc h
    · obtain ⟨x, y, hx, hy, rfl⟩ := bothE_some h
      rw [eval_bothE ρ 8 (by decide)]
      exact HasBytes.both (n := 1) (by decide) (loadB_ok H h1 (h2.sub (by omega) (by omega)) hx)
        (loadB_ok H (by omega) (h2.sub (by omega) (by omega)) hy)

theorem loadW_ok (H : w.Done L ρ lo a rest) {ra : Int} {e : SymExpr} (h1 : lo ≤ ra) (h2 : Clear L ra 4) (h : loadW w rest ra = some e) :
    HasBytes a L ra 4 (evalSymExpr ρ e) := by
  unfold loadW at h
  split at h
  · rename_i hc; cases h; exact H.cover hc
  · split at h
    · rename_i hc; exact H.other .w ra e h1 h2 hc h
    · obtain ⟨x, y, hx, hy, rfl⟩ := bothE_some h
      rw [eval_bothE ρ 16 (by decide)]
      exact HasBytes.both (n := 2) (by decide) (loadH_ok H h1 (h2.sub (by omega) (by omega)) hx)
        (loadH_ok H (by omega) (h2.sub (by omega) (by omega)) hy)

theorem loadX_ok (H : w.Done L ρ lo a rest) {ra : Int} {e : SymExpr} (h1 : lo ≤ ra) (h2 : Clear L ra 8) (h : loadX w rest ra = some e) :
    HasBytes a L ra 8 (evalSymExpr ρ e) := by
  unfold loadX at h
  split at h
  · rename_i hc; cases h; exact H.cover hc
  · split at h
    · rename_i hc; exact H.other .x ra e h1 h2 hc h
    · obtain ⟨x, y, hx, hy, rfl⟩ := bothE_some h
      rw [eval_bothE ρ 32 (by decide)]
      exact HasBytes.both (n := 4) (by decide) (loadW_ok H h1 (h2.sub (by omega) (by omega)) hx)
        (loadW_ok H (by omega) (h2.sub (by omega) (by omega)) hy)

end

section
variable {w : OneWrite} {rest : A64.MemWidth → Int → Option SymExpr} {P : SymExpr → Prop}
  (h1 : ∀ d mw, P (partE d mw w.val)) (h2 : ∀ mw ra e, rest mw ra = some e → P e)
  (h3 : ∀ k x y, P x → P y → P (simpConst (.bin .or .x x (.bin .lsl .x y (.const (BitVec.ofNat 64 k))))))
include h1 h2

theorem loadB_all {ra : Int} {e : SymExpr} (h : loadB w rest ra = some e) : P e := by
  unfold loadB at h
  split at h
  · cases h; exact h1 _ _
  · split at h
    · exact h2 _ _ _ h
    · cases h

include h3

theorem loadH_all {ra : Int} {e : SymExpr} (h : loadH w rest ra = some e) : P e := by
  unfold loadH at h
  split at h
  · cases h; exact h1 _ _
  · split at h
    · exact h2 _ _ _ h
    · obtain ⟨x, y, hx, hy, rfl⟩ := bothE_some h
      exact h3 _ _ _ (loadB_all h1 h2 hx) (loadB_all h1 h2 hy)

theorem loadW_all {ra : Int} {e : SymExpr} (h : loadW w rest ra = some e) : P e := by
  unfold loadW at h
  split at h
  · cases h; exact h1 _ _
  · split at h
    · exact h2 _ _ _ h
    · obtain ⟨x, y, hx, hy, rfl⟩ := bothE_some h
      exact h3 _ _ _ (loadH_all h1 h2 h3 hx) (loadH_all h1 h2 h3 hy)

theorem loadX_all {ra : Int} {e : SymExpr} (h : loadX w rest ra = some e) : P e := by
  unfold loadX at h
  split at h
  · cases h; exact h1 _ _
  · split at h
    · exact h2 _ _ _ h
    · obtain ⟨x, y, hx, hy, rfl⟩ := bothE_some h
      exact h3 _ _ _ (loadW_all h1 h2 h3 hx) (loadW_all h1 h2 h3 hy)

end

theorem loadParts_all {fm : FrameMode} {spVarId fpVarId : Nat} {P : SymExpr → Prop}
    (h3 : ∀ k x y, P x → P y → P (simpConst (.bin .or .x x (.bin .lsl .x y (.const (BitVec.ofNat 64 k)))))) :
    ∀ {ws : List SymWrite} {mw : A64.MemWidth} {ra : Int} {e : SymExpr}, (∀ w ∈ ws, ∀ d mw, P (partE d mw w.val)) →
      loadParts fm spVarId fpVarId ws mw ra = some e → P e
  | [], _, _, _, _, h => by unfold loadParts at h; cases h
  | w :: ws, mw, ra, e, hw, h => by
    have ih := fun mw ra e => loadParts_all (fm := fm) (spVarId := spVarId) (fpVarId := fpVarId) h3 (ws := ws) (mw := mw) (ra := ra) (e := e) fun x hx => hw x (List.mem_cons_of_mem _ hx)
    have h1 := hw w List.mem_cons_self
    unfold loadParts at h
    split at h
    · exact ih _ _ _ h
    · split at h
      · cases h
      · cases mw with
        | b => exact loadB_all (w := ⟨_, _, w.val⟩) h1 ih h
        | h => exact loadH_all (w := ⟨_, _, w.val⟩) h1 ih h3 h
        | w => exact loadW_all (w := ⟨_, _, w.val⟩) h1 ih h3 h
        | x => exact loadX_all (w := ⟨_, _, w.val⟩) h1 ih h3 h

def PartsRel (fm : FrameMode) (L : Layout) (spVarId fpVarId : Nat) (ρ : SymEnv) (ws : List SymWrite) (a : A64.State) : Prop :=
  ∀ (mw : A64.MemWidth) (ra : Int) (e : SymExpr), -((16 + L.frameMode.locals : Nat) : Int) ≤ ra → Clear L ra mw.bytes →
    loadParts fm spVarId fpVarId ws mw ra = some e → HasBytes a L ra mw.bytes (evalSymExpr ρ e)

theorem PartsRel.cons {fm : FrameMode} {L : Layout} {spVarId fpVarId : Nat} {ρ : SymEnv} {ws : List SymWrite} {w : SymWrite} {a : A64.State}
    {rw' : Int} (hs : w.space = .frame) (hr : frameAddrRel fm spVarId fpVarId w.addr = some rw')
    (H : OneWrite.Done ⟨rw', w.mw.bytes, w.val⟩ L ρ (-((16 + L.frameMode.locals : Nat) : Int)) a (loadParts fm spVarId fpVarId ws)) :
    PartsRel fm L spVarId fpVarId ρ (w :: ws) a := by
  intro mw ra e h1 h2 h
  unfold loadParts at h
  rw [hs] at h
  simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, hr] at h
  cases mw with
  | b => exact loadB_ok H h1 h2 h
  | h => exact loadH_ok H h1 h2 h
  | w => exact loadW_ok H h1 h2 h
  | x => exact loadX_ok H h1 h2 h

theorem PartsRel.skip {fm : FrameMode} {L : Layout} {spVarId fpVarId : Nat} {ρ : SymEnv} {ws : List SymWrite} {w : SymWrite} {a' : A64.State}
    (hs : w.space = .irMem) (H : PartsRel fm L spVarId fpVarId ρ ws a') : PartsRel fm L spVarId fpVarId ρ (w :: ws) a' := by
  intro mw ra e h1 h2 h
  unfold loadParts at h
  rw [hs] at h
  exact H mw ra e h1 h2 h

end A64Leaf
