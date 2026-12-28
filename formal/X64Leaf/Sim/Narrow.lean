import X64Leaf.Sym.Narrow
import X64Leaf.Sim.ShiftValue

set_option autoImplicit false

namespace X64Leaf.Narrow

open A64Leaf (SymExpr SymCond SymBin SymUn SymEnv evalSymExpr evalSymCond evalSymBin evalSymUn CanonIntsOk zextBv sextBv readMemFromFn)

theorem lt_mono {n i j : Nat} (h : n < 2 ^ i) (hij : i ≤ j) : n < 2 ^ j :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hij)

theorem lt_min {n i j : Nat} (h1 : n < 2 ^ i) (h2 : n < 2 ^ j) : n < 2 ^ (min i j) := by
  rcases Nat.le_total i j with h | h
  · rwa [Nat.min_eq_left h]
  · rwa [Nat.min_eq_right h]

theorem zextBv_lt (k : Nat) (v : BitVec 64) : (zextBv k v).toNat < 2 ^ k := by
  unfold zextBv
  split
  · exact lt_mono v.isLt (by omega)
  · rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt _ (Nat.two_pow_pos k))

theorem zextBv_le (k : Nat) (v : BitVec 64) : (zextBv k v).toNat ≤ v.toNat := by
  unfold zextBv
  split
  · exact Nat.le_refl _
  · rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
    exact Nat.le_trans (Nat.mod_le _ _) (Nat.mod_le _ _)

theorem mask_le (wd : A64.Width) (v : BitVec 64) : (A64.State.maskWidth wd v).toNat ≤ v.toNat := by
  cases wd
  · exact zextBv_le 32 v
  · exact Nat.le_refl _

theorem mask_lt (wd : A64.Width) (v : BitVec 64) : (A64.State.maskWidth wd v).toNat < 2 ^ armBits wd := by
  cases wd
  · exact zextBv_lt 32 v
  · exact v.isLt

theorem low_lt (v : BitVec 32) : (v.setWidth 64).toNat < 2 ^ 32 := by
  rw [BitVec.toNat_setWidth]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) v.isLt

theorem varBits_ok (id : Nat) (x : BitVec 64) :
    ∀ ci : Ints, (∀ p ∈ ci, p.1 = id → p.2.1 = false → x.toNat < 2 ^ p.2.2) → x.toNat < 2 ^ varBits id ci
  | [], _ => x.isLt
  | p :: ps, h => by
    unfold varBits
    split
    · rename_i hp
      exact h p (List.mem_cons_self ..) hp.1 hp.2.1
    · exact varBits_ok id x ps (fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem getD_lt {k n : Nat} (hk : k ≤ n) (o : Option (BitVec k)) :
    ((o.map (fun v => v.setWidth 64)).getD 0#64).toNat < 2 ^ n := by
  cases o
  · exact Nat.two_pow_pos n
  · rename_i v
    change (v.setWidth 64).toNat < _
    rw [BitVec.toNat_setWidth]
    exact lt_mono (Nat.lt_of_le_of_lt (Nat.mod_le _ _) v.isLt) hk

theorem load_lt (mem : BitVec 64 → Option (BitVec 8)) (mw : A64.MemWidth) (wd : A64.Width) (a : BitVec 64) :
    ((readMemFromFn mem mw false wd a).getD 0#64).toNat < 2 ^ loadBits mw := by
  cases mw
  · exact getD_lt (k := 8) (Nat.le_refl _) _
  · exact getD_lt (k := 16) (Nat.le_refl _) _
  · exact getD_lt (k := 32) (Nat.le_refl _) _
  · exact BitVec.isLt _

theorem word_lt (op : SymBin) (h1 : op ≠ .smulh) (h2 : op ≠ .umulh) (x y : BitVec 64) :
    (evalSymBin op .w x y).toNat < 2 ^ 32 := by
  cases op <;> first | exact absurd rfl h1 | exact absurd rfl h2 | skip
  all_goals simp only [evalSymBin]
  all_goals first
    | exact mask_lt .w _
    | exact low_lt _
    | (split <;> first | exact mask_lt .w _ | exact low_lt _ | decide)

theorem bits_ok {ρ : SymEnv} {ci : Ints} (hci : CanonIntsOk ρ ci) (e : SymExpr) :
    (evalSymExpr ρ e).toNat < 2 ^ bits ci e := by
  match e with
  | .const v => exact lt_min v.isLt Nat.lt_log2_self
  | .var id =>
    refine varBits_ok id _ ci fun p hp h1 h2 => ?_
    have := hci p hp
    rw [h2] at this
    simp only [Bool.false_eq_true, ite_false, h1] at this
    change (ρ.vars id).toNat < _
    rw [← this]
    exact zextBv_lt _ _
  | .un (.zext k) wd a =>
    have ih := bits_ok hci a
    change (A64.State.maskWidth wd (zextBv k (evalSymExpr ρ a))).toNat < 2 ^ (min k (bits ci a))
    refine Nat.lt_of_le_of_lt (mask_le _ _) (lt_min (zextBv_lt _ _) (Nat.lt_of_le_of_lt (zextBv_le _ _) ih))
  | .un (.sext k) wd a => exact BitVec.isLt _
  | .un .not wd a | .un .neg wd a | .un .rev16 wd a | .un .rev32 wd a | .un .rev64 wd a | .un .rbit wd a
  | .un .clz wd a | .un .ones wd a => exact BitVec.isLt _
  | .bin op wd a b =>
    have iha := bits_ok hci a
    have ihb := bits_ok hci b
    cases op with
    | and =>
      change (A64.State.maskWidth wd (A64.State.maskWidth wd _ &&& A64.State.maskWidth wd _)).toNat < 2 ^ (min _ _)
      refine Nat.lt_of_le_of_lt (mask_le _ _) ?_
      rw [BitVec.toNat_and]
      exact lt_min (Nat.lt_of_le_of_lt (Nat.le_trans Nat.and_le_left (mask_le _ _)) iha)
        (Nat.lt_of_le_of_lt (Nat.le_trans Nat.and_le_right (mask_le _ _)) ihb)
    | or =>
      change (A64.State.maskWidth wd (A64.State.maskWidth wd _ ||| A64.State.maskWidth wd _)).toNat < 2 ^ (min _ _)
      refine lt_min (mask_lt _ _) (Nat.lt_of_le_of_lt (mask_le _ _) ?_)
      rw [BitVec.toNat_or]
      exact Nat.or_lt_two_pow (Nat.lt_of_le_of_lt (mask_le _ _) (lt_mono iha (Nat.le_max_left _ _)))
        (Nat.lt_of_le_of_lt (mask_le _ _) (lt_mono ihb (Nat.le_max_right _ _)))
    | xor =>
      change (A64.State.maskWidth wd (A64.State.maskWidth wd _ ^^^ A64.State.maskWidth wd _)).toNat < 2 ^ (min _ _)
      refine lt_min (mask_lt _ _) (Nat.lt_of_le_of_lt (mask_le _ _) ?_)
      rw [BitVec.toNat_xor]
      exact Nat.xor_lt_two_pow (Nat.lt_of_le_of_lt (mask_le _ _) (lt_mono iha (Nat.le_max_left _ _)))
        (Nat.lt_of_le_of_lt (mask_le _ _) (lt_mono ihb (Nat.le_max_right _ _)))
    | lsr =>
      cases wd with
      | w => exact word_lt .lsr (by decide) (by decide) _ _
      | x =>
        change ((evalSymExpr ρ a) >>> ((evalSymExpr ρ b).toNat % 64)).toNat < 2 ^ bits ci a
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) iha
    | smulh | umulh => exact BitVec.isLt _
    | add | sub | mul | udiv | sdiv | umod | smod | lsl | asr | ror =>
      cases wd with
      | w => exact word_lt _ (by decide) (by decide) _ _
      | x => exact BitVec.isLt _
  | .load mid mw s wd a =>
    cases s with
    | false => exact load_lt _ _ _ _
    | true => exact BitVec.isLt _
  | .ite c t f =>
    have iht := bits_ok hci t
    have ihf := bits_ok hci f
    simp only [evalSymExpr, bits]
    split
    · exact lt_mono iht (Nat.le_max_left _ _)
    · exact lt_mono ihf (Nat.le_max_right _ _)
  | .extr wd a b l => exact BitVec.isLt _
termination_by e

def Same (x y : BitVec 64) : Prop := x.setWidth 32 = y.setWidth 32

theorem Same.mask (x : BitVec 64) : Same (A64.State.maskWidth .w x) x := Sim.ShiftSim.mask_low x

theorem Same.maskEq {x y : BitVec 64} (h : Same x y) : A64.State.maskWidth .w x = A64.State.maskWidth .w y :=
  congrArg (BitVec.setWidth 64) h

theorem Same.of_mask {x y : BitVec 64} (h : A64.State.maskWidth .w x = A64.State.maskWidth .w y) : Same x y := by
  have := congrArg (BitVec.setWidth 32) h
  exact (Same.mask x).symm.trans (this.trans (Same.mask y))

theorem word_congr {op : SymBin} (h1 : op ≠ .smulh) (h2 : op ≠ .umulh) {x x' y y' : BitVec 64}
    (hx : Same x x') (hy : Same y y') : evalSymBin op .w x y = evalSymBin op .w x' y' := by
  cases op <;> first | exact absurd rfl h1 | exact absurd rfl h2 | skip
  all_goals simp only [evalSymBin, hx.maskEq, hy.maskEq]

theorem low_op {op : SymBin} (h : low op = true) (wd : A64.Width) (x y : BitVec 64) :
    Same (evalSymBin op wd x y) (evalSymBin op .w x y) := by
  cases wd with
  | w => rfl
  | x =>
    unfold Same
    cases op <;> first | cases h | skip
    all_goals
      simp only [evalSymBin, A64.State.maskWidth]
      apply BitVec.eq_of_toNat_eq
    · simp only [BitVec.toNat_setWidth, BitVec.toNat_add]; omega
    · simp only [BitVec.toNat_setWidth, BitVec.toNat_sub]; omega
    · simp only [BitVec.toNat_setWidth, BitVec.toNat_mul]
      have e1 : ∀ z : Nat, z % 2 ^ 32 % 2 ^ 64 = z % 2 ^ 32 := fun z => Nat.mod_eq_of_lt (by omega)
      have e2 : ∀ z : Nat, z % 2 ^ 64 % 2 ^ 32 = z % 2 ^ 32 := fun z => Nat.mod_mod_of_dvd _ (by decide)
      simp only [e1, e2, Nat.mod_mod]
      exact Nat.mul_mod _ _ _
    all_goals
      congr 1
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor]
      grind

theorem low_shl {k : Nat} (hk : k < 32) (wd : A64.Width) (x y : BitVec 64) (hy : y.toNat = k) :
    Same (evalSymBin .lsl wd x y) (evalSymBin .lsl .w x y) := by
  cases wd with
  | w => rfl
  | x =>
    unfold Same
    simp only [evalSymBin, A64.State.maskWidth, Sim.ShiftSim.mod_w, hy]
    rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega : k < 64)]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft]
    grind

theorem low_ext {k : Nat} (hk : 32 ≤ k) (wd : A64.Width) (s : Bool) (x : BitVec 64) :
    Same (A64.State.maskWidth wd (if s then sextBv k x else zextBv k x)) x := by
  have h : Same (if s then sextBv k x else zextBv k x) x := by
    unfold Same
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    cases s <;> simp only [zextBv, sextBv, Bool.false_eq_true, ite_false, ite_true] <;> split <;>
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend] <;> grind
  cases wd
  · exact (Same.mask _).trans h
  · exact h

theorem low_un (op : SymUn) (h : op = .not ∨ op = .neg) (wd : A64.Width) {x y : BitVec 64} (hx : Same x y) :
    Same (evalSymUn op wd x) (evalSymUn op .w y) := by
  have h1 : Same (evalSymUn op wd x) (evalSymUn op .w x) := by
    cases wd
    · rfl
    · rcases h with rfl | rfl <;> exact (Same.mask _).symm
  refine h1.trans ?_
  unfold Same at hx
  rcases h with rfl | rfl
  · refine congrArg _ (Same.maskEq ?_)
    unfold Same
    rw [BitVec.setWidth_not (by decide), BitVec.setWidth_not (by decide), hx]
  · refine congrArg _ (Same.maskEq ?_)
    have := congrArg BitVec.toNat hx
    simp only [BitVec.toNat_setWidth] at this
    unfold Same
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_sub]
    omega

theorem lowE_ok (ρ : SymEnv) (e : SymExpr) : Same (evalSymExpr ρ (lowE e)) (evalSymExpr ρ e) := by
  match e with
  | .const v => exact Same.mask v
  | .var id => rfl
  | .bin op wd a b =>
    have iha := lowE_ok ρ a
    have ihb := lowE_ok ρ b
    unfold lowE
    split
    · rename_i h
      have h1 : op ≠ .smulh := fun h1 => by subst h1; cases h
      have h2 : op ≠ .umulh := fun h2 => by subst h2; cases h
      exact (congrArg _ (word_congr h1 h2 iha ihb)).trans (low_op h wd _ _).symm
    · split
      · rename_i k
        split
        · rename_i hk
          exact (congrArg _ (word_congr (op := .lsl) (by decide) (by decide) iha rfl)).trans (low_shl hk wd _ _ rfl).symm
        · rfl
      · rfl
  | .un op wd a =>
    have iha := lowE_ok ρ a
    unfold lowE
    cases op with
    | zext k =>
      dsimp only
      split
      · rename_i hk; exact iha.trans (low_ext hk wd false _).symm
      · rfl
    | sext k =>
      dsimp only
      split
      · rename_i hk; exact iha.trans (low_ext hk wd true _).symm
      · rfl
    | not => exact (low_un .not (.inl rfl) wd (Eq.symm iha)).symm
    | neg => exact (low_un .neg (.inr rfl) wd (Eq.symm iha)).symm
    | rev16 | rev32 | rev64 | rbit | clz | ones => rfl
  | .extr _ _ _ _ => rfl
  | .ite _ _ _ => rfl
  | .load _ _ _ _ _ => rfl
termination_by e

theorem shift_count {op : SymBin} (h : shifts op = true) (x : BitVec 64) {y y' : BitVec 64}
    (hy : y.toNat % 32 = y'.toNat % 32) : evalSymBin op .w x y = evalSymBin op .w x y' := by
  cases op <;> first | cases h | skip
  all_goals simp only [evalSymBin, A64.State.maskWidth, Sim.ShiftSim.mod_w, hy]

theorem and_31 (wd : A64.Width) (x : BitVec 64) : (evalSymBin .and wd x 31#64).toNat % 32 = x.toNat % 32 := by
  have h : ∀ z : BitVec 64, (z &&& 31#64).toNat % 32 = z.toNat % 32 := fun z => by
    rw [BitVec.toNat_and]
    change (z.toNat &&& (2 ^ 5 - 1)) % 32 = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  cases wd with
  | w =>
    change (A64.State.maskWidth .w (A64.State.maskWidth .w x &&& 31#64)).toNat % 32 = _
    simp only [A64.State.maskWidth, Sim.ShiftSim.mod_w]
    rw [h, Sim.ShiftSim.mod_w]
  | x => exact h x

theorem countE_ok (ρ : SymEnv) (b : SymExpr) :
    (evalSymExpr ρ (countE b)).toNat % 32 = (evalSymExpr ρ b).toNat % 32 := by
  unfold countE
  split
  · rename_i wd n c
    split
    · rename_i hc
      subst hc
      exact (and_31 wd _).symm
    · rfl
  · rfl

theorem wordE_ok (ρ : SymEnv) (op : SymBin) (a b : SymExpr) :
    evalSymExpr ρ (wordE op a b) = evalSymBin op .w (evalSymExpr ρ a) (evalSymExpr ρ b) := by
  unfold wordE
  split
  · rfl
  · rfl
  · rename_i h1 h2
    have h1' : op ≠ .smulh := fun h => h1 h
    have h2' : op ≠ .umulh := fun h => h2 h
    split
    · rename_i hs
      refine (word_congr h1' h2' (lowE_ok ρ a) (lowE_ok ρ (countE b))).trans ?_
      exact shift_count hs _ (countE_ok ρ b)
    · exact word_congr h1' h2' (lowE_ok ρ a) (lowE_ok ρ b)

theorem of_lt {x : BitVec 64} (h : x.toNat < 2 ^ 32) : ∃ y : BitVec 32, x = y.setWidth 64 :=
  ⟨x.setWidth 32, by apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; omega⟩

theorem and_word {x y : BitVec 64} (h : x.toNat < 2 ^ 32 ∨ y.toNat < 2 ^ 32) :
    evalSymBin .and .w x y = evalSymBin .and .x x y := by
  simp only [evalSymBin, A64.State.maskWidth]
  rcases h with h | h <;> obtain ⟨z, rfl⟩ := of_lt h <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and] <;> grind

theorem or_word {x y : BitVec 64} (h1 : x.toNat < 2 ^ 32) (h2 : y.toNat < 2 ^ 32) :
    evalSymBin .or .w x y = evalSymBin .or .x x y := by
  simp only [evalSymBin, A64.State.maskWidth]
  obtain ⟨z, rfl⟩ := of_lt h1
  obtain ⟨u, rfl⟩ := of_lt h2
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or]; grind

theorem xor_word {x y : BitVec 64} (h1 : x.toNat < 2 ^ 32) (h2 : y.toNat < 2 ^ 32) :
    evalSymBin .xor .w x y = evalSymBin .xor .x x y := by
  simp only [evalSymBin, A64.State.maskWidth]
  obtain ⟨z, rfl⟩ := of_lt h1
  obtain ⟨u, rfl⟩ := of_lt h2
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_xor]; grind

theorem sext_word (op : SymBin) (hop : op = .and ∨ op = .or ∨ op = .xor) (x y : BitVec 32) :
    sextBv 32 (evalSymBin op .w (x.signExtend 64) (y.signExtend 64)) =
      evalSymBin op .x (x.signExtend 64) (y.signExtend 64) := by
  simp only [sextBv, show ¬ 32 ≥ 64 by decide, ite_false]
  rcases hop with rfl | rfl | rfl <;> simp only [evalSymBin, A64.State.maskWidth] <;>
    apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_xor, BitVec.msb_eq_getLsbD_last] <;>
    grind

theorem lsr_word {x y : BitVec 64} (h1 : x.toNat < 2 ^ 32) (h2 : y.toNat < 32) :
    evalSymBin .lsr .w x y = evalSymBin .lsr .x x y := by
  simp only [evalSymBin, A64.State.maskWidth, Sim.ShiftSim.mod_w]
  rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (by omega : y.toNat < 64)]
  obtain ⟨z, rfl⟩ := of_lt h1
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]; grind

theorem asr_word (x : BitVec 32) {y : BitVec 64} (h : y.toNat < 32) :
    sextBv 32 (evalSymBin .asr .w (x.signExtend 64) y) = evalSymBin .asr .x (x.signExtend 64) y := by
  simp only [sextBv, show ¬ 32 ≥ 64 by decide, ite_false, evalSymBin, A64.State.maskWidth, Sim.ShiftSim.mod_w]
  rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega : y.toNat < 64)]
  generalize y.toNat = n at h ⊢
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, BitVec.getLsbD_sshiftRight,
    BitVec.msb_eq_getLsbD_last]
  grind

theorem small_ok {ρ : SymEnv} {b : SymExpr} (h : small b = true) : (evalSymExpr ρ b).toNat < 32 := by
  unfold small at h
  split at h
  · exact of_decide_eq_true h
  · rename_i wd n c
    have hc := of_decide_eq_true h
    change (A64.State.maskWidth wd (A64.State.maskWidth wd _ &&& A64.State.maskWidth wd c)).toNat < 32
    refine Nat.lt_of_le_of_lt (Nat.le_trans (mask_le _ _) ?_) hc
    rw [BitVec.toNat_and]
    exact Nat.le_trans Nat.and_le_right (mask_le _ _)
  · cases h

theorem signed_ok {ρ : SymEnv} {ci : Ints} (hci : CanonIntsOk ρ ci) {e : SymExpr} (h : signed ci e = true) :
    ∃ x : BitVec 32, evalSymExpr ρ e = x.signExtend 64 :=
  ⟨(evalSymExpr ρ e).setWidth 32, (Sim.ShiftSim.canon_sound hci true e h).symm⟩

theorem zext_id {k : Nat} {x : BitVec 64} (h : x.toNat < 2 ^ k) : zextBv k x = x := by
  unfold zextBv
  split
  · rfl
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt x.isLt]

theorem sext_id {k n : Nat} {x : BitVec 64} (h : x.toNat < 2 ^ n) (hn : n < k) : sextBv k x = x := by
  unfold sextBv
  split
  · rfl
  · have h1 : x.toNat < 2 ^ (k - 1) := lt_mono h (by omega)
    have hm : (x.setWidth k).msb = false := by
      rw [BitVec.msb_eq_decide, decide_eq_false_iff_not, BitVec.toNat_setWidth]
      have := Nat.mod_le x.toNat (2 ^ k)
      omega
    rw [BitVec.signExtend_eq_setWidth_of_msb_false hm]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (lt_mono h (by omega)), Nat.mod_eq_of_lt x.isLt]

theorem ext_same {k : Nat} (hk : k ≤ 32) {x y : BitVec 64} (h : Same x y) :
    zextBv k x = zextBv k y ∧ sextBv k x = sextBv k y := by
  have h1 : x.setWidth k = y.setWidth k := by
    have := congrArg (BitVec.setWidth k) h
    rwa [BitVec.setWidth_setWidth_of_le _ hk, BitVec.setWidth_setWidth_of_le _ hk] at this
  have hk' : ¬ k ≥ 64 := by omega
  constructor
  · simp only [zextBv, hk', ite_false, h1]
  · simp only [sextBv, hk', ite_false, h1]

theorem sext_wordE {ρ : SymEnv} {ci : Ints} (hci : CanonIntsOk ρ ci) (op : SymBin)
    (hop : op = .and ∨ op = .or ∨ op = .xor) {a b : SymExpr} (h : (signed ci a && signed ci b) = true) :
    evalSymExpr ρ (.un (.sext 32) .x (wordE op a b)) = evalSymExpr ρ (.bin op .x a b) := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨x, hx⟩ := signed_ok hci h.1
  obtain ⟨y, hy⟩ := signed_ok hci h.2
  change sextBv 32 (evalSymExpr ρ (wordE op a b)) = evalSymBin op .x (evalSymExpr ρ a) (evalSymExpr ρ b)
  rw [wordE_ok, hx, hy]
  exact sext_word op hop x y

theorem sar_wordE {ρ : SymEnv} {ci : Ints} (hci : CanonIntsOk ρ ci) {a b : SymExpr}
    (h : (signed ci a && small b) = true) :
    evalSymExpr ρ (.un (.sext 32) .x (wordE .asr a b)) = evalSymExpr ρ (.bin .asr .x a b) := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨x, hx⟩ := signed_ok hci h.1
  change sextBv 32 (evalSymExpr ρ (wordE .asr a b)) = evalSymBin .asr .x (evalSymExpr ρ a) (evalSymExpr ρ b)
  rw [wordE_ok, hx]
  exact asr_word x (small_ok h.2)

theorem maskLen_ok {e : SymExpr} {k : Nat} (h : maskLen e = some k) (ρ : SymEnv) :
    k ≤ 16 ∧ (evalSymExpr ρ e).toNat = 2 ^ k - 1 := by
  unfold maskLen at h
  split at h
  · split at h
    · rename_i hc; cases h; subst hc; exact ⟨by decide, rfl⟩
    · split at h
      · rename_i hc; cases h; subst hc; exact ⟨by decide, rfl⟩
      · cases h
  · cases h

theorem and_mask {k : Nat} (hk : k ≤ 16) (wd : A64.Width) {c : BitVec 64} (hc : c.toNat = 2 ^ k - 1)
    (x : BitVec 64) : evalSymBin .and wd x c = zextBv k x := by
  have hs : c.toNat < 2 ^ 32 := by
    rw [hc]
    exact Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos k) (by decide)) (Nat.pow_le_pow_right (by decide) (by omega))
  have hx : evalSymBin .and .x x c = zextBv k x := by
    simp only [evalSymBin, A64.State.maskWidth, zextBv, show ¬ k ≥ 64 by omega, ite_false]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, hc, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
    exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) x.isLt)).symm
  cases wd with
  | w => rw [and_word (.inr hs)]; exact hx
  | x => exact hx

theorem and_swap (wd : A64.Width) (x y : BitVec 64) : evalSymBin .and wd x y = evalSymBin .and wd y x :=
  congrArg (A64.State.maskWidth wd) (BitVec.and_comm _ _)

theorem eval_maskE (ρ : SymEnv) (e : SymExpr) : evalSymExpr ρ (maskE e) = evalSymExpr ρ e := by
  unfold maskE
  split
  · rename_i wd a b
    split
    · rename_i k h
      obtain ⟨hk, hc⟩ := maskLen_ok h ρ
      exact (and_mask hk wd hc _).symm
    · split
      · rename_i k h
        obtain ⟨hk, hc⟩ := maskLen_ok h ρ
        exact ((and_swap wd _ _).trans (and_mask hk wd hc _)).symm
      · rfl
  · rfl

theorem and_zero {k : Nat} {x y : BitVec 64} (hx : x.toNat < 2 ^ k) (hy : y.toNat % 2 ^ k = 0) : x &&& y = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change _ = 0
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hi : i < k
  · have h : (y.toNat % 2 ^ k).testBit i = false := by rw [hy, Nat.zero_testBit]
    rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and] at h
    rw [h, Bool.and_false]
  · rw [Nat.testBit_lt_two_pow (lt_mono hx (Nat.le_of_not_lt hi)), Bool.false_and]

theorem eval_dropE {ρ : SymEnv} {ci : Ints} (hci : CanonIntsOk ρ ci) (e : SymExpr) :
    evalSymExpr ρ (dropE ci e) = evalSymExpr ρ e := by
  unfold dropE
  split
  · split
    · rename_i h
      exact (and_zero (bits_ok hci _) h).symm
    · rfl
  · split
    · rename_i h
      subst h
      exact (BitVec.zero_or).symm
    · rfl
  · rfl

theorem eval_node {ρ : SymEnv} {ci : Ints} (hci : CanonIntsOk ρ ci) (e : SymExpr) :
    evalSymExpr ρ (node ci e) = evalSymExpr ρ e := by
  have hb : ∀ {a : SymExpr} {k : Nat}, bits ci a ≤ k → (evalSymExpr ρ a).toNat < 2 ^ k :=
    fun h => lt_mono (bits_ok hci _) h
  unfold node
  split
  · exact wordE_ok ρ _ _ _
  · split
    · split
      · rename_i h; exact (wordE_ok ρ _ _ _).trans (and_word (h.imp hb hb))
      · split
        · rename_i h; exact sext_wordE hci .and (.inl rfl) h
        · rfl
    · split
      · rename_i h; exact (wordE_ok ρ _ _ _).trans (or_word (hb h.1) (hb h.2))
      · split
        · rename_i h; exact sext_wordE hci .or (.inr (.inl rfl)) h
        · rfl
    · split
      · rename_i h; exact (wordE_ok ρ _ _ _).trans (xor_word (hb h.1) (hb h.2))
      · split
        · rename_i h; exact sext_wordE hci .xor (.inr (.inr rfl)) h
        · rfl
    · split
      · rename_i h; exact (wordE_ok ρ _ _ _).trans (lsr_word (hb h.1) (small_ok h.2))
      · rfl
    · split
      · rename_i h; exact sar_wordE hci h
      · rfl
    · rfl
  · split
    · rename_i h; exact (zext_id (hb h)).symm
    · split
      · rename_i h; exact (ext_same h (lowE_ok ρ _)).1
      · rfl
  · split
    · rename_i h; exact (sext_id (bits_ok hci _) h).symm
    · split
      · rename_i h; exact (ext_same h (lowE_ok ρ _)).2
      · rfl
  · rfl

theorem wide_x (e : SymExpr) : wide .x e = e := rfl

theorem wide_w (ρ : SymEnv) (e : SymExpr) :
    (evalSymExpr ρ (wide .w e)).setWidth 32 = (evalSymExpr ρ e).setWidth 32 := lowE_ok ρ e

mutual

theorem eval_narrowX {ρ : SymEnv} {ci : Ints} (hci : CanonIntsOk ρ ci) (e : SymExpr) :
    evalSymExpr ρ (narrowX ci e) = evalSymExpr ρ e := by
  match e with
  | .const v => simp only [narrowX]
  | .var id => simp only [narrowX]
  | .bin op wd a b =>
    have ha := eval_narrowX hci a
    have hb := eval_narrowX hci b
    simp only [narrowX, eval_node hci, eval_dropE hci, eval_maskE, evalSymExpr, ha, hb]
  | .un op wd a =>
    have ha := eval_narrowX hci a
    simp only [narrowX, eval_node hci, evalSymExpr, ha]
  | .extr wd a b lsb =>
    have ha := eval_narrowX hci a
    have hb := eval_narrowX hci b
    simp only [narrowX, evalSymExpr, ha, hb]
  | .ite c t f =>
    have hc := eval_narrowC hci c
    have ht := eval_narrowX hci t
    have hf := eval_narrowX hci f
    simp only [narrowX, evalSymExpr, hc, ht, hf]
  | .load mid mw s wd a =>
    have ha := eval_narrowX hci a
    simp only [narrowX, evalSymExpr, ha]
termination_by structural e

theorem eval_narrowC {ρ : SymEnv} {ci : Ints} (hci : CanonIntsOk ρ ci) (c : SymCond) :
    evalSymCond ρ (narrowC ci c) = evalSymCond ρ c := by
  match c with
  | .tt => simp only [narrowC]
  | .ff => simp only [narrowC]
  | .cmp op wd a b =>
    have ha := eval_narrowX hci a
    have hb := eval_narrowX hci b
    simp only [narrowC, evalSymCond, ha, hb]
  | .addOv wd a b =>
    have ha := eval_narrowX hci a
    have hb := eval_narrowX hci b
    cases wd <;> simp only [narrowC, evalSymCond, A64Leaf.evalAddOv, wide_x, wide_w, ha, hb]
  | .subOv wd a b =>
    have ha := eval_narrowX hci a
    have hb := eval_narrowX hci b
    cases wd <;> simp only [narrowC, evalSymCond, A64Leaf.evalSubOv, wide_x, wide_w, ha, hb]
  | .addCarry wd a b =>
    have ha := eval_narrowX hci a
    have hb := eval_narrowX hci b
    cases wd <;> simp only [narrowC, evalSymCond, A64Leaf.evalAddCarry, wide_x, wide_w, ha, hb]
  | .subNoBorrow wd a b =>
    have ha := eval_narrowX hci a
    have hb := eval_narrowX hci b
    simp only [narrowC, evalSymCond, ha, hb]
  | .mulOv s bits a b =>
    have ha := eval_narrowX hci a
    have hb := eval_narrowX hci b
    simp only [narrowC, evalSymCond, ha, hb]
  | .bit wd e idx =>
    have he := eval_narrowX hci e
    cases wd <;> simp only [narrowC, evalSymCond, wide_x, wide_w, he]
  | .not c =>
    have hc := eval_narrowC hci c
    simp only [narrowC, evalSymCond, hc]
  | .and a b =>
    have ha := eval_narrowC hci a
    have hb := eval_narrowC hci b
    simp only [narrowC, evalSymCond, ha, hb]
  | .or a b =>
    have ha := eval_narrowC hci a
    have hb := eval_narrowC hci b
    simp only [narrowC, evalSymCond, ha, hb]
termination_by structural c

end

end X64Leaf.Narrow
