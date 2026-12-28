import A64Leaf.Sym

set_option autoImplicit false

namespace A64Leaf

namespace Refute

def stripW : A64.Width → SymExpr → SymExpr
  | .w, .un (.zext 32) .x a => a
  | _, a => a

def moveAdd (wd : A64.Width) : SymExpr → SymExpr → Option (SymExpr × SymExpr)
  | .bin .add wd' a (.const m), .const v => if v = 0#64 ∧ wd = wd' then some (stripW wd a, .const (-m)) else none
  | _, _ => none

def plainC (c : SymCond) : SymCond :=
  match normCond c with
  | .cmp .eq wd a b =>
    match moveAdd wd a b with
    | some (a', b') => .cmp .eq wd a' b'
    | none => .cmp .eq wd (stripW wd a) (stripW wd b)
  | .cmp .ne wd a b =>
    match moveAdd wd a b with
    | some (a', b') => .cmp .ne wd a' b'
    | none => .cmp .ne wd (stripW wd a) (stripW wd b)
  | .cmp op wd a b => .cmp op wd (stripW wd a) (stripW wd b)
  | d => d

def lits : Nat → SymCond → List SymCond
  | 0, c => [c]
  | n + 1, c =>
    match plainC c with
    | .and a b => lits n a ++ lits n b
    | .not (.or a b) => lits n (simpNot a) ++ lits n (simpNot b)
    | .not (.not a) => lits n a
    | .cmp .ne _ (.ite b (.const 1#64) (.const 0#64)) (.const 0#64) => lits n b
    | .cmp .eq _ (.ite b (.const 1#64) (.const 0#64)) (.const 0#64) => lits n (simpNot b)
    | c' => [c']

def kills : SymCond → SymCond → Bool
  | .cmp .eq .x e (.const v), .cmp op wd (.const w) e' => e == e' && !evalSymCmp op wd w v
  | .cmp .eq .x e (.const v), .cmp op wd e' (.const w) => e == e' && !evalSymCmp op wd v w
  | _, _ => false

def clash (ls : List SymCond) : Bool :=
  let ns := ls.map simpNot
  ls.any (fun a => a == .ff || ns.any (fun b => condEq a b) || ls.any (kills a))

def choice : List SymCond → Option (SymCond × SymCond × List SymCond)
  | [] => none
  | .or a b :: r => some (a, b, r)
  | .not (.and a b) :: r => some (simpNot a, simpNot b, r)
  | c :: r =>
    match choice r with
    | some (a, b, r') => some (a, b, c :: r')
    | none => none

def refute : Nat → List SymCond → Bool
  | 0, ls => clash ls
  | n + 1, ls =>
    clash ls ||
    match choice ls with
    | some (a, b, r) => refute n (lits 64 a ++ r) && refute n (lits 64 b ++ r)
    | none => false

theorem strip_w (ρ : SymEnv) (a : SymExpr) :
    (evalSymExpr ρ (stripW .w a)).setWidth 32 = (evalSymExpr ρ a).setWidth 32 := by
  unfold stripW
  split
  · simp only [evalSymExpr, evalSymUn, A64.State.maskWidth, zextBv]
    apply BitVec.eq_of_toNat_eq
    simp only [Nat.reduceLeDiff, ge_iff_le, ite_false, BitVec.toNat_setWidth]
    omega
  · rfl

theorem strip_x (a : SymExpr) : stripW .x a = a := by
  unfold stripW
  split
  · rename_i h; cases h
  · rfl

theorem eval_strip (ρ : SymEnv) (op : SymCmp) (wd : A64.Width) (a b : SymExpr) :
    evalSymCond ρ (.cmp op wd (stripW wd a) (stripW wd b)) = evalSymCond ρ (.cmp op wd a b) := by
  cases wd
  · simp only [evalSymCond]
    cases op <;> simp only [evalSymCmp, strip_w]
  · rw [strip_x, strip_x]

theorem zero_x (x m : BitVec 64) : (x + m = 0#64) ↔ x = -m := by
  rw [← BitVec.toNat_inj, ← BitVec.toNat_inj, BitVec.toNat_add, BitVec.toNat_neg]
  have := x.isLt; have := m.isLt
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.zero_mod] at *
  omega

theorem zero_w (x m : BitVec 64) :
    ((A64.State.maskWidth .w (A64.State.maskWidth .w x + A64.State.maskWidth .w m)).setWidth 32 = (0#64).setWidth 32) ↔ x.setWidth 32 = (-m).setWidth 32 := by
  simp only [A64.State.maskWidth]
  rw [← BitVec.toNat_inj, ← BitVec.toNat_inj]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_neg, BitVec.toNat_ofNat, Nat.reducePow, Nat.zero_mod]
  have := x.isLt; have := m.isLt
  simp only [Nat.reducePow] at *
  omega

theorem eval_move {ρ : SymEnv} {wd : A64.Width} {a b a' b' : SymExpr} (h : moveAdd wd a b = some (a', b')) :
    evalSymCond ρ (.cmp .eq wd a' b') = evalSymCond ρ (.cmp .eq wd a b) := by
  unfold moveAdd at h
  split at h
  · rename_i wd' a m v
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl⟩ := hc
      cases h
      rw [Bool.eq_iff_iff]
      cases wd
      · simp only [evalSymCond, evalSymCmp, strip_w, evalSymExpr, evalSymBin, beq_iff_eq]
        exact (zero_w _ _).symm
      · rw [strip_x]
        simp only [evalSymCond, evalSymCmp, evalSymExpr, evalSymBin, beq_iff_eq]
        exact (zero_x _ _).symm
    · cases h
  · cases h

theorem eval_ne (ρ : SymEnv) (wd : A64.Width) (a b : SymExpr) :
    evalSymCond ρ (.cmp .ne wd a b) = !evalSymCond ρ (.cmp .eq wd a b) := by
  cases wd <;> simp only [evalSymCond, evalSymCmp, bne]

theorem eval_plainC (ρ : SymEnv) (c : SymCond) : evalSymCond ρ (plainC c) = evalSymCond ρ c := by
  rw [← eval_normCond ρ c]
  unfold plainC
  split
  · rename_i wd a b hc
    rw [hc]
    split
    · rename_i hm; exact eval_move hm
    · exact eval_strip ρ .eq wd a b
  · rename_i wd a b hc
    rw [hc]
    split
    · rename_i hm; rw [eval_ne, eval_ne, eval_move hm]
    · exact eval_strip ρ .ne wd a b
  · rename_i op wd a b _ _ hc
    rw [hc]; exact eval_strip ρ op wd a b
  · rfl

theorem ne_one_zero {ρ : SymEnv} {wd : A64.Width} {b : SymCond} :
    evalSymCond ρ (.cmp .ne wd (.ite b (.const 1#64) (.const 0#64)) (.const 0#64)) = evalSymCond ρ b := by
  cases wd <;> cases h : evalSymCond ρ b <;> simp [evalSymCond, evalSymCmp, evalSymExpr, h]

theorem eq_one_zero {ρ : SymEnv} {wd : A64.Width} {b : SymCond} :
    evalSymCond ρ (.cmp .eq wd (.ite b (.const 1#64) (.const 0#64)) (.const 0#64)) = !evalSymCond ρ b := by
  cases wd <;> cases h : evalSymCond ρ b <;> simp [evalSymCond, evalSymCmp, evalSymExpr, h]

theorem lits_ok {ρ : SymEnv} : ∀ (n : Nat) (c : SymCond), evalSymCond ρ c = true →
    ∀ l ∈ lits n c, evalSymCond ρ l = true
  | 0, c, h, l, hl => by
    simp only [lits, List.mem_singleton] at hl
    rw [hl]; exact h
  | n + 1, c, h, l, hl => by
    rw [← eval_plainC] at h
    unfold lits at hl
    split at hl
    · rename_i a b hc
      rw [hc] at h
      simp only [evalSymCond, Bool.and_eq_true] at h
      rcases List.mem_append.mp hl with hl | hl
      · exact lits_ok n a h.1 l hl
      · exact lits_ok n b h.2 l hl
    · rename_i a b hc
      rw [hc] at h
      simp only [evalSymCond, Bool.not_eq_true', Bool.or_eq_false_iff] at h
      rcases List.mem_append.mp hl with hl | hl
      · exact lits_ok n _ (by rw [eval_simpNot, h.1]; rfl) l hl
      · exact lits_ok n _ (by rw [eval_simpNot, h.2]; rfl) l hl
    · rename_i a hc
      rw [hc] at h
      simp only [evalSymCond, Bool.not_not] at h
      exact lits_ok n a h l hl
    · rename_i wd b hc
      rw [hc, ne_one_zero] at h
      exact lits_ok n b h l hl
    · rename_i wd b hc
      rw [hc, eq_one_zero] at h
      exact lits_ok n _ (by rw [eval_simpNot]; exact h) l hl
    · simp only [List.mem_singleton] at hl
      rw [hl]; exact h

theorem kills_ok {ρ : SymEnv} {a b : SymCond} (h : kills a b = true) (ha : evalSymCond ρ a = true) :
    evalSymCond ρ b = false := by
  unfold kills at h
  split at h
  · rename_i e v op wd w e'
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨rfl, h⟩ := h
    have hv : evalSymExpr ρ e = v := by simpa [evalSymCond, evalSymCmp, evalSymExpr] using ha
    simp only [evalSymCond, evalSymExpr, hv, h]
  · rename_i e v op wd e' w _
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨rfl, h⟩ := h
    have hv : evalSymExpr ρ e = v := by simpa [evalSymCond, evalSymCmp, evalSymExpr] using ha
    simp only [evalSymCond, evalSymExpr, hv, h]
  · cases h

theorem clash_ok {ρ : SymEnv} {ls : List SymCond} (h : ∀ l ∈ ls, evalSymCond ρ l = true) : clash ls = false := by
  cases hc : clash ls with
  | false => rfl
  | true =>
    exfalso
    unfold clash at hc
    simp only [List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
    obtain ⟨a, ha, (hf | ⟨b, hb, he⟩) | ⟨b, hb, hk⟩⟩ := hc
    · have := h a ha; rw [hf] at this; cases this
    · obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
      have := condEq_sound _ _ he ρ
      rw [eval_simpNot, h a ha, h b' hb'] at this
      cases this
    · have := kills_ok hk (h a ha)
      rw [h b hb] at this
      cases this

theorem choice_ok {ρ : SymEnv} : ∀ {ls : List SymCond} {a b : SymCond} {r : List SymCond},
    choice ls = some (a, b, r) → (∀ l ∈ ls, evalSymCond ρ l = true) →
      (∀ l ∈ r, evalSymCond ρ l = true) ∧ (evalSymCond ρ a = true ∨ evalSymCond ρ b = true)
  | [], _, _, _, h, _ => by cases h
  | c :: ls, a, b, r, h, hall => by
    have hc := hall c (List.mem_cons_self ..)
    have hr := fun l hl => hall l (List.mem_cons_of_mem _ hl)
    unfold choice at h
    split at h
    · cases h
    · rename_i heq
      cases heq; cases h
      simp only [evalSymCond, Bool.or_eq_true] at hc
      exact ⟨hr, hc⟩
    · rename_i heq
      cases heq; cases h
      simp only [evalSymCond, Bool.not_eq_true', Bool.and_eq_false_iff] at hc
      refine ⟨hr, ?_⟩
      rw [eval_simpNot, eval_simpNot]
      rcases hc with hc | hc
      · exact .inl (by rw [hc]; rfl)
      · exact .inr (by rw [hc]; rfl)
    · rename_i heq
      cases heq
      split at h
      · rename_i hs
        cases h
        obtain ⟨h1, h2⟩ := choice_ok hs hr
        refine ⟨fun l hl => ?_, h2⟩
        rcases List.mem_cons.mp hl with rfl | hl
        · exact hc
        · exact h1 l hl
      · cases h

theorem refute_ok {ρ : SymEnv} : ∀ (n : Nat) {ls : List SymCond}, (∀ l ∈ ls, evalSymCond ρ l = true) →
    refute n ls = false
  | 0, _, h => clash_ok h
  | n + 1, ls, h => by
    unfold refute
    rw [clash_ok h, Bool.false_or]
    split
    · rename_i a b r hs
      obtain ⟨hr, hab⟩ := choice_ok hs h
      have side : ∀ c, evalSymCond ρ c = true → refute n (lits 64 c ++ r) = false := fun c hc =>
        refute_ok n (fun l hl => (List.mem_append.mp hl).elim (lits_ok 64 c hc l) (hr l))
      rcases hab with ha | hb
      · rw [side a ha]; rfl
      · rw [side b hb, Bool.and_false]
    · rfl

end Refute

def unsat (c : SymCond) : Bool := unsatDirect c || Refute.refute 3 (Refute.lits 64 c)

theorem unsat_sound (c : SymCond) (h : unsat c = true) (ρ : SymEnv) : evalSymCond ρ c = false := by
  unfold unsat at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact unsatDirect_sound c h ρ
  · cases hc : evalSymCond ρ c with
    | false => rfl
    | true =>
      rw [Refute.refute_ok (ρ := ρ) 3 (fun l hl => Refute.lits_ok 64 c hc l hl)] at h
      cases h

end A64Leaf
