import A64Stave.FloatNear

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Stave

open A64Run (argX argW fopX fopW fadd64 fsub64 fmul64 fdiv64 fnmul64 fmadd64 fcmp64 f64_to_i32 f64_to_u32 f64_to_i64 f64_to_u64)
open Arm64 (fpClassify fpPropagateNan2 fpPropagateNan3 fpFlushInput)

theorem flush_off (a : BitVec 64) : fpFlushInput .f64 false a = (a, {}) := rfl

theorem nan3_quiet {a n m : BitVec 64} (h : quiet64 a = true ∨ quiet64 n = true ∨ quiet64 m = true) :
    quiet64 (fpPropagateNan3 .f64 false a n m).1 = true := by
  unfold fpPropagateNan3
  dsimp only
  rw [ite_eq_right_iff.2 (by simp)]
  split
  · rename_i e; exact quieted (eq_of_beq e)
  split
  · rename_i e; exact quieted (eq_of_beq e)
  split
  · rename_i e; exact quieted (eq_of_beq e)
  split
  · rename_i e; rw [mask64]; exact class_quiet (eq_of_beq e)
  split
  · rename_i e; rw [mask64]; exact class_quiet (eq_of_beq e)
  · rename_i e1 e2
    rw [mask64]
    rcases h with h | h | h
    · rw [quiet_class h] at e1; exact absurd rfl e1
    · rw [quiet_class h] at e2; exact absurd rfl e2
    · exact h

theorem either {a b : BitVec 64} (h : quiet64 a = true ∨ quiet64 b = true) :
    (fpClassify .f64 a == .qnan || fpClassify .f64 a == .snan || fpClassify .f64 b == .qnan || fpClassify .f64 b == .snan) = true := by
  rcases h with h | h <;> rw [quiet_class h] <;> simp

theorem either_nan {a b : BitVec 64} (h : quiet64 a = true ∨ quiet64 b = true) : quiet64 (fpPropagateNan2 .f64 false a b).1 = true :=
  nan2_quiet (h.elim (fun h => .inl (quiet_class h)) fun h => .inr (.inr (.inl (quiet_class h))))

theorem add_quiet {a b : BitVec 64} (h : quiet64 a = true ∨ quiet64 b = true) : quiet64 (fadd64 a b) = true := by
  show quiet64 (Arm64.fpAdd .f64 false a b 0#2 false).1 = true
  unfold Arm64.fpAdd
  simp only [flush_off, either h, ite_true]
  exact either_nan h

theorem sub_quiet {a b : BitVec 64} (h : quiet64 a = true ∨ quiet64 b = true) : quiet64 (fsub64 a b) = true := by
  show quiet64 (Arm64.fpSub .f64 false a b 0#2 false).1 = true
  unfold Arm64.fpSub
  simp only [flush_off, either h, ite_true]
  exact either_nan h

theorem mul_quiet {a b : BitVec 64} (h : quiet64 a = true ∨ quiet64 b = true) : quiet64 (fmul64 a b) = true := by
  show quiet64 (Arm64.fpMul .f64 false a b 0#2 false).1 = true
  unfold Arm64.fpMul
  simp only [flush_off, either h, ite_true]
  exact either_nan h

theorem div_quiet {a b : BitVec 64} (h : quiet64 a = true ∨ quiet64 b = true) : quiet64 (fdiv64 a b) = true := by
  show quiet64 (Arm64.fpDiv .f64 false a b 0#2 false).1 = true
  unfold Arm64.fpDiv
  simp only [flush_off, either h, ite_true]
  exact either_nan h

theorem neg_quiet {a : BitVec 64} (h : quiet64 a = true) : quiet64 (a ^^^ 0x8000000000000000#64) = true := by
  unfold quiet64
  rw [beq_iff_eq]
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  have h1 := congrArg (fun v : BitVec 64 => v.getLsbD i) (quiet_bits h)
  have h2 : ∀ i, i < 64 → ((0x8000000000000000#64).getLsbD i && (0x7ff8000000000000#64).getLsbD i) = false := by decide
  have h3 := h2 i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor] at h1 ⊢
  generalize (0x7ff8000000000000#64).getLsbD i = c at h1 h3 ⊢
  generalize (0x8000000000000000#64).getLsbD i = s at h3 ⊢
  generalize a.getLsbD i = x at h1 ⊢
  revert h1 h3
  cases x <;> cases c <;> cases s <;> decide

theorem abs_quiet {a : BitVec 64} (h : quiet64 a = true) : quiet64 (a &&& 0x7fffffffffffffff#64) = true := by
  unfold quiet64
  rw [beq_iff_eq, BitVec.and_assoc]
  exact quiet_bits h

theorem fnmul_is (a b : BitVec 64) : fnmul64 a b = fmul64 a b ^^^ 0x8000000000000000#64 := by
  show (fmul64 a b &&& 0xffffffffffffffff#64) ^^^ 0x8000000000000000#64 = _
  rw [show fmul64 a b &&& 0xffffffffffffffff#64 = fmul64 a b from BitVec.and_allOnes]

theorem nmul_quiet {a b : BitVec 64} (h : quiet64 a = true ∨ quiet64 b = true) : quiet64 (fnmul64 a b) = true := by
  rw [fnmul_is]
  exact neg_quiet (mul_quiet h)

theorem third {α β : Type} {c1 c2 c3 : Prop} [Decidable c1] [Decidable c2] [Decidable c3] {x y z : α × β} (P : α → Prop)
    (hx : P x.1) (hy : P y.1) (h : c1 ∨ c3) : P (if c1 then x else if c2 then y else if c3 then x else z).1 := by
  by_cases h1 : c1
  · rw [ite_eq_left h1]; exact hx
  · rw [ite_eq_right h1]
    by_cases h2 : c2
    · rw [ite_eq_left h2]; exact hy
    · rw [ite_eq_right h2, ite_eq_left (h.resolve_left h1)]; exact hx

theorem madd_quiet {a n m : BitVec 64} (h : quiet64 a = true ∨ quiet64 n = true ∨ quiet64 m = true) : quiet64 (fmadd64 a n m) = true := by
  show quiet64 (Arm64.fpMadd .f64 false a n m 0#2 false).1 = true
  unfold Arm64.fpMadd
  simp only [flush_off]
  refine third (fun r => quiet64 r = true) (nan3_quiet h) (by decide) (.inr ?_)
  rcases h with h | h | h <;> rw [quiet_class h] <;> simp

theorem near2 {f : BitVec 64 → BitVec 64 → BitVec 64} (q : ∀ {a b}, quiet64 a = true ∨ quiet64 b = true → quiet64 (f a b) = true)
    {a b c d : BitVec 64} (h : Near64 a c) (k : Near64 b d) : Near64 (f a b) (f c d) := by
  rcases h with rfl | h
  · rcases k with rfl | k
    · exact .inl rfl
    · exact .inr ⟨q (.inr k.1), q (.inr k.2)⟩
  · exact .inr ⟨q (.inl h.1), q (.inl h.2)⟩

theorem near_neg {a b : BitVec 64} (h : Near64 a b) : Near64 (a ^^^ 0x8000000000000000#64) (b ^^^ 0x8000000000000000#64) :=
  h.elim (fun e => .inl (by rw [e])) fun e => .inr ⟨neg_quiet e.1, neg_quiet e.2⟩

theorem near_abs {a b : BitVec 64} (h : Near64 a b) : Near64 (a &&& 0x7fffffffffffffff#64) (b &&& 0x7fffffffffffffff#64) :=
  h.elim (fun e => .inl (by rw [e])) fun e => .inr ⟨abs_quiet e.1, abs_quiet e.2⟩

theorem near_madd {a n m b p q : BitVec 64} (h : Near64 a b) (k : Near64 n p) (l : Near64 m q) : Near64 (fmadd64 a n m) (fmadd64 b p q) := by
  rcases h with rfl | h
  · rcases k with rfl | k
    · rcases l with rfl | l
      · exact .inl rfl
      · exact .inr ⟨madd_quiet (.inr (.inr l.1)), madd_quiet (.inr (.inr l.2))⟩
    · exact .inr ⟨madd_quiet (.inr (.inl k.1)), madd_quiet (.inr (.inl k.2))⟩
  · exact .inr ⟨madd_quiet (.inl h.1), madd_quiet (.inl h.2)⟩

theorem cmp_quiet {a b : BitVec 64} (h : quiet64 a = true ∨ quiet64 b = true) : fcmp64 a b = 3#32 := by
  show A64Run.cmpCode (Arm64.fpCompare .f64 false a b false).1 = 3#32
  unfold Arm64.fpCompare
  simp only [flush_off, either h, ite_true]
  rfl

theorem near_cmp {a b c d : BitVec 64} (h : Near64 a c) (k : Near64 b d) : fcmp64 a b = fcmp64 c d := by
  rcases h with rfl | h
  · rcases k with rfl | k
    · rfl
    · rw [cmp_quiet (.inr k.1), cmp_quiet (.inr k.2)]
  · rw [cmp_quiet (.inl h.1), cmp_quiet (.inl h.2)]

theorem trunc_quiet {a : BitVec 64} (h : quiet64 a = true) (n : Nat) (s : Bool) : (Arm64.fpToIntTrunc .f64 a n s false).1 = 0#64 := by
  unfold Arm64.fpToIntTrunc
  simp only [flush_off, quiet_class h]

theorem near_trunc {a b : BitVec 64} (h : Near64 a b) (n : Nat) (s : Bool) :
    (Arm64.fpToIntTrunc .f64 a n s false).1 = (Arm64.fpToIntTrunc .f64 b n s false).1 :=
  h.elim (fun e => by rw [e]) fun e => by rw [trunc_quiet e.1, trunc_quiet e.2]

variable {T : Ir.Types} {F : Ir.Fixed}

theorem nmul_ir (h : FloatsOk T F) (a b : BitVec 64) : Near64 (fnmul64 a b) (iD1 F .neg (iD2 F .mul a b)) := by
  rw [h.neg, fnmul_is]
  exact near_neg (h.mul a b)

theorem fopX_open (h : FloatsOk T F) {g : Nat} (hg : g < 6) {as bs : List A64Run.Val} (hn : ∀ i, Near64 (argX as i) (argX bs i)) :
    Near64 (fopX g as) (irX F g bs) := by
  match g, hg with
  | 0, _ => exact (near2 add_quiet (hn 0) (hn 1)).trans (h.add _ _)
  | 1, _ => exact (near2 sub_quiet (hn 0) (hn 1)).trans (h.sub _ _)
  | 2, _ => exact (near2 mul_quiet (hn 0) (hn 1)).trans (h.mul _ _)
  | 3, _ => exact (near2 div_quiet (hn 0) (hn 1)).trans (h.div _ _)
  | 4, _ => exact (near2 nmul_quiet (hn 0) (hn 1)).trans (nmul_ir h _ _)
  | 5, _ => exact (near_madd (hn 0) (hn 1) (hn 2)).trans (h.fma _ _ _)

theorem fopX_exact (h : FloatsOk T F) {g : Nat} (hg : 6 ≤ g) {as bs : List A64Run.Val} (hn : ∀ i, Near64 (argX as i) (argX bs i))
    (he : g < 10 → argX as 0 = argX bs 0 ∧ argW as 0 = argW bs 0) : fopX g as = irX F g bs := by
  match g, hg with
  | 6, _ => show A64Run.f64_of_i32 (argW as 0) = _; rw [(he (by omega)).2]; exact (h.ofI32 _).symm
  | 7, _ => show A64Run.f64_of_u32 (argW as 0) = _; rw [(he (by omega)).2]; exact (h.ofU32 _).symm
  | 8, _ => show A64Run.f64_of_i64 (argX as 0) = _; rw [(he (by omega)).1]; exact (h.ofI64 _).symm
  | 9, _ => show A64Run.f64_of_u64 (argX as 0) = _; rw [(he (by omega)).1]; exact (h.ofU64 _).symm
  | 10, _ => exact (near_trunc (hn 0) 64 true).trans (h.toI64 _).symm
  | 11, _ => exact (near_trunc (hn 0) 64 false).trans (h.toU64 _).symm
  | g + 12, _ => rfl

theorem fopW_exact (h : FloatsOk T F) (g : Nat) {as bs : List A64Run.Val} (hn : ∀ i, Near64 (argX as i) (argX bs i)) :
    fopW g as = irW F g bs := by
  match g with
  | 0 => exact (congrArg (fun x : BitVec 64 => x.extractLsb' 0 32) (near_trunc (hn 0) 32 true)).trans (h.toI32 _).symm
  | 1 => exact (congrArg (fun x : BitVec 64 => x.extractLsb' 0 32) (near_trunc (hn 0) 32 false)).trans (h.toU32 _).symm
  | 2 => exact (near_cmp (hn 0) (hn 1)).trans (irCmp_ok h _ _).symm
  | g + 3 => rfl

end A64Stave

#print axioms A64Stave.fopX_open
#print axioms A64Stave.fopX_exact
#print axioms A64Stave.fopW_exact
