import WasmLeaf.Sym

set_option autoImplicit false

namespace WasmLeaf

open Wasm (IntTy IntRel IntUn IntBin LoadOp StoreOp Memory Value ValTy Instr Label Cvt)
open Ir (Mem)

def ity : IntTy → ValTy | .i32 => .i32 | .i64 => .i64

def backs (fs : List Fact) (t : IntTy) (a b : Tm) : Bool :=
  match t, a with
  | .i64, .bin .i64 .mul c d => d == b &&
      decideT fs (mkBin .i32 .and (mkRel .i64 .eq b (.const (BitVec.allOnes 64))) (mkRel .i64 .eq c (.const (BitVec.intMin 64)))) == some false
  | _, _ => false

def safeBin (fs : List Fact) (t : IntTy) (op : IntBin) (a b : Tm) : Bool :=
  match op with
  | .divS => decideT fs (mkRel t .eq b (.const 0)) == some false &&
      (backs fs t a b || decideT fs (mkBin .i32 .and (mkRel t .eq b (.const (match t with | .i32 => up (BitVec.allOnes 32) | .i64 => BitVec.allOnes 64)))
        (mkRel t .eq a (.const (match t with | .i32 => up (BitVec.intMin 32) | .i64 => BitVec.intMin 64)))) == some false)
  | .divU | .remS | .remU => decideT fs (mkRel t .eq b (.const 0)) == some false
  | _ => true

theorem min_back {x : W64} (h : x * BitVec.allOnes 64 = BitVec.intMin 64) : x = BitVec.intMin 64 := by
  rw [← BitVec.neg_one_eq_allOnes, BitVec.mul_neg, BitVec.mul_one] at h
  rw [← BitVec.neg_neg (x := x), h, BitVec.neg_intMin]

theorem backs_ok {fs : List Fact} {t : IntTy} {a b : Tm} {θ : Env} (h : backs fs t a b = true) (hf : Holds θ fs) :
    t = .i64 ∧ ¬ (eval θ a = BitVec.intMin 64 ∧ eval θ b = BitVec.allOnes 64) := by
  unfold backs at h
  split at h
  · rename_i c d
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
    obtain ⟨rfl, h3⟩ := h
    have h2 := decideT_eval hf h3
    rw [mkBin_eval, mkRel_eval, mkRel_eval, relV_b2, relV_b2, and_v, b2_ne, Bool.and_eq_true] at h2
    simp only [IntRel.eval, beq_iff_eq] at h2
    refine ⟨rfl, ?_⟩
    rintro ⟨e1, e2⟩
    have e3 : eval θ c * eval θ d = BitVec.intMin 64 := e1
    rw [e2] at e3
    exact nomatch h2.mp ⟨e2, min_back e3⟩
  · cases h

theorem safeBin_ok {fs : List Fact} {t : IntTy} {op : IntBin} {a b : Tm} {θ : Env} (h : safeBin fs t op a b = true) (hf : Holds θ fs) :
    match t with
    | .i32 => op.eval (lo (eval θ a)) (lo (eval θ b)) = .ok (tot op (lo (eval θ a)) (lo (eval θ b)))
    | .i64 => op.eval (eval θ a) (eval θ b) = .ok (tot op (eval θ a) (eval θ b)) := by
  have zero : decideT fs (mkRel t .eq b (.const 0)) = some false → (match t with | .i32 => lo (eval θ b) ≠ 0 | .i64 => eval θ b ≠ 0) := by
    intro h1
    have h2 := decideT_eval hf h1
    rw [mkRel_eval, relV_ne] at h2
    cases t <;> simp only [IntRel.eval, beq_iff_eq, eval] at h2 ⊢ <;> intro e <;> exact nomatch h2.mp e
  have over : ∀ {c d : W64}, decideT fs (mkBin .i32 .and (mkRel t .eq b (.const c)) (mkRel t .eq a (.const d))) = some false →
      (match t with | .i32 => ¬ (lo (eval θ a) = lo d ∧ lo (eval θ b) = lo c) | .i64 => ¬ (eval θ a = d ∧ eval θ b = c)) := by
    intro c d h1
    have h2 := decideT_eval hf h1
    rw [mkBin_eval, mkRel_eval, mkRel_eval, relV_b2, relV_b2, and_v, b2_ne, Bool.and_eq_true] at h2
    cases t <;> simp only [IntRel.eval, beq_iff_eq, eval] at h2 ⊢ <;> rintro ⟨e1, e2⟩ <;> exact nomatch h2.mp ⟨e2, e1⟩
  unfold safeBin at h
  split at h
  · rw [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
    have h1 := zero h.1
    have h2 : match t with
        | .i32 => ¬ (lo (eval θ a) = lo (up (BitVec.intMin 32)) ∧ lo (eval θ b) = lo (up (BitVec.allOnes 32)))
        | .i64 => ¬ (eval θ a = BitVec.intMin 64 ∧ eval θ b = BitVec.allOnes 64) := by
      rcases h.2 with h3 | h3
      · obtain ⟨rfl, h4⟩ := backs_ok h3 hf
        exact h4
      · have h3 := over (beq_iff_eq.mp h3)
        cases t
        · exact h3
        · exact h3
    cases t
    · dsimp only at h1 h2 ⊢
      rw [lo_up, lo_up] at h2
      unfold tot IntBin.eval
      dsimp only
      rw [ite_eq_right h1, ite_eq_right h2]
    · dsimp only at h1 h2 ⊢
      unfold tot IntBin.eval
      dsimp only
      rw [ite_eq_right h1, ite_eq_right h2]
  all_goals first
    | (rw [beq_iff_eq] at h
       have h1 := zero h
       cases t <;> dsimp only at h1 ⊢ <;> unfold tot IntBin.eval <;> dsimp only <;> rw [ite_eq_right h1]
       done)
    | skip
  cases op <;> first | (exact absurd rfl (by assumption)) | (cases t <;> rfl)

def pureW (fs : List Fact) (i : Instr) (st : List SV) : Option (List SV) :=
  match i, st with
  | .nop, st => some st
  | .drop, _ :: st => some st
  | .select, c :: b :: a :: st => if c.ty = .i32 ∧ a.ty = b.ty then some (⟨a.ty, mkIte (mkLow c.tm) a.tm b.tm⟩ :: st) else none
  | .i32Const v, st => some (⟨.i32, .const (up v)⟩ :: st)
  | .i64Const v, st => some (⟨.i64, .const v⟩ :: st)
  | .f32Const v, st => some (⟨.f32, .const (up v)⟩ :: st)
  | .f64Const v, st => some (⟨.f64, .const v⟩ :: st)
  | .eqz t, a :: st => if a.ty = ity t then some (⟨.i32, mkRel t .eq a.tm (.const 0)⟩ :: st) else none
  | .intRel t op, b :: a :: st => if a.ty = ity t ∧ b.ty = ity t then some (⟨.i32, mkRel t op a.tm b.tm⟩ :: st) else none
  | .intUn t op, a :: st => if a.ty = ity t then some (⟨ity t, mkUn t op a.tm⟩ :: st) else none
  | .intBin t op, b :: a :: st =>
    if a.ty = ity t ∧ b.ty = ity t ∧ safeBin fs t op a.tm b.tm = true then some (⟨ity t, mkBin t op a.tm b.tm⟩ :: st) else none
  | .cvt .wrap, a :: st => if a.ty = .i64 then some (⟨.i32, mkLow a.tm⟩ :: st) else none
  | .cvt .extendS, a :: st => if a.ty = .i32 then some (⟨.i64, mkSext 32 a.tm⟩ :: st) else none
  | .cvt .extendU, a :: st => if a.ty = .i32 then some (⟨.i64, mkLow a.tm⟩ :: st) else none
  | .cvt .ext8, a :: st => if a.ty = .i32 then some (⟨.i32, mkLow (mkSext 8 a.tm)⟩ :: st) else none
  | .cvt .ext16, a :: st => if a.ty = .i32 then some (⟨.i32, mkLow (mkSext 16 a.tm)⟩ :: st) else none
  | _, _ => none

theorem val_i32 {θ : Env} {s : SV} (h : s.ty = .i32) : val θ s = .i32 (lo (eval θ s.tm)) := by unfold val; rw [h]
theorem val_i64 {θ : Env} {s : SV} (h : s.ty = .i64) : val θ s = .i64 (eval θ s.tm) := by unfold val; rw [h]

theorem bool_v (b : Bool) : Wasm.bool b = .i32 (lo (b2 b)) := by cases b <;> rfl

theorem lo_sext {n : Nat} (h : n ≤ 32) (x : W64) : lo (sextV n x) = ((lo x).setWidth n).signExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [lo, sextV, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and, BitVec.msb_eq_getLsbD_last]
  rw [show decide (i < 64) = true from decide_eq_true (by omega)]
  simp only [Bool.true_and]
  by_cases h1 : i < n
  · simp [h1]
  · simp only [h1, ite_false]
    by_cases h2 : 0 < n
    · simp [show n - 1 < n by omega, show n - 1 < 32 by omega]
    · simp [show n = 0 by omega]

theorem v32 (θ : Env) (a : Tm) : val θ ⟨.i32, a⟩ = .i32 (lo (eval θ a)) := rfl
theorem v64 (θ : Env) (a : Tm) : val θ ⟨.i64, a⟩ = .i64 (eval θ a) := rfl
theorem vf32 (θ : Env) (a : Tm) : val θ ⟨.f32, a⟩ = .f32 (lo (eval θ a)) := rfl

theorem pureW_ok {fs : List Fact} {i : Instr} {st st' : List SV} {θ : Env} (h : pureW fs i st = some st') (hf : Holds θ fs) (most : Nat) (m : Memory) :
    Wasm.plain most i (st.map (val θ)) m = .ok (st'.map (val θ)) m := by
  unfold pureW at h
  split at h
  · cases h; rfl
  · cases h; rfl
  · split at h
    · rename_i c b a st e
      obtain ⟨e1, e2⟩ := e
      cases h
      simp only [List.map_cons, val_i32 e1, Wasm.plain]
      congr 2
      have key : ∀ t, val θ ⟨a.ty, mkIte (mkLow c.tm) a.tm t⟩ = if lo (eval θ c.tm) = 0 then val θ ⟨a.ty, t⟩ else val θ a := by
        intro t
        by_cases e : lo (eval θ c.tm) = 0
        · have : eval θ (mkIte (mkLow c.tm) a.tm t) = eval θ t := by rw [mkIte_eval, mkLow_eval, ite_eq_left (up_zero.mpr e)]
          rw [ite_eq_left e]
          unfold val; dsimp only; rw [this]
        · have : eval θ (mkIte (mkLow c.tm) a.tm t) = eval θ a.tm := by rw [mkIte_eval, mkLow_eval, ite_eq_right (fun k => e (up_zero.mp k))]
          rw [ite_eq_right e]
          unfold val; dsimp only; rw [this]
      rw [key, e2]
    · cases h
  · cases h; simp only [List.map_cons, v32, eval, lo_up]; rfl
  · cases h; rfl
  · cases h; simp only [List.map_cons, vf32, eval, lo_up]; rfl
  · cases h; rfl
  · split at h
    · rename_i t a st e
      cases h
      cases t
      · simp only [List.map_cons, val_i32 e, Wasm.plain, v32, mkRel_eval, relV, IntRel.eval, eval, bool_v]; rfl
      · simp only [List.map_cons, val_i64 e, Wasm.plain, v32, mkRel_eval, relV, IntRel.eval, eval, bool_v]
    · cases h
  · split at h
    · rename_i t op b a st e
      cases h
      cases t
      · simp only [List.map_cons, val_i32 e.1, val_i32 e.2, Wasm.plain, v32, mkRel_eval, relV, bool_v]
      · simp only [List.map_cons, val_i64 e.1, val_i64 e.2, Wasm.plain, v32, mkRel_eval, relV, bool_v]
    · cases h
  · split at h
    · rename_i t op a st e
      cases h
      cases t
      · simp only [List.map_cons, val_i32 e, Wasm.plain, v32, ity, mkUn_eval, unV, lo_up]
      · simp only [List.map_cons, val_i64 e, Wasm.plain, v64, ity, mkUn_eval, unV]
    · cases h
  · split at h
    · rename_i t op b a st e
      cases h
      have hs := safeBin_ok e.2.2 hf
      cases t
      · dsimp only at hs
        simp only [List.map_cons, val_i32 e.1, val_i32 e.2.1, Wasm.plain, hs, v32, ity, mkBin_eval, binV, lo_up]
      · dsimp only at hs
        simp only [List.map_cons, val_i64 e.1, val_i64 e.2.1, Wasm.plain, hs, v64, ity, mkBin_eval, binV]
    · cases h
  · split at h
    · rename_i a st e
      cases h
      simp only [List.map_cons, val_i64 e, Wasm.plain, Cvt.eval, v32, mkLow_eval, lo_up]; rfl
    · cases h
  · split at h
    · rename_i a st e
      cases h
      simp only [List.map_cons, val_i32 e, Wasm.plain, Cvt.eval, v64, mkSext_eval]
      rfl
    · cases h
  · split at h
    · rename_i a st e
      cases h
      simp only [List.map_cons, val_i32 e, Wasm.plain, Cvt.eval, v64, mkLow_eval]; rfl
    · cases h
  · split at h
    · rename_i a st e
      cases h
      simp only [List.map_cons, val_i32 e, Wasm.plain, Cvt.eval, v32, mkLow_eval, mkSext_eval, lo_up, lo_sext (show 8 ≤ 32 by decide)]
    · cases h
  · split at h
    · rename_i a st e
      cases h
      simp only [List.map_cons, val_i32 e, Wasm.plain, Cvt.eval, v32, mkLow_eval, mkSext_eval, lo_up, lo_sext (show 16 ≤ 32 by decide)]
    · cases h
  · cases h

end WasmLeaf
