import WasmLeaf.Bits
import WasmLeaf.Meets

set_option autoImplicit false

namespace WasmLeaf

open Wasm (IntTy IntRel IntUn IntBin LoadOp Memory Value ValTy)
open Ir (IT Types Ty Val Key)

inductive Sh | int (it : IT) | bool | ptr | fat | code
deriving DecidableEq, Repr

def Is (θ : Env) : Sh → Val → List SV → Prop
  | .int it, x, ss => ∃ z a, x = .int z ∧ ss = [⟨vt it.bits, a⟩] ∧ IsInt it θ a z ∧ Size it.bits
  | .bool, x, ss => ∃ b a, x = .bool b ∧ ss = [⟨.i32, a⟩] ∧ eval θ a = b2 b
  | .ptr, x, ss => ∃ p a, x = .addr p ∧ ss = [⟨.i64, a⟩] ∧ eval θ a = p
  | .fat, x, ss => ∃ p n a b, x = .fat p n ∧ ss = [⟨.i64, a⟩, ⟨.i64, b⟩] ∧ eval θ a = p ∧ eval θ b = n
  | .code, x, ss => ∃ p n a b, x = .code p n ∧ ss = [⟨.i64, a⟩, ⟨.i64, b⟩] ∧ eval θ a = p ∧ eval θ b = n

def kind (T : Types) (t : Ty) : Option Sh :=
  match T.key t with
  | .int s w => some (.int ⟨s, w.bits⟩)
  | .bool => some .bool
  | .char => some (.int ⟨false, 32⟩)
  | .ref _ u | .ptr _ u => if T.wide u then some .fat else some .ptr
  | .fn _ _ _ => some .code
  | _ => none

theorem bits_size (w : Ir.IntW) : Size w.bits := by cases w <;> decide

theorem kind_ok {T : Types} {t : Ty} {sh : Sh} (h : kind T t = some sh) {θ : Env} {x : Val} {ss : List SV} (hx : Is θ sh x ss) :
    T.ok t x := by
  unfold Types.ok Types.depth Types.has
  unfold kind at h
  split at h
  · rename_i hk
    cases h
    obtain ⟨z, a, rfl, _, hi, _⟩ := hx
    rw [hk]
    exact hi.fits
  · rename_i hk
    cases h
    obtain ⟨b, a, rfl, _⟩ := hx
    rw [hk]
  · rename_i hk
    cases h
    obtain ⟨z, a, rfl, _, hi, _⟩ := hx
    rw [hk]
    have := (fits_iff _ _).mp hi.fits
    unfold IT.lo IT.hi at this
    simp only [Bool.false_eq_true, ite_false, Int.reducePow] at this
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  · rename_i hk
    split at h <;> cases h
    · obtain ⟨p, n, a, b, rfl, _⟩ := hx; rw [hk]; assumption
    · obtain ⟨p, a, rfl, _⟩ := hx; rw [hk]; simp_all
  · rename_i hk
    split at h <;> cases h
    · obtain ⟨p, n, a, b, rfl, _⟩ := hx; rw [hk]; assumption
    · obtain ⟨p, a, rfl, _⟩ := hx; rw [hk]; simp_all
  · rename_i hk
    cases h
    obtain ⟨p, n, a, b, rfl, _⟩ := hx
    rw [hk]
  · cases h

def Sh.tys : Sh → List ValTy
  | .int it => [vt it.bits]
  | .bool => [.i32]
  | .ptr => [.i64]
  | .fat | .code => [.i64, .i64]

theorem lo_canon32 {n : Nat} (z : Int) (θ : Env) (a : Tm) (e : eval θ a = canon n z) :
    val θ ⟨.i32, a⟩ = .i32 (BitVec.ofInt 32 z) := by
  unfold val; dsimp only; rw [e, canon_lo]

def Sh.shape : Sh → Shape
  | .int it => if it.bits = 64 then .int64 else .int32
  | .bool => .int32
  | .ptr => .int64
  | .fat | .code => .pair

theorem kind_shape {T : Types} {t : Ty} {sh : Sh} (h : kind T t = some sh) : shape T t = sh.shape := by
  unfold shape
  unfold kind at h
  split at h
  · rename_i hk; cases h; rw [hk]; rfl
  · rename_i hk; cases h; rw [hk]; rfl
  · rename_i hk; cases h; rw [hk]; rfl
  · rename_i hk; rw [hk]; dsimp only
    split at h <;> cases h <;> simp_all [Sh.shape]
  · rename_i hk; rw [hk]; dsimp only
    split at h <;> cases h <;> simp_all [Sh.shape]
  · rename_i hk; cases h; rw [hk]; rfl
  · cases h

def Form : Sh → Val → Prop
  | .int it, x => ∃ z, x = .int z ∧ it.fits z = true ∧ Size it.bits
  | .bool, x => ∃ b, x = .bool b
  | .ptr, x => ∃ p, x = .addr p
  | .fat, x => ∃ p n, x = .fat p n
  | .code, x => ∃ p n, x = .code p n

theorem kind_form {T : Types} {t : Ty} {sh : Sh} (h : kind T t = some sh) {x : Val} (hok : T.ok t x) : Form sh x := by
  unfold Types.ok Types.depth Types.has at hok
  unfold kind at h
  split at h
  · rename_i s w hk
    cases h
    rw [hk] at hok
    split at hok <;> first | (rename_i heq; cases heq; done) | (cases hok; done) | skip
    rename_i heq
    cases heq
    exact ⟨_, rfl, hok, bits_size w⟩
  · rename_i hk
    cases h
    rw [hk] at hok
    split at hok <;> first | (rename_i heq; cases heq; done) | (cases hok; done) | skip
    exact ⟨_, rfl⟩
  · rename_i hk
    cases h
    rw [hk] at hok
    split at hok <;> first | (rename_i heq; cases heq; done) | (cases hok; done) | skip
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    refine ⟨_, rfl, ?_, by decide⟩
    rw [fits_iff]; unfold IT.lo IT.hi; simp only [Bool.false_eq_true, ite_false, Int.reducePow]; omega
  · rename_i w u hk
    rw [hk] at hok
    split at hok <;> first | (rename_i heq; cases heq; done) | (cases hok; done) | skip
    all_goals (rename_i heq; cases heq)
    · rw [hok] at h; cases h; exact ⟨_, _, rfl⟩
    · have hok : T.wide u = false := by simpa using hok
      rw [hok] at h; cases h; exact ⟨_, rfl⟩
  · rename_i w u hk
    rw [hk] at hok
    split at hok <;> first | (rename_i heq; cases heq; done) | (cases hok; done) | skip
    all_goals (rename_i heq; cases heq)
    · rw [hok] at h; cases h; exact ⟨_, _, rfl⟩
    · have hok : T.wide u = false := by simpa using hok
      rw [hok] at h; cases h; exact ⟨_, rfl⟩
  · rename_i hk
    cases h
    rw [hk] at hok
    split at hok <;> first | (rename_i heq; cases heq; done) | (cases hok; done) | skip
    exact ⟨_, _, rfl⟩
  · cases h

theorem kind_rep {T : Types} {t : Ty} {sh : Sh} (h : kind T t = some sh) {θ : Env} {x : Val} {ss : List SV}
    (hx : Is θ sh x ss) (g : Memory) : Rep T g t x (ss.map (val θ)) := by
  refine ⟨kind_ok h hx, ?_⟩
  rw [kind_shape h]
  cases sh with
  | int it =>
    obtain ⟨z, a, rfl, rfl, hi, _⟩ := hx
    by_cases e : it.bits = 64
    · rw [show (Sh.int it).shape = .int64 from ite_eq_left e]
      simp only [List.map, vt, e, ite_true, val, hi.ev, canon, Val.word, Val.toInt]
    · rw [show (Sh.int it).shape = .int32 from ite_eq_right e]
      simp only [List.map, vt, e, ite_false, val, hi.ev, canon_lo, Val.toInt]
  | bool =>
    obtain ⟨b, a, rfl, rfl, e⟩ := hx
    simp only [Sh.shape, List.map, val, e, Val.toInt]
    cases b <;> rfl
  | ptr =>
    obtain ⟨p, a, rfl, rfl, e⟩ := hx
    simp only [Sh.shape, List.map, val, e, Val.word]
  | fat =>
    obtain ⟨p, n, a, b, rfl, rfl, e1, e2⟩ := hx
    simp only [Sh.shape, List.map, val, e1, e2]
    exact .inl ⟨_, _, rfl, rfl⟩
  | code =>
    obtain ⟨p, n, a, b, rfl, rfl, e1, e2⟩ := hx
    simp only [Sh.shape, List.map, val, e1, e2]
    exact .inr ⟨_, _, rfl, rfl⟩

def svAtom (ty : ValTy) (n : Nat) : SV := ⟨ty, match ty with | .i32 | .f32 => .low (.atom n) | _ => .atom n⟩

def paramSV : Nat → List ValTy → List SV
  | _, [] => []
  | n, ty :: r => svAtom ty n :: paramSV (n + 1) r

def Atoms (θ : Env) (n : Nat) : List Value → Prop
  | [] => True
  | v :: r => θ.atom n = bitsV v ∧ Atoms θ (n + 1) r

theorem rep_is {T : Types} {t : Ty} {sh : Sh} (h : kind T t = some sh) {θ : Env} {x : Val} {vs : List Value} {g : Memory}
    (hx : Rep T g t x vs) {n : Nat} (ha : Atoms θ n vs) :
    Is θ sh x (paramSV n sh.tys) ∧ (paramSV n sh.tys).map (val θ) = vs := by
  obtain ⟨hok, hs⟩ := hx
  have hf := kind_form h hok
  rw [kind_shape h] at hs
  cases sh with
  | int it =>
    obtain ⟨z, rfl, hz, hn⟩ := hf
    by_cases e : it.bits = 64
    · rw [show (Sh.int it).shape = .int64 from ite_eq_left e] at hs
      dsimp only at hs
      subst hs
      simp only [Sh.tys, vt, e, ite_true, paramSV, svAtom, List.map, val, eval, ha.1, bitsV, and_true]
      exact ⟨z, .atom n, rfl, by simp only [vt, e, ite_true], ⟨hz, by simp only [eval, ha.1, bitsV, Val.word, Val.toInt, canon, e, ite_true]⟩, hn⟩
    · rw [show (Sh.int it).shape = .int32 from ite_eq_right e] at hs
      dsimp only at hs
      subst hs
      simp only [Sh.tys, vt, e, ite_false, paramSV, svAtom, List.map, val, eval, ha.1, bitsV, lo_up, and_true]
      exact ⟨z, .low (.atom n), rfl, by simp only [vt, e, ite_false], ⟨hz, by simp only [eval, ha.1, bitsV, lo_up, Val.toInt, canon, e, ite_false]⟩, hn⟩
  | bool =>
    obtain ⟨b, rfl⟩ := hf
    unfold Sh.shape at hs
    dsimp only at hs
    subst hs
    simp only [Sh.tys, paramSV, svAtom, List.map, val, eval, ha.1, bitsV, lo_up, and_true]
    refine ⟨b, _, rfl, rfl, ?_⟩
    simp only [eval, ha.1, bitsV, lo_up, Val.toInt]
    cases b <;> rfl
  | ptr =>
    obtain ⟨p, rfl⟩ := hf
    unfold Sh.shape at hs
    dsimp only at hs
    subst hs
    simp only [Sh.tys, paramSV, svAtom, List.map, val, eval, ha.1, bitsV, and_true]
    exact ⟨_, _, rfl, rfl, ha.1⟩
  | fat =>
    obtain ⟨p, m, rfl⟩ := hf
    unfold Sh.shape at hs
    dsimp only at hs
    rcases hs with ⟨a', b', e, rfl⟩ | ⟨a', b', e, rfl⟩ <;> cases e
    simp only [Sh.tys, paramSV, svAtom, List.map, val, eval, ha.1, ha.2.1, bitsV, and_true]
    exact ⟨_, _, _, _, rfl, rfl, ha.1, ha.2.1⟩
  | code =>
    obtain ⟨p, m, rfl⟩ := hf
    unfold Sh.shape at hs
    dsimp only at hs
    rcases hs with ⟨a', b', e, rfl⟩ | ⟨a', b', e, rfl⟩ <;> cases e
    simp only [Sh.tys, paramSV, svAtom, List.map, val, eval, ha.1, ha.2.1, bitsV, and_true]
    exact ⟨_, _, _, _, rfl, rfl, ha.1, ha.2.1⟩

def scal : Sh → List SV → Option (IT × Tm)
  | .int it, [s] => some (it, s.tm)
  | .bool, [s] => some (⟨false, 1⟩, s.tm)
  | .ptr, [s] => some (⟨false, 64⟩, s.tm)
  | _, _ => none

theorem ptr_int {θ : Env} {a : Tm} {p : W64} (h : eval θ a = p) : IsInt ⟨false, 64⟩ θ a (p.toNat : Int) := by
  refine ⟨?_, ?_⟩
  · rw [fits_iff]; unfold IT.lo IT.hi; simp only [Bool.false_eq_true, ite_false, Int.reducePow]; have := p.isLt; omega
  · rw [h]; simp only [canon, ite_true]; rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem scal_ok {θ : Env} {sh : Sh} {x : Val} {ss : List SV} {it : IT} {a : Tm} (hx : Is θ sh x ss)
    (h : scal sh ss = some (it, a)) : IsInt it θ a x.toInt ∧ Any it := by
  cases sh with
  | int it =>
    obtain ⟨z, a, rfl, rfl, hi, hn⟩ := hx
    cases h
    exact ⟨hi, .inr hn⟩
  | bool =>
    obtain ⟨b, a, rfl, rfl, e⟩ := hx
    cases h
    exact ⟨bit_is e, .inl rfl⟩
  | ptr =>
    obtain ⟨p, a, rfl, rfl, e⟩ := hx
    cases h
    exact ⟨ptr_int e, .inr (by decide)⟩
  | fat => obtain ⟨p, n, a, b, rfl, rfl, e⟩ := hx; cases h
  | code => obtain ⟨p, n, a, b, rfl, rfl, e⟩ := hx; cases h

def word : Sh → List SV → Option Tm
  | .int it, [s] => some (if it.bits = 64 then s.tm else ext it.signed s.tm)
  | .ptr, [s] => some s.tm
  | .fat, [s, _] => some s.tm
  | .code, [s, _] => some s.tm
  | _, _ => none

theorem word_ok {θ : Env} {sh : Sh} {x : Val} {ss : List SV} {a : Tm} (hx : Is θ sh x ss) (h : word sh ss = some a) :
    eval θ a = x.word := by
  cases sh with
  | int it =>
    obtain ⟨z, a, rfl, rfl, hi, hn⟩ := hx
    cases h
    simp only [Val.word, Val.toInt]
    split
    · rename_i e
      rw [hi.ev, e]; rfl
    · rename_i e
      exact ext_ok e hn hi
  | bool => obtain ⟨b, a, rfl, rfl, e⟩ := hx; cases h
  | ptr => obtain ⟨p, a, rfl, rfl, e⟩ := hx; cases h; exact e
  | fat => obtain ⟨p, n, a, b, rfl, rfl, e, _⟩ := hx; cases h; exact e
  | code => obtain ⟨p, n, a, b, rfl, rfl, e, _⟩ := hx; cases h; exact e

def cond : Sh → List SV → Option Tm
  | .bool, [s] => some s.tm
  | _, _ => none

theorem cond_ok {θ : Env} {sh : Sh} {x : Val} {ss : List SV} {a : Tm} (hx : Is θ sh x ss) (h : cond sh ss = some a) :
    eval θ a ≠ 0 ↔ x.isTrue = true := by
  cases sh with
  | bool => obtain ⟨b, a, rfl, rfl, e⟩ := hx; cases h; rw [e, b2_ne]; rfl
  | int it => cases ss <;> cases h
  | ptr => cases ss <;> cases h
  | fat => cases ss <;> cases h
  | code => cases ss <;> cases h

end WasmLeaf
