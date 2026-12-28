import Wasm.Step

set_option autoImplicit false

namespace WasmLeaf

open Wasm (IntTy IntRel IntUn IntBin LoadOp Memory Value ValTy)

abbrev W64 := BitVec 64

def lo (x : W64) : BitVec 32 := x.setWidth 32
def up (x : BitVec 32) : W64 := x.setWidth 64
def b2 (b : Bool) : W64 := if b then 1 else 0

theorem lo_up (x : BitVec 32) : lo (up x) = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [lo, up, BitVec.toNat_setWidth]
  have := x.isLt
  omega

theorem lo_toNat (x : W64) : (lo x).toNat = x.toNat % 2 ^ 32 := by simp [lo]
theorem up_toNat (x : BitVec 32) : (up x).toNat = x.toNat := by
  simp only [up, BitVec.toNat_setWidth]
  have := x.isLt
  omega

theorem up_inj {x y : BitVec 32} (h : up x = up y) : x = y := by rw [← lo_up x, h, lo_up]
theorem up_zero {x : BitVec 32} : up x = 0 ↔ x = 0 := ⟨fun h => up_inj (h.trans rfl), fun h => by rw [h]; rfl⟩
theorem b2_ne {b : Bool} : b2 b ≠ 0 ↔ b = true := by cases b <;> simp [b2]
theorem b2_zero {b : Bool} : b2 b = 0 ↔ b = false := by cases b <;> simp [b2]
theorem lo_b2 (b : Bool) : lo (b2 b) = if b then 1 else 0 := by cases b <;> rfl
theorem up_lo_b2 (b : Bool) : up (lo (b2 b)) = b2 b := by cases b <;> rfl

def tot {w : Nat} (op : IntBin) (a b : BitVec w) : BitVec w :=
  match op.eval a b with | .ok v => v | .error _ => 0

def binV (t : IntTy) (op : IntBin) (x y : W64) : W64 :=
  match t with | .i32 => up (tot op (lo x) (lo y)) | .i64 => tot op x y

def relV (t : IntTy) (op : IntRel) (x y : W64) : W64 :=
  match t with | .i32 => b2 (op.eval (lo x) (lo y)) | .i64 => b2 (op.eval x y)

def unV (t : IntTy) (op : IntUn) (x : W64) : W64 :=
  match t with | .i32 => up (op.eval (lo x)) | .i64 => op.eval x

def sextV (n : Nat) (x : W64) : W64 := (x.setWidth n).signExtend 64

def bitsV : Value → W64
  | .i32 x => up x | .i64 x => x | .f32 x => up x | .f64 x => x | .v128 x => x.setWidth 64

def loadV (op : LoadOp) (m : Memory) (a : Nat) : W64 := bitsV (op.value (Ir.nat (m.slice a op.bytes)))

inductive Tm
  | atom (n : Nat)
  | const (v : W64)
  | bin (t : IntTy) (op : IntBin) (a b : Tm)
  | rel (t : IntTy) (op : IntRel) (a b : Tm)
  | un (t : IntTy) (op : IntUn) (a : Tm)
  | low (a : Tm)
  | sext (n : Nat) (a : Tm)
  | load (op : LoadOp) (ver : Nat) (a : Tm)
  | ite (c a b : Tm)
deriving DecidableEq, Repr, Inhabited

def Tm.left : Tm → Nat → Nat
  | _, 0 => 0
  | .atom _, n + 1 | .const _, n + 1 => n
  | .bin _ _ a b, n + 1 | .rel _ _ a b, n + 1 => b.left (a.left n)
  | .un _ _ a, n + 1 | .low a, n + 1 | .sext _ a, n + 1 | .load _ _ a, n + 1 => a.left n
  | .ite c a b, n + 1 => b.left (a.left (c.left n))

structure Env where
  atom : Nat → W64
  mem : Nat → Memory

def eval (θ : Env) : Tm → W64
  | .atom n => θ.atom n
  | .const v => v
  | .bin t op a b => binV t op (eval θ a) (eval θ b)
  | .rel t op a b => relV t op (eval θ a) (eval θ b)
  | .un t op a => unV t op (eval θ a)
  | .low a => up (lo (eval θ a))
  | .sext n a => sextV n (eval θ a)
  | .load op v a => loadV op (θ.mem v) (eval θ a).toNat
  | .ite c a b => if eval θ c = 0 then eval θ b else eval θ a

structure SV where
  ty : ValTy
  tm : Tm
deriving DecidableEq, Repr, Inhabited

def slender (l : List SV) (env : List (List SV)) : Bool :=
  0 < (l :: env).foldl (fun n vs => vs.foldl (fun n v => v.tm.left n) n) 60000

def val (θ : Env) (s : SV) : Value :=
  match s.ty with
  | .i32 => .i32 (lo (eval θ s.tm))
  | .i64 => .i64 (eval θ s.tm)
  | .f32 => .f32 (lo (eval θ s.tm))
  | .f64 => .f64 (eval θ s.tm)
  | .v128 => .v128 ((eval θ s.tm).setWidth 128)

def is32 : Tm → Bool
  | .const v => decide (v.toNat < 2 ^ 32)
  | .bin .i32 _ _ _ => true
  | .rel _ _ _ _ => true
  | .un .i32 _ _ => true
  | .low _ => true
  | .load op _ _ => match op with | .i64 | .f64 => false | _ => true
  | .ite _ a b => is32 a && is32 b
  | _ => false

theorem up_lo_small {x : W64} (h : x.toNat < 2 ^ 32) : up (lo x) = x := by
  apply BitVec.eq_of_toNat_eq
  rw [up_toNat, lo_toNat]
  omega

theorem is32_eval (θ : Env) : ∀ t : Tm, is32 t = true → up (lo (eval θ t)) = eval θ t := by
  intro t
  induction t with
  | atom n => intro h; cases h
  | const v => intro h; exact up_lo_small (of_decide_eq_true h)
  | bin t op a b _ _ =>
    intro h
    cases t with
    | i32 => simp only [eval, binV, lo_up]
    | i64 => cases h
  | rel t op a b _ _ => intro _; cases t <;> simp only [eval, relV, up_lo_b2]
  | un t op a _ =>
    intro h
    cases t with
    | i32 => simp only [eval, unV, lo_up]
    | i64 => cases h
  | low a _ => intro _; simp only [eval, lo_up]
  | sext n a _ => intro h; cases h
  | load op v a _ =>
    intro h
    cases op <;> first
      | (simp only [eval, loadV, LoadOp.value, bitsV, lo_up]; done)
      | (simp only [is32, Bool.false_eq_true] at h)
  | ite c a b _ ha hb =>
    intro h
    simp only [is32, Bool.and_eq_true] at h
    simp only [eval]
    split
    · exact hb h.2
    · exact ha h.1

def isBool : Tm → Bool
  | .const v => decide (v.toNat ≤ 1)
  | .rel _ _ _ _ => true
  | .bin .i32 .and a b => (isBool a && isBool b) || decide (b = .const 1)
  | .bin .i32 .or a b | .bin .i32 .xor a b => isBool a && isBool b
  | .ite _ a b => isBool a && isBool b
  | _ => false

theorem two_cases {x : W64} (h : x.toNat ≤ 1) : x = 0 ∨ x = 1 := by
  have : x.toNat = 0 ∨ x.toNat = 1 := by omega
  rcases this with h | h
  · exact .inl (BitVec.eq_of_toNat_eq h)
  · exact .inr (BitVec.eq_of_toNat_eq h)

theorem isBool_eval (θ : Env) : ∀ t : Tm, isBool t = true → eval θ t = 0 ∨ eval θ t = 1 := by
  intro t
  induction t with
  | const v => intro h; exact two_cases (of_decide_eq_true h)
  | rel t op a b _ _ => intro _; cases t <;> simp only [eval, relV, b2] <;> split <;> simp
  | bin t op a b ha hb =>
    intro h
    cases t with
    | i64 => cases h
    | i32 =>
      cases op <;> first | cases h | skip
      case and =>
        simp only [isBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with h | h
        · simp only [eval, binV]
          rcases ha h.1 with e | e <;> rcases hb h.2 with e' | e' <;> rw [e, e'] <;> decide
        · subst h
          refine two_cases ?_
          show (up (lo (eval θ a) &&& lo 1)).toNat ≤ 1
          rw [up_toNat, BitVec.toNat_and]
          exact Nat.le_trans Nat.and_le_right (by decide)
      all_goals
        simp only [isBool, Bool.and_eq_true] at h
        simp only [eval, binV]
        rcases ha h.1 with e | e <;> rcases hb h.2 with e' | e' <;> rw [e, e'] <;> decide
  | ite c a b _ ha hb =>
    intro h
    simp only [isBool, Bool.and_eq_true] at h
    simp only [eval]
    split
    · exact hb h.2
    · exact ha h.1
  | _ => intro h; cases h

def pow2? (v : W64) : Option Nat := (List.range 64).find? fun k => v == BitVec.ofNat 64 (2 ^ k)

theorem pow2_some {v : W64} {k : Nat} (h : pow2? v = some k) : k < 64 ∧ v = BitVec.ofNat 64 (2 ^ k) := by
  unfold pow2? at h
  have h1 := List.find?_some h
  have h2 := List.mem_of_find?_eq_some h
  exact ⟨List.mem_range.mp h2, by simpa using h1⟩

def mkLow : Tm → Tm
  | .const v => .const (up (lo v))
  | .bin .i64 .add a b => .bin .i32 .add (mkLow a) (mkLow b)
  | .bin .i64 .sub a b => .bin .i32 .sub (mkLow a) (mkLow b)
  | .bin .i64 .mul a b => .bin .i32 .mul (mkLow a) (mkLow b)
  | .bin .i64 .and a b => .bin .i32 .and (mkLow a) (mkLow b)
  | .bin .i64 .or a b => .bin .i32 .or (mkLow a) (mkLow b)
  | .bin .i64 .xor a b => .bin .i32 .xor (mkLow a) (mkLow b)
  | .bin .i64 .shl a (.const k) =>
    if k.toNat < 32 then .bin .i32 .shl (mkLow a) (.const k) else .low (.bin .i64 .shl a (.const k))
  | .sext 32 a => if is32 a then a else .low a
  | t => if is32 t then t else .low t

theorem lo_add (x y : W64) : lo (x + y) = lo x + lo y := BitVec.setWidth_add x y (by omega)
theorem lo_mul (x y : W64) : lo (x * y) = lo x * lo y := BitVec.setWidth_mul x y (by omega)
theorem lo_sub (x y : W64) : lo (x - y) = lo x - lo y := by
  apply BitVec.eq_of_toNat_eq
  simp only [lo, BitVec.toNat_setWidth, BitVec.toNat_sub]
  have := x.isLt
  have := y.isLt
  omega
theorem lo_shl (x : W64) {k : Nat} : lo (x <<< k) = lo x <<< k := by
  apply BitVec.eq_of_toNat_eq
  simp only [lo, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reducePow]
  rw [Nat.mod_mod_of_dvd _ (by decide), Nat.mod_mul_mod]

theorem lo_sext32 (x : W64) : lo (sextV 32 x) = lo x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [lo, sextV, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and, ite_true]
  simp [show i < 64 by omega]

theorem small_mod {k n : Nat} (h : k < n) : k % n = k := Nat.mod_eq_of_lt h

theorem mkLow_eval (θ : Env) (t : Tm) : eval θ (mkLow t) = up (lo (eval θ t)) := by
  induction t using mkLow.induct with
  | case1 v => rfl
  | case2 a b ha hb => simp only [mkLow, eval, binV, tot, IntBin.eval, ha, hb, lo_up, lo_add]
  | case3 a b ha hb => simp only [mkLow, eval, binV, tot, IntBin.eval, ha, hb, lo_up, lo_sub]
  | case4 a b ha hb => simp only [mkLow, eval, binV, tot, IntBin.eval, ha, hb, lo_up, lo_mul]
  | case5 a b ha hb => simp only [mkLow, eval, binV, tot, IntBin.eval, ha, hb, lo_up]; simp [lo]
  | case6 a b ha hb => simp only [mkLow, eval, binV, tot, IntBin.eval, ha, hb, lo_up]; simp [lo]
  | case7 a b ha hb => simp only [mkLow, eval, binV, tot, IntBin.eval, ha, hb, lo_up]; simp [lo]
  | case8 a k h ha =>
    simp only [mkLow, h, ite_true, eval, binV, tot, IntBin.eval, ha, lo_up, lo_shl]
    rw [lo_toNat, Nat.mod_mod_of_dvd _ (by decide), small_mod h, small_mod (show k.toNat < 64 by omega)]
  | case9 a k h => simp only [mkLow, h, ite_false, eval]
  | case10 a h => simp only [mkLow, h, ite_true, eval, lo_sext32]; exact (is32_eval θ a h).symm
  | case11 a h => simp only [mkLow, h, eval, lo_sext32]; rfl
  | case12 t h1 h2 h3 h4 h5 h6 h7 h8 h9 h => rw [mkLow.eq_def]; split <;> simp_all [is32_eval]
  | case13 t h1 h2 h3 h4 h5 h6 h7 h8 h9 h => rw [mkLow.eq_def]; split <;> simp_all [eval]

end WasmLeaf
