import IrCode.Wp
import Checked.W128
set_option autoImplicit false

namespace Ir.Code

open Checked (W128)

def word (x : UInt64) : Val := .int (x.toNat : Int)
def w128 (a : W128) : Val := .agg [word a.hi, word a.lo]

def keys (B : Tables) (tys : List (Option Ty)) : List Key :=
  tys.map fun u => match u with | some u => B.types.key u | none => .int true .w64

def exactOp (B : Tables) (op : Op) (ty : Option Ty) (tys : List (Option Ty)) : Bool :=
  !B.types.param op (ty.getD 0) (keys B tys)

def keyAt (B : Tables) (t : Option Ty) : Key := B.types.key (t.getD 0)

section
variable {F : Fixed} {B : Tables} {m : Mem} {fill : Raw} {ty : Option Ty} {tys : List (Option Ty)} {as : List Val}

theorem not_param {op : Op} (h : exactOp B op ty tys = true) : ¬ B.types.param op (ty.getD 0) (keys B tys) = true := by
  simpa [exactOp] using h

theorem act_total {o : Total} (h : exactOp B (.total o) ty tys = true) : act F B m fill (.total o) ty tys as =
    .val (some (o.run B.types (ty.getD 0) ((tys.getD 0 none).getD 0) (as.getD 0 (.int 0)) (as.getD 1 (.int 0)))) m :=
  ite_eq_right (not_param h)

theorem act_cast {c : Cast} (h : exactOp B (.cast c) ty tys = true) : act F B m fill (.cast c) ty tys as =
    .val (some (c.run B.types (ty.getD 0) (as.getD 0 (.int 0)))) m :=
  ite_eq_right (not_param h)

def Res.act (k : Key) (m : Mem) : Res → Act | .ok z => .val (some (k.val z)) m | .trap k => .trap k

theorem act_arith {o : Arith} (h : exactOp B (.arith o) ty tys = true) : act F B m fill (.arith o) ty tys as =
    Res.act (keyAt B ty) m (o.run (keyAt B ty).it (as.getD 0 (.int 0)).toInt (as.getD 1 (.int 0)).toInt) := by
  refine (ite_eq_right (not_param h)).trans ?_
  show (match _ with | Res.ok z => _ | Res.trap k => _) = _
  unfold keyAt
  cases o.run (B.types.key (ty.getD 0)).it (as.getD 0 (.int 0)).toInt (as.getD 1 (.int 0)).toInt <;> rfl

theorem act_make : act F B m fill .make ty tys as = .val (some (.agg as)) m := rfl

theorem act_call {f : FnId} : act F B m fill (.call f) ty tys as = .call f as false := rfl

theorem act_enumMake {v : Nat} : act F B m fill (.enumMake v) ty tys as = .val (some (.enm v as)) m := rfl

theorem act_enumTag {v : Nat} {vs : List Val} : act F B m fill .enumTag ty tys [.enm v vs] = .val (some (.int (v : Int))) m := rfl

theorem act_enumGet {v f : Nat} {vs : List Val} : act F B m fill (.enumGet v f) ty tys [.enm v vs] =
    match vs[f]? with | some x => .val (some x) m | none => .wrong .stuck := ite_eq_left rfl

theorem tag_zero : (((0 : Nat) : Int) == 0) = true := rfl
theorem tag_one : (((1 : Nat) : Int) == 0) = false := rfl

theorem act_get {vs : List Val} {i : Int} : act F B m fill .get ty tys [.agg vs, .int i] =
    match vs[i.toNat]? with | some v => .val (some v) m | none => .trap .bounds := rfl

end

theorem opnd_int {F : Fixed} {B : Tables} {e : Env} {z : Int} {t : Ty} : Ir.opnd F B e (.int z (some t)) = (B.types.key t).val z := rfl

section
variable {T : Types} {t u : Ty} {x y : UInt64} {m : Mem}

theorem val64 (z : Int) (h : 0 ≤ z ∧ z < 2 ^ 64) : Key.val (.int false .w64) z = word (UInt64.ofNat z.toNat) := by
  show Val.int z = Val.int _
  rw [UInt64.toNat_ofNat']
  congr 1
  omega

theorem val32 (z : Int) : Key.val (.int false .w32) z = .int z := rfl
theorem val8 (z : Int) : Key.val (.int false .w8) z = .int z := rfl
theorem valSize (z : Int) : Key.val (.int false .size) z = .int z := rfl
theorem valBool (z : Int) : Key.val .bool z = .bool (z != 0) := rfl

theorem wrap64 (z : Int) (n : UInt64) (h : (n.toNat : Int) = z % 2 ^ 64) : (IT.mk false 64).wrap z = n.toNat := by
  unfold IT.wrap IT.rep
  simp only [Bool.false_eq_true, false_and, ite_false, Nat.reducePow]
  omega

theorem run_add (h : T.key t = .int false .w64) : Total.run T t u .addWrap (word x) (word y) = word (x + y) := by
  show (T.key t).val ((T.key t).it.wrap ((x.toNat : Int) + (y.toNat : Int))) = _
  rw [h]
  show Val.int ((IT.mk false 64).wrap _) = Val.int _
  rw [wrap64 _ (x + y)]
  rw [UInt64.toNat_add]
  omega

theorem run_not (h : T.key t = .int false .w64) (b : Val) : Total.run T t u .not (word x) b = word (~~~x) := by
  show (T.key t).val ((T.key t).it.wrap (2 ^ (T.key t).it.bits - 1 - ((T.key t).it.rep x.toNat : Int))) = _
  rw [h]
  show Val.int ((IT.mk false 64).wrap (2 ^ 64 - 1 - (((IT.mk false 64).rep x.toNat : Nat) : Int))) = Val.int _
  have := x.toNat_lt
  have e : (IT.mk false 64).rep x.toNat = x.toNat := by
    unfold IT.rep
    simp only [Nat.reducePow]
    omega
  rw [e, wrap64 _ (~~~x)]
  rw [UInt64.toNat_not]
  simp only [UInt64.size, Nat.reducePow] at *
  omega

theorem run_lt (h : T.key t = .bool) : Total.run T t u .lt (word x) (word y) = .bool (decide (x < y)) := by
  show (T.key t).val (if (x.toNat : Int) < (y.toNat : Int) then 1 else 0) = _
  rw [h]
  have : x < y ↔ (x.toNat : Int) < (y.toNat : Int) := by rw [UInt64.lt_iff_toNat_lt]; omega
  by_cases k : x < y
  · rw [ite_eq_left (this.mp k), decide_eq_true k]; rfl
  · rw [ite_eq_right (mt this.mpr k), decide_eq_false k]; rfl

theorem word_same : (word x).same (word y) = (x == y) := by
  show ((x.toNat : Int) == (y.toNat : Int)) = _
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← UInt64.toNat_inj]
  omega

theorem run_bool_not (h : T.key t = .bool) (a : Bool) (b : Val) : Total.run T t u .not (.bool a) b = .bool (!a) := by
  show (T.key t).val ((T.key t).it.wrap (2 ^ (T.key t).it.bits - 1 - ((T.key t).it.rep (if a then 1 else 0) : Int))) = _
  rw [h]
  cases a <;> rfl

theorem amount64 (k : Nat) (h : k < 64) : (IT.mk false 64).amount (k : Int) = some k := by
  unfold IT.amount
  rw [ite_eq_left ⟨by omega, by dsimp only; omega⟩, Int.toNat_natCast]

theorem not_amount64 (k : Nat) (h : ¬ k < 64) : (IT.mk false 64).amount (k : Int) = none := by
  unfold IT.amount
  exact ite_eq_right fun e => h (by have := e.2; dsimp only at this; omega)

theorem do_shr (k : UInt64) : Res.act (.int false .w64) m (Arith.run (Key.int false .w64).it .shr (word x).toInt (word k).toInt) =
    if k.toNat < 64 then .val (some (word (x >>> k))) m else .trap .overflow := by
  show Res.act _ m (match (IT.mk false 64).amount (k.toNat : Int) with | some k => Res.ok ((x.toNat : Int) / 2 ^ k) | none => .trap .overflow) = _
  by_cases h : k.toNat < 64
  · rw [amount64 _ h, ite_eq_left h]
    show Act.val (some (Val.int _)) m = Act.val (some (Val.int _)) m
    rw [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt h, Nat.shiftRight_eq_div_pow]
    simp
  · rw [not_amount64 _ h, ite_eq_right h]; rfl

theorem do_shl (k : UInt64) : Res.act (.int false .w64) m (Arith.run (Key.int false .w64).it .shl (word x).toInt (word k).toInt) =
    if k.toNat < 64 then .val (some (word (x <<< k))) m else .trap .overflow := by
  show Res.act _ m (match (IT.mk false 64).amount (k.toNat : Int) with
    | some j => Res.ok ((IT.mk false 64).wrap ((x.toNat : Int) * 2 ^ j)) | none => .trap .overflow) = _
  by_cases h : k.toNat < 64
  · rw [amount64 _ h, ite_eq_left h]
    show Act.val (some (Val.int _)) m = Act.val (some (Val.int _)) m
    rw [wrap64 _ (x <<< k)]
    rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt h, Nat.shiftLeft_eq]
    simp
  · rw [not_amount64 _ h, ite_eq_right h]; rfl

theorem do_sub : Res.act (.int false .w64) m (Arith.run (Key.int false .w64).it .sub (word x).toInt (word y).toInt) =
    if y ≤ x then .val (some (word (x - y))) m else .trap .overflow := by
  show Res.act _ m ((IT.mk false 64).keep ((x.toNat : Int) - (y.toNat : Int))) = _
  have h1 := x.toNat_lt
  have h2 := y.toNat_lt
  unfold IT.keep IT.fits
  by_cases h : y ≤ x
  · rw [ite_eq_left h]
    have h' := UInt64.le_iff_toNat_le.mp h
    rw [ite_eq_left (by simp [IT.lo, IT.hi]; omega)]
    show Act.val (some (Val.int _)) m = Act.val (some (Val.int _)) m
    rw [UInt64.toNat_sub_of_le _ _ h]
    congr 3
    omega
  · rw [ite_eq_right h]
    have h' := mt UInt64.le_iff_toNat_le.mpr h
    rw [ite_eq_right (by simp [IT.lo, IT.hi]; omega)]
    rfl

theorem do_sub32 (a b : Int) : Res.act (.int false .w32) m (Arith.run (Key.int false .w32).it .sub (Val.int a).toInt (Val.int b).toInt) =
    if b ≤ a ∧ a - b < 2 ^ 32 then .val (some (.int (a - b))) m else .trap .overflow := by
  show Res.act _ m ((IT.mk false 32).keep (a - b)) = _
  unfold IT.keep IT.fits
  by_cases h : b ≤ a ∧ a - b < 2 ^ 32
  · rw [ite_eq_left h, ite_eq_left (by simp [IT.lo, IT.hi]; omega)]; rfl
  · rw [ite_eq_right h, ite_eq_right (by simp [IT.lo, IT.hi]; omega)]; rfl

theorem cast64 (h : T.key t = .int false .w64) (n : Nat) : Cast.run T t .exact (.int (n : Int)) = word (UInt64.ofNat n) := by
  unfold Cast.run
  rw [h]
  show Val.int ((IT.mk false 64).wrap n) = Val.int _
  rw [wrap64 _ (UInt64.ofNat n)]
  rw [UInt64.toNat_ofNat']
  omega

def wideKeys (T : Types) (t u : Ty) : Bool := match T.key t with
  | .tuple [h, l] => T.key h == .int false .w64 && T.key l == .int false .w64 && T.key u == .int false .w64
  | _ => false

theorem run_wide (h : wideKeys T t u = true) : Total.run T t u .mulWide (word x) (word y) =
    .agg [word (Checked.W128.mulWide x y).1, word (Checked.W128.mulWide x y).2] := by
  unfold wideKeys at h
  unfold Total.run
  dsimp only
  split at h
  · rename_i a b hk
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨ha, hb⟩, hu⟩ := h
    rw [hk]
    dsimp only
    rw [ha, hb, hu]
    have h1 := Checked.W128.mulWide_fst x y
    have h2 := Checked.W128.mulWide_snd x y
    have h3 := (Checked.W128.mulWide x y).1.toNat_lt
    show Val.agg [.int ((IT.mk false 64).wrap ((x.toNat : Int) * y.toNat / 2 ^ 64)), .int ((IT.mk false 64).wrap ((x.toNat : Int) * y.toNat))] = _
    rw [wrap64 _ (Checked.W128.mulWide x y).1, wrap64 _ (Checked.W128.mulWide x y).2]
    · rfl
    · rw [h2]; simp
    · rw [Int.emod_eq_of_lt] <;> rw [h1] at * <;> omega
  · cases h

theorem cast_wrap (h : T.key t = .int true .w64) : Cast.run T t .wrap (word x) = .int (Checked.W128.sgn64 x) := by
  show (T.key t).val ((T.key t).it.wrap x.toNat) = _
  rw [h]
  show Val.int ((IT.mk true 64).wrap x.toNat) = _
  have := x.toNat_lt
  unfold IT.wrap IT.rep Checked.W128.sgn64
  simp only [Nat.reducePow, true_and, Nat.reduceSub]
  congr 1
  split <;> split <;> omega

theorem run_lt_int (h : T.key t = .bool) (a b : Int) : Total.run T t u .lt (.int a) (.int b) = .bool (decide (a < b)) := by
  show (T.key t).val (if a < b then 1 else 0) = _
  rw [h]
  by_cases k : a < b
  · rw [ite_eq_left k, decide_eq_true k]; rfl
  · rw [ite_eq_right k, decide_eq_false k]; rfl

theorem run_ge_int (h : T.key t = .bool) (a b : Int) : Total.run T t u .ge (.int a) (.int b) = .bool (decide (b ≤ a)) := by
  show (T.key t).val (if b ≤ a then 1 else 0) = _
  rw [h]
  by_cases k : b ≤ a
  · rw [ite_eq_left k, decide_eq_true k]; rfl
  · rw [ite_eq_right k, decide_eq_false k]; rfl

theorem int_same (a b : Int) : (Val.int a).same (.int b) = (a == b) := rfl
theorem bool_same (a b : Bool) : (Val.bool a).same (.bool b) = (a == b) := by cases a <;> cases b <;> rfl

theorem run_eq (a b : Val) : Total.run T t u .eq a b = .bool (a.same b) := rfl
theorem run_ne (a b : Val) : Total.run T t u .ne a b = .bool (!a.same b) := rfl

end
end Ir.Code
