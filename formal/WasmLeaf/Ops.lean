import WasmLeaf.Shape
import WasmLeaf.Rot

set_option autoImplicit false

namespace WasmLeaf

open Wasm (IntTy IntRel IntUn IntBin LoadOp Memory Value ValTy)
open Ir (IT Types Ty Val Key Op Act)

theorem kind_int {T : Types} {t : Ty} {it : IT} (h : kind T t = some (.int it)) :
    (T.key t).it = it ∧ Size it.bits ∧ ∀ z, (T.key t).val z = .int z := by
  unfold kind at h
  split at h <;> first | (cases h; done) | skip
  · rename_i s w hk; cases h; rw [hk]; exact ⟨rfl, bits_size w, fun _ => rfl⟩
  · rename_i hk; cases h; rw [hk]; exact ⟨rfl, by decide, fun _ => rfl⟩
  all_goals (split at h <;> cases h)

theorem kind_bool {T : Types} {t : Ty} (h : kind T t = some .bool) : T.key t = .bool := by
  unfold kind at h
  split at h <;> first | (cases h; done) | skip
  · rename_i hk; exact hk
  all_goals (split at h <;> cases h)

def bitOp : Ir.Total → Option IntBin
  | .and => some .and | .or => some .or | .xor => some .xor | _ => none

def lift (s : Bool) (n : Nat) (v : BitVec n) : W64 :=
  if n = 64 then v.setWidth 64 else up (if s then v.signExtend 32 else v.setWidth 32)

theorem fits_toInt {s : Bool} {n : Nat} {z : Int} (h : Size n) (hz : (IT.mk s n).fits z = true) :
    z = if s then (BitVec.ofInt n z).toInt else ((BitVec.ofInt n z).toNat : Int) := by
  rw [fits_iff] at hz
  unfold IT.lo IT.hi at hz
  cases s
  · simp only [Bool.false_eq_true, ite_false, BitVec.toNat_ofInt] at hz ⊢
    rcases h with rfl | rfl | rfl | rfl <;> simp at hz ⊢ <;> omega
  · simp only [ite_true, BitVec.toInt_ofInt, Int.bmod_def] at hz ⊢
    rcases h with rfl | rfl | rfl | rfl <;> simp at hz ⊢ <;> omega

theorem canon_lift {s : Bool} {n : Nat} {z : Int} (h : Size n) (hz : (IT.mk s n).fits z = true) :
    canon n z = lift s n (BitVec.ofInt n z) := by
  have e := fits_toInt h hz
  unfold canon lift
  by_cases h64 : n = 64
  · subst h64
    simp only [ite_true, BitVec.setWidth_eq]
  · simp only [h64, ite_false]
    congr 1
    cases s
    · simp only [Bool.false_eq_true, ite_false] at e ⊢
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
      generalize (BitVec.ofInt n z).toNat = k at e
      omega
    · simp only [ite_true] at e ⊢
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_signExtend, BitVec.toInt_ofInt, e]
      generalize hk : BitVec.ofInt n z = k at *
      have hle : min 32 n = n := by rcases h with rfl | rfl | rfl | rfl <;> first | rfl | (exact absurd rfl h64)
      rw [hle, BitVec.ofInt_toInt]
      have h1 := BitVec.toInt_bmod_cancel k
      rw [h1]
      have h2 := BitVec.toInt_lt (x := k)
      have h3 := BitVec.le_toInt (x := k)
      rw [Int.bmod_def]
      rcases h with rfl | rfl | rfl | rfl <;> first | (exact absurd rfl h64) | (simp at h2 h3 ⊢; omega)

theorem ofInt_wrap (it : IT) (z : Int) : BitVec.ofInt it.bits (it.wrap z) = BitVec.ofInt it.bits z := by
  obtain ⟨k, e⟩ := wrap_cong it z
  rw [e, ofInt_shift]

theorem ofInt_rep (n : Nat) (s : Bool) (z : Int) : BitVec.ofNat n ((IT.mk s n).rep z) = BitVec.ofInt n z := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  unfold IT.rep
  dsimp only
  apply Nat.mod_eq_of_lt
  have hp := Nat.two_pow_pos n
  have := Int.emod_lt_of_pos z (show (0 : Int) < (2 ^ n : Nat) by omega)
  have := Int.emod_nonneg z (show ((2 ^ n : Nat) : Int) ≠ 0 by omega)
  omega

theorem lift_bit {op : IntBin} (h : op = .and ∨ op = .or ∨ op = .xor) (s : Bool) (n : Nat) (x y : BitVec n) :
    binV (wd n) op (lift s n x) (lift s n y) = lift s n (tot op x y) := by
  unfold wd lift
  by_cases h64 : n = 64
  · subst h64
    rcases h with rfl | rfl | rfl <;> simp [binV, tot, IntBin.eval]
  · simp only [h64, ite_false, binV, lo_up]
    rcases h with rfl | rfl | rfl <;> cases s <;>
      simp only [tot, IntBin.eval, Bool.false_eq_true, ite_false, ite_true, BitVec.signExtend_and, BitVec.signExtend_or,
        BitVec.signExtend_xor, BitVec.setWidth_and, BitVec.setWidth_or, BitVec.setWidth_xor]

theorem bit_ok {it : IT} {θ : Env} {o : Ir.Total} {op : IntBin} {a b : Tm} {x y : Int} (hn : Size it.bits)
    (ha : IsInt it θ a x) (hb : IsInt it θ b y) (h : bitOp o = some op) :
    IsInt it θ (mkBin (wd it.bits) op a b) (o.int it x y) := by
  obtain ⟨s, n⟩ := it
  have hop : op = .and ∨ op = .or ∨ op = .xor := by unfold bitOp at h; split at h <;> cases h <;> simp
  have key : ∃ z, o.int ⟨s, n⟩ x y = IT.wrap ⟨s, n⟩ z ∧ BitVec.ofInt n z = tot op (BitVec.ofInt n x) (BitVec.ofInt n y) := by
    unfold bitOp at h
    split at h <;> cases h
    · refine ⟨_, rfl, ?_⟩
      rw [BitVec.ofInt_natCast]
      simp only [tot, IntBin.eval]
      rw [← ofInt_rep n s x, ← ofInt_rep n s y]
      exact BitVec.ofNat_and
    · refine ⟨_, rfl, ?_⟩
      rw [BitVec.ofInt_natCast]
      simp only [tot, IntBin.eval]
      rw [← ofInt_rep n s x, ← ofInt_rep n s y]
      exact BitVec.ofNat_or
    · refine ⟨_, rfl, ?_⟩
      rw [BitVec.ofInt_natCast]
      simp only [tot, IntBin.eval]
      rw [← ofInt_rep n s x, ← ofInt_rep n s y]
      exact BitVec.ofNat_xor
  obtain ⟨z, e1, e2⟩ := key
  rw [e1]
  have hf := wrap_fits (it := ⟨s, n⟩) hn z
  refine ⟨hf, ?_⟩
  rw [mkBin_eval, ha.ev, hb.ev]
  dsimp only at hn ⊢
  rw [canon_lift hn ha.fits, canon_lift hn hb.fits, canon_lift hn hf, lift_bit hop, ← e2]
  exact congrArg _ (ofInt_wrap ⟨s, n⟩ z).symm

theorem not_ok {it : IT} {θ : Env} {a : Tm} {x : Int} (hn : Size it.bits) (ha : IsInt it θ a x) :
    IsInt it θ (norm it (mkBin (wd it.bits) .xor a (.const (canon it.bits (-1))))) (Ir.Total.int it .not x 0) := by
  have e : Ir.Total.int it .not x 0 = it.wrap (-1 - x) := by
    unfold Ir.Total.int
    dsimp only
    apply wrap_congr
    unfold IT.rep
    rcases hn with e | e | e | e <;> rw [e] <;> simp <;> omega
  rw [e]
  refine norm_ok hn ?_
  rw [mkBin_eval, ha.ev]
  have hx : ∀ w : Nat, BitVec.ofInt w x ^^^ BitVec.ofInt w (-1) = BitVec.ofInt w (-1 - x) := by
    intro w
    have h1 : BitVec.ofInt w (-1) = BitVec.allOnes w := by rw [BitVec.ofInt_neg, ← BitVec.neg_one_eq_allOnes]; rfl
    rw [h1, BitVec.xor_allOnes, show (-1 - x : Int) = -x - 1 by omega, ofInt_sub', BitVec.ofInt_neg, BitVec.not_eq_neg_add]
    rfl
  by_cases h64 : it.bits = 64
  · simp only [wd, h64, ite_true, binV, tot, IntBin.eval, eval, canon, hx]
  · simp only [wd, h64, ite_false, binV, tot, IntBin.eval, eval, canon, lo_up, hx]

inductive Sort' | none | one (sh : Sh)
deriving DecidableEq, Repr

def IsO (θ : Env) : Option Sh → Option Val → List SV → Prop
  | none, v, _ => v = none
  | some sh, v, ss => ∃ x, v = some x ∧ Is θ sh x ss

abbrev Arg := Sh × List SV

def Ars (θ : Env) : List Arg → List Val → Prop
  | [], [] => True
  | a :: as, x :: xs => Is θ a.1 x a.2 ∧ Ars θ as xs
  | _, _ => False

structure Where where
  slots : Ir.FnId → Option Nat
  statics : Nat → Option Nat
  strs : Nat → Option Nat
  tables : Ir.Table → Option Nat

def Prog.places (P : Prog) : Where := ⟨P.slots, P.statics, P.strs, P.tables⟩

def intBin (T : Types) (t : Ty) (as : List Arg) : Option (IT × Tm × Tm) :=
  match kind T t, as with
  | some (.int it), [(s1, a), (s2, b)] => match scal s1 a, scal s2 b with
    | some (i1, x), some (i2, y) => if i1 = it ∧ i2 = it then some (it, x, y) else none
    | _, _ => none
  | _, _ => none

theorem intBin_ok {T : Types} {t : Ty} {as : List Arg} {it : IT} {a b : Tm} {θ : Env} {xs : List Val}
    (h : intBin T t as = some (it, a, b)) (hx : Ars θ as xs) :
    kind T t = some (.int it) ∧ ∃ x y, xs = [x, y] ∧ IsInt it θ a x.toInt ∧ IsInt it θ b y.toInt := by
  unfold intBin at h
  split at h
  · rename_i it' s1 a' s2 b' hk
    split at h
    · rename_i i1 x i2 y h1 h2
      split at h
      · rename_i he
        obtain ⟨rfl, rfl⟩ := he
        cases h
        match xs, hx with
        | [x, y], ⟨ha, hb, _⟩ => exact ⟨hk, x, y, rfl, (scal_ok ha h1).1, (scal_ok hb h2).1⟩
      · cases h
    · cases h
  · cases h

abbrev Sem := Option Sh × Plan

def one (sh : Sh) (a : Tm) : Plan := .val [⟨(match sh with | .int it => vt it.bits | .bool => .i32 | _ => .i64), a⟩]

def linOp : Ir.Arith → Option IntBin | .add => some .add | .sub => some .sub | .mul => some .mul | _ => none

def arithP (T : Types) (t : Ty) (o : Ir.Arith) (as : List Arg) : Option Plan :=
  match o with
  | .add => (intBin T t as).bind fun p => checked p.1 .add p.2.1 p.2.2
  | .sub => (intBin T t as).bind fun p => checked p.1 .sub p.2.1 p.2.2
  | .mul => (intBin T t as).bind fun p => checked p.1 .mul p.2.1 p.2.2
  | .div => (intBin T t as).map fun p => divRem p.1 false p.2.1 p.2.2
  | .rem => (intBin T t as).map fun p => divRem p.1 true p.2.1 p.2.2
  | .neg => match kind T t, as with
    | some (.int it), [(s, a)] => match scal s a with
      | some (i, x) => if i = it then negP it x else none
      | none => none
    | _, _ => none
  | .shl | .shr => match kind T t, as with
    | some (.int it), [(s1, a), (s2, b)] => match scal s1 a, scal s2 b with
      | some (i1, x), some (i2, y) => if i1 = it ∧ Size i2.bits then some (shift it (o == .shr) i2 x y) else none
      | _, _ => none
    | _, _ => none

theorem fine_res {T : Types} {t : Ty} {it : IT} (hk : kind T t = some (.int it)) {m : Ir.Mem} {θ : Env} {r : Ir.Res} {p : Plan}
    {A : Act} (hA : A = match r with | .ok z => .val (some ((T.key t).val z)) m | .trap k => .trap k) (h : Fine it θ r p) :
    Got (fun ss => ∃ v, A = .val v m ∧ IsO θ (some (.int it)) v ss) (fun k => A = .trap k) θ p := by
  obtain ⟨_, hn, hv⟩ := kind_int hk
  refine h.imp ?_ ?_
  · rintro ss ⟨a, z, rfl, rfl, hi⟩
    refine ⟨_, hA, _, rfl, ?_⟩
    rw [hv]
    exact ⟨z, a, rfl, rfl, hi, hn⟩
  · rintro k rfl
    exact hA

theorem run_shift (it : IT) (x z : Int) :
    Ir.Arith.run it .shl x z = shRes it false x z ∧ Ir.Arith.run it .shr x z = shRes it true x z := by
  unfold Ir.Arith.run shRes
  dsimp only
  cases it.amount z <;> exact ⟨rfl, rfl⟩

theorem arithP_ok {T : Types} {t : Ty} {o : Ir.Arith} {as : List Arg} {p : Plan} {θ : Env} {xs : List Val}
    (h : arithP T t o as = some p) (hx : Ars θ as xs) :
    ∃ it, kind T t = some (.int it) ∧
      Fine it θ (o.run it (xs.getD 0 (.int 0)).toInt (xs.getD 1 (.int 0)).toInt) p := by
  unfold arithP at h
  split at h
  · obtain ⟨⟨it, a, b⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hk, x, y, rfl, ha, hb⟩ := intBin_ok h1 hx
    exact ⟨it, hk, checked_ok (kind_int hk).2.1 (.inl rfl) ha hb h2⟩
  · obtain ⟨⟨it, a, b⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hk, x, y, rfl, ha, hb⟩ := intBin_ok h1 hx
    exact ⟨it, hk, checked_ok (kind_int hk).2.1 (.inr (.inl rfl)) ha hb h2⟩
  · obtain ⟨⟨it, a, b⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hk, x, y, rfl, ha, hb⟩ := intBin_ok h1 hx
    exact ⟨it, hk, checked_ok (kind_int hk).2.1 (.inr (.inr rfl)) ha hb h2⟩
  · obtain ⟨⟨it, a, b⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hk, x, y, rfl, ha, hb⟩ := intBin_ok h1 hx
    subst h2
    exact ⟨it, hk, divRem_ok (rem := false) (kind_int hk).2.1 ha hb⟩
  · obtain ⟨⟨it, a, b⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hk, x, y, rfl, ha, hb⟩ := intBin_ok h1 hx
    subst h2
    exact ⟨it, hk, divRem_ok (rem := true) (kind_int hk).2.1 ha hb⟩
  · split at h
    · rename_i it s a hk
      split at h
      · rename_i i x h1
        split at h
        · rename_i he
          subst he
          match xs, hx with
          | [x], ⟨ha, _⟩ => exact ⟨_, hk, negP_ok (kind_int hk).2.1 (scal_ok ha h1).1 h⟩
        · cases h
      · cases h
    · cases h
  all_goals
    split at h
    · rename_i it s1 a s2 b hk
      split at h
      · rename_i i1 x i2 y h1 h2
        split at h
        · rename_i he
          obtain ⟨rfl, hs⟩ := he
          cases h
          match xs, hx with
          | [x, y], ⟨ha, hb, _⟩ =>
            refine ⟨_, hk, ?_⟩
            first
              | (show Fine _ θ (Ir.Arith.run _ .shl x.toInt y.toInt) (shift _ false _ _ _)
                 rw [(run_shift _ _ _).1]
                 exact shift_ok (kind_int hk).2.1 hs (scal_ok ha h1).1 (scal_ok hb h2).1)
              | (show Fine _ θ (Ir.Arith.run _ .shr x.toInt y.toInt) (shift _ true _ _ _)
                 rw [(run_shift _ _ _).2]
                 exact shift_ok (kind_int hk).2.1 hs (scal_ok ha h1).1 (scal_ok hb h2).1)
        · cases h
      · cases h
    · cases h

def totI (it : IT) (o : Ir.Total) (i1 i2 : IT) (x y : Tm) : Option Tm :=
  if i1 = it then
    match o with
    | .shlWrap => if Size i2.bits then match shiftWrap it false i2 x y with | .val [s] => some s.tm | _ => none else none
    | .shrWrap => if Size i2.bits then match shiftWrap it true i2 x y with | .val [s] => some s.tm | _ => none else none
    | .addWrap => if i2 = it then some (norm it (mkBin (wd it.bits) .add x y)) else none
    | .subWrap => if i2 = it then some (norm it (mkBin (wd it.bits) .sub x y)) else none
    | .mulWrap => if i2 = it then some (norm it (mkBin (wd it.bits) .mul x y)) else none
    | .rotl => if i2 = it ∧ (it.bits = 32 ∨ it.bits = 64) then some (rotI it true x y) else none
    | .rotr => if i2 = it ∧ (it.bits = 32 ∨ it.bits = 64) then some (rotI it false x y) else none
    | o => if i2 = it then (bitOp o).map fun op => mkBin (wd it.bits) op x y else none
  else none

def totB (o : Ir.Total) (i1 i2 : IT) (x y : Tm) : Option Tm :=
  if i1 = i2 then match cmp i1 o x y with
    | some c => some c
    | none => if i1 = ⟨false, 1⟩ then (bitOp o).map fun op => mkBin .i32 op x y else none
  else none

def pairOf (as : List Arg) : Option ((IT × Tm) × (IT × Tm)) :=
  match as with
  | [(s1, a), (s2, b)] => match scal s1 a, scal s2 b with
    | some p, some q => some (p, q)
    | _, _ => none
  | _ => none

def oneOf (as : List Arg) : Option (IT × Tm) := match as with | [(s, a)] => scal s a | _ => none

def totalQ (T : Types) (t : Ty) (o : Ir.Total) (as : List Arg) : Option (Sh × Tm) :=
  match kind T t with
  | some (.int it) =>
    if o = .not then (oneOf as).bind fun p =>
      if p.1 = it then some (.int it, norm it (mkBin (wd it.bits) .xor p.2 (.const (canon it.bits (-1))))) else none
    else (pairOf as).bind fun p => (totI it o p.1.1 p.2.1 p.1.2 p.2.2).map fun c => (.int it, c)
  | some .bool =>
    if o = .not then (oneOf as).bind fun p => if p.1 = ⟨false, 1⟩ then some (.bool, mkNot p.2) else none
    else (pairOf as).bind fun p => (totB o p.1.1 p.2.1 p.1.2 p.2.2).map fun c => (.bool, c)
  | _ => none

theorem oneOf_ok {as : List Arg} {p : IT × Tm} {θ : Env} {xs : List Val} (h : oneOf as = some p) (hx : Ars θ as xs) :
    ∃ x, xs = [x] ∧ IsInt p.1 θ p.2 x.toInt ∧ Any p.1 := by
  match as, h with
  | [(s, a)], h =>
    match xs, hx with
    | [x], ⟨ha, _⟩ => exact ⟨x, rfl, scal_ok ha h⟩

theorem shwrap_ok {it am : IT} {θ : Env} {shr : Bool} {a k r : Tm} {s : SV} {x z : Int} (hn : Size it.bits) (hm : Size am.bits)
    (ha : IsInt it θ a x) (hk : IsInt am θ k z) (h : shiftWrap it shr am a k = .val [s]) (hr : r = s.tm) :
    IsInt it θ r (if shr then x / 2 ^ (it.masked z) else it.wrap (x * 2 ^ (it.masked z))) := by
  have h1 := shiftWrap_ok (shr := shr) hn hm ha hk
  rw [h] at h1
  cases h1 with
  | val h2 =>
    obtain ⟨a', z', e1, e2, h3⟩ := h2
    cases e1
    cases e2
    rw [hr]
    exact h3

theorem same_int {θ : Env} {s1 s2 : Sh} {a b : List SV} {x y : Val} {i j : IT × Tm} (ha : Is θ s1 x a) (h1 : scal s1 a = some i)
    (hb : Is θ s2 y b) (h2 : scal s2 b = some j) : x.same y = (x.toInt == y.toInt) := by
  have h : ∀ {s : Sh} {x : Val} {a : List SV} {i : IT × Tm}, Is θ s x a → scal s a = some i →
      (∃ z, x = .int z) ∨ (∃ b, x = .bool b) ∨ ∃ p, x = .addr p := by
    intro s x a i ha h
    cases s with
    | int it => obtain ⟨z, a, rfl, _⟩ := ha; exact .inl ⟨_, rfl⟩
    | bool => obtain ⟨z, a, rfl, _⟩ := ha; exact .inr (.inl ⟨_, rfl⟩)
    | ptr => obtain ⟨z, a, rfl, _⟩ := ha; exact .inr (.inr ⟨_, rfl⟩)
    | fat => obtain ⟨p, n, a, b, rfl, rfl, _⟩ := ha; cases h
    | code => obtain ⟨p, n, a, b, rfl, rfl, _⟩ := ha; cases h
  rcases h ha h1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases h hb h2 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl

theorem cmp_run {T : Types} {t ta : Ty} (hk : T.key t = .bool) {θ : Env} {it : IT} {o : Ir.Total} {x y : Val} {a b c : Tm} (h : Any it)
    (hs : x.same y = (x.toInt == y.toInt)) (ha : IsInt it θ a x.toInt) (hb : IsInt it θ b y.toInt) (hc : cmp it o a b = some c) :
    ∃ r, o.run T t ta x y = .bool r ∧ eval θ c = b2 r := by
  refine ⟨_, ?_, cmp_ok h ha hb hc⟩
  unfold cmp at hc
  split at hc <;> cases hc
  · unfold Ir.Total.run cmpV; dsimp only; rw [hs]
  · unfold Ir.Total.run cmpV; dsimp only; rw [hs]
  all_goals
    unfold Ir.Total.run cmpV
    dsimp only
    rw [hk]
    unfold Ir.Total.int Key.val
    dsimp only
    split <;> rename_i e <;> simp [e]

theorem run_int {T : Types} {t ta : Ty} {o : Ir.Total} {x y : Val} (h : o = .shlWrap ∨ o = .shrWrap ∨ o = .addWrap ∨ o = .subWrap ∨
    o = .mulWrap ∨ o = .not ∨ (bitOp o).isSome = true ∨ o = .rotl ∨ o = .rotr) :
    o.run T t ta x y = (T.key t).val (o.int (T.key t).it x.toInt y.toInt) := by
  cases o <;> simp [bitOp] at h <;> rfl

theorem pairOf_ok {as : List Arg} {p q : IT × Tm} {θ : Env} {xs : List Val} (h : pairOf as = some (p, q)) (hx : Ars θ as xs) :
    ∃ x y, xs = [x, y] ∧ IsInt p.1 θ p.2 x.toInt ∧ Any p.1 ∧ IsInt q.1 θ q.2 y.toInt ∧ Any q.1 ∧ x.same y = (x.toInt == y.toInt) := by
  match as, h with
  | [(s1, a), (s2, b)], h =>
    match xs, hx with
    | [x, y], ⟨ha, hb, _⟩ =>
      unfold pairOf at h
      dsimp only at h
      split at h
      · rename_i p' q' h1 h2
        cases h
        exact ⟨x, y, rfl, (scal_ok ha h1).1, (scal_ok ha h1).2, (scal_ok hb h2).1, (scal_ok hb h2).2, same_int ha h1 hb h2⟩
      · cases h

theorem isbit {θ : Env} {a : Tm} {z : Int} (h : IsInt ⟨false, 1⟩ θ a z) : ∃ p : Bool, z = (if p then 1 else 0) ∧ eval θ a = b2 p := by
  have h1 := (fits_iff _ _).mp h.fits
  unfold IT.lo IT.hi at h1
  simp only [Bool.false_eq_true, ite_false, Int.reducePow] at h1
  have : z = 0 ∨ z = 1 := by omega
  rcases this with rfl | rfl
  · exact ⟨false, rfl, h.ev.trans (by decide)⟩
  · exact ⟨true, rfl, h.ev.trans (by decide)⟩

def Sh.vt : Sh → ValTy | .int it => WasmLeaf.vt it.bits | .bool => .i32 | _ => .i64

theorem totI_ok {it i1 i2 : IT} {o : Ir.Total} {x y c : Tm} {θ : Env} {z w : Int} (hn : Size it.bits) (h : totI it o i1 i2 x y = some c)
    (ia : IsInt i1 θ x z) (ib : IsInt i2 θ y w) :
    (o = .shlWrap ∨ o = .shrWrap ∨ o = .addWrap ∨ o = .subWrap ∨ o = .mulWrap ∨ o = .not ∨ (bitOp o).isSome = true ∨ o = .rotl ∨ o = .rotr) ∧
      IsInt it θ c (o.int it z w) := by
  unfold totI at h
  split at h
  · rename_i e1
    subst e1
    have lin : ∀ {op : IntBin} (hl : Lin op), i2 = i1 → IsInt i1 θ (norm i1 (mkBin (wd i1.bits) op x y)) (i1.wrap (intOp op z w)) := by
      intro op hl e
      subst e
      refine norm_ok hn ?_
      rw [mkBin_eval, ia.ev, ib.ev]
      exact lin_canon hl _ _ _
    split at h
    · split at h
      · rename_i hs
        split at h
        · rename_i s hw
          cases h
          exact ⟨.inl rfl, shwrap_ok hn hs ia ib hw rfl⟩
        · cases h
      · cases h
    · split at h
      · rename_i hs
        split at h
        · rename_i s hw
          cases h
          exact ⟨.inr (.inl rfl), shwrap_ok hn hs ia ib hw rfl⟩
        · cases h
      · cases h
    · split at h
      · rename_i e
        cases h
        exact ⟨.inr (.inr (.inl rfl)), lin (.inl rfl) e⟩
      · cases h
    · split at h
      · rename_i e
        cases h
        exact ⟨.inr (.inr (.inr (.inl rfl))), lin (.inr (.inl rfl)) e⟩
      · cases h
    · split at h
      · rename_i e
        cases h
        exact ⟨.inr (.inr (.inr (.inr (.inl rfl)))), lin (.inr (.inr rfl)) e⟩
      · cases h
    · split at h
      · rename_i e
        obtain ⟨rfl, e⟩ := e
        cases h
        exact ⟨by simp, rot_ok e true ia ib⟩
      · cases h
    · split at h
      · rename_i e
        obtain ⟨rfl, e⟩ := e
        cases h
        exact ⟨by simp, rot_ok e false ia ib⟩
      · cases h
    · split at h
      · rename_i e
        subst e
        obtain ⟨op, h3, h4⟩ := Option.map_eq_some_iff.mp h
        cases h4
        exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inl (by rw [h3]; rfl))))))), bit_ok hn ia ib h3⟩
      · cases h
  · cases h

theorem totB_ok {T : Types} {t ta : Ty} (hk : T.key t = .bool) {i1 i2 : IT} {o : Ir.Total} {a b c : Tm} {θ : Env} {x y : Val}
    (h : totB o i1 i2 a b = some c) (ia : IsInt i1 θ a x.toInt) (ib : IsInt i2 θ b y.toInt) (hi : Any i1)
    (hs : x.same y = (x.toInt == y.toInt)) : ∃ r, o.run T t ta x y = .bool r ∧ eval θ c = b2 r := by
  unfold totB at h
  split at h
  · rename_i e1
    subst e1
    split at h
    · rename_i c' hc
      cases h
      exact cmp_run hk hi hs ia ib hc
    · split at h
      · rename_i e2
        subst e2
        obtain ⟨op, h3, h4⟩ := Option.map_eq_some_iff.mp h
        cases h4
        rw [run_int (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by rw [h3]; rfl)))))))), hk]
        obtain ⟨p, hp1, hp2⟩ := isbit ia
        obtain ⟨q, hq1, hq2⟩ := isbit ib
        rw [hp1, hq1]
        refine ⟨_, rfl, ?_⟩
        rw [mkBin_eval, hp2, hq2]
        unfold bitOp at h3
        split at h3 <;> cases h3 <;> cases p <;> cases q <;> decide
      · cases h
  · cases h

theorem totalQ_ok {T : Types} {t ta : Ty} {o : Ir.Total} {as : List Arg} {sh : Sh} {c : Tm} {θ : Env} {xs : List Val}
    (h : totalQ T t o as = some (sh, c)) (hx : Ars θ as xs) :
    Is θ sh (o.run T t ta (xs.getD 0 (.int 0)) (xs.getD 1 (.int 0))) [⟨sh.vt, c⟩] := by
  unfold totalQ at h
  split at h
  · rename_i it hk
    obtain ⟨hit, hn, hv⟩ := kind_int hk
    split at h
    · rename_i e
      subst e
      obtain ⟨p, h1, h2⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨x, rfl, hi, _⟩ := oneOf_ok h1 hx
      split at h2
      · rename_i e
        cases h2
        rw [run_int (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))), hv, hit]
        rw [e] at hi
        exact ⟨_, _, rfl, rfl, not_ok hn hi, hn⟩
      · cases h2
    · obtain ⟨⟨p, q⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨c', h3, h4⟩ := Option.map_eq_some_iff.mp h2
      cases h4
      obtain ⟨x, y, rfl, ha, _, hb, _⟩ := pairOf_ok h1 hx
      obtain ⟨h5, h6⟩ := totI_ok hn h3 ha hb
      rw [run_int h5, hv, hit]
      exact ⟨_, _, rfl, rfl, h6, hn⟩
  · rename_i hk
    have hk := kind_bool hk
    split at h
    · rename_i e
      subst e
      obtain ⟨p, h1, h2⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨x, rfl, hi, _⟩ := oneOf_ok h1 hx
      split at h2
      · rename_i e
        cases h2
        rw [run_int (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))), hk]
        rw [e] at hi
        obtain ⟨b, hb1, hb2⟩ := isbit hi
        rw [show ([x].getD 0 (.int 0)).toInt = x.toInt from rfl, hb1]
        refine ⟨!b, _, ?_, rfl, ?_⟩
        · cases b <;> rfl
        · rw [mkNot_eval, hb2, not_v]
      · cases h2
    · obtain ⟨⟨p, q⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨c', h3, h4⟩ := Option.map_eq_some_iff.mp h2
      cases h4
      obtain ⟨x, y, rfl, ha, hi, hb, _, hs⟩ := pairOf_ok h1 hx
      obtain ⟨r, h5, h6⟩ := totB_ok (ta := ta) hk h3 ha hb hi hs
      exact ⟨r, _, h5, rfl, h6⟩
  · cases h

def countOp : Ir.Total → Option IntUn
  | .popcount => some .popcnt
  | .clz => some .clz
  | .ctz => some .ctz
  | _ => none

def countN : IntUn → List Bool → Nat
  | .clz, l => (l.reverse.takeWhile (!·)).length
  | .ctz, l => (l.takeWhile (!·)).length
  | .popcnt, l => (l.filter id).length

theorem countN_le (op : IntUn) (l : List Bool) : countN op l ≤ l.length := by
  cases op with
  | clz => exact Nat.le_trans (List.takeWhile_sublist _).length_le (Nat.le_of_eq List.length_reverse)
  | ctz => exact (List.takeWhile_sublist _).length_le
  | popcnt => exact List.length_filter_le _ _

theorem eval_count {w : Nat} (op : IntUn) (x : BitVec w) : op.eval x = BitVec.ofNat w (countN op (Ir.bitsOf w x.toNat)) := by cases op <;> rfl

theorem count_int {it : IT} (hb : it.bits = 32 ∨ it.bits = 64) {θ : Env} {a : Tm} {x : Int} (ha : IsInt it θ a x) (op : IntUn) :
    IsInt it θ (mkUn (wd it.bits) op a) (countN op (Ir.bitsOf it.bits (it.rep x))) := by
  have hl := countN_le op (Ir.bitsOf it.bits (it.rep x))
  rw [show (Ir.bitsOf it.bits (it.rep x)).length = it.bits by simp [Ir.bitsOf]] at hl
  constructor
  · generalize countN op (Ir.bitsOf it.bits (it.rep x)) = n at hl
    rw [fits_iff]
    obtain ⟨s, b⟩ := it
    unfold IT.lo IT.hi
    rcases hb with hb | hb <;> dsimp only at hb hl <;> subst hb <;> cases s <;> simp <;> omega
  · rw [mkUn_eval, ha.ev]
    obtain ⟨s, b⟩ := it
    rcases hb with hb | hb <;> dsimp only at hb <;> subst hb
    · show up (op.eval (lo (canon 32 x))) = up (BitVec.ofInt 32 _)
      rw [canon_lo, eval_count, BitVec.ofInt_natCast, BitVec.toNat_ofInt]
      rfl
    · show op.eval (BitVec.ofInt 64 x) = BitVec.ofInt 64 _
      rw [eval_count, BitVec.ofInt_natCast, BitVec.toNat_ofInt]
      rfl

theorem run_count {T : Types} {t ta : Ty} {o : Ir.Total} {op : IntUn} (h : countOp o = some op) {x y : Val} :
    o.run T t ta x y = (T.key t).val (countN op (Ir.bitsOf (T.key t).it.bits ((T.key t).it.rep x.toInt)) : Nat) := by
  cases o <;> cases h <;> rfl

def countP (T : Types) (t : Ty) (o : Ir.Total) (as : List Arg) : Option (Sh × Tm) :=
  match kind T t with
  | some (.int it) => (countOp o).bind fun op => (oneOf as).bind fun p =>
      if p.1 = it ∧ (it.bits = 32 ∨ it.bits = 64) then some (.int it, mkUn (wd it.bits) op p.2) else none
  | _ => none

theorem countP_ok {T : Types} {t ta : Ty} {o : Ir.Total} {as : List Arg} {sh : Sh} {c : Tm} {θ : Env} {xs : List Val}
    (h : countP T t o as = some (sh, c)) (hx : Ars θ as xs) :
    Is θ sh (o.run T t ta (xs.getD 0 (.int 0)) (xs.getD 1 (.int 0))) [⟨sh.vt, c⟩] := by
  unfold countP at h
  split at h <;> try (cases h; done)
  rename_i it hk
  obtain ⟨hit, hn, hv⟩ := kind_int hk
  obtain ⟨op, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p, h2, h⟩ := Option.bind_eq_some_iff.mp h
  split at h <;> try (cases h; done)
  rename_i hq
  obtain ⟨e, hb⟩ := hq
  cases h
  obtain ⟨x, rfl, hi, _⟩ := oneOf_ok h2 hx
  rw [e] at hi
  rw [run_count h1, hv, hit]
  exact ⟨_, _, rfl, rfl, count_int hb hi op, hn⟩

def totalP (T : Types) (t : Ty) (o : Ir.Total) (as : List Arg) : Option (Sh × Tm) := (countP T t o as).or (totalQ T t o as)

theorem totalP_ok {T : Types} {t ta : Ty} {o : Ir.Total} {as : List Arg} {sh : Sh} {c : Tm} {θ : Env} {xs : List Val}
    (h : totalP T t o as = some (sh, c)) (hx : Ars θ as xs) :
    Is θ sh (o.run T t ta (xs.getD 0 (.int 0)) (xs.getD 1 (.int 0))) [⟨sh.vt, c⟩] := by
  rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
  · exact countP_ok h hx
  · exact totalQ_ok h hx

end WasmLeaf
