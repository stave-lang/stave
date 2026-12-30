import A64Safe.ChkQ
import A64Safe.ChkMul

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Chk

open A64 A64Run

def tidyE : Width → E → E
  | _, .lit n => .lit n
  | _, .var k i => .var k i
  | w, .bin o a b =>
    let a := tidyE w a
    let b := tidyE w b
    match o, b with
    | .xor, .lit m => if m = 2 ^ (w.bits - 1) - 1 ∨ m = 2 ^ w.bits - 1 then .bin .sub (.lit m) a else if m = 2 ^ (w.bits - 1) then .bin .add a (.lit m) else .bin .xor a (.lit m)
    | _, _ => .bin o a b
  | w, .shi o a k => .shi o (tidyE w a) k
  | w, .not a => .bin .sub (.lit (2 ^ w.bits - 1)) (tidyE w a)
  | _, .low a => .low (tidyE .w a)
  | _, .sx a => .sx (tidyE .w a)
  | _, .mulh s a b => .mulh s (tidyE .x a) (tidyE .x b)
  | w, .bit o a => .bit o (tidyE w a)

def tidyC : Cnd → Cnd
  | .tt => .tt
  | .ff => .ff
  | .cmp o w a b => .cmp o w (tidyE w a) (tidyE w b)
  | .bit w a k => .bit w (tidyE w a) k
  | .carry w a b => .carry w (tidyE w a) (tidyE w b)
  | .addOv w a b => .addOv w (tidyE w a) (tidyE w b)
  | .subOv w a b => .subOv w (tidyE w a) (tidyE w b)
  | .not c => .not (tidyC c)
  | .and a b => .and (tidyC a) (tidyC b)
  | .or a b => .or (tidyC a) (tidyC b)

def tidyR (w : Width) : Rhs → Rhs
  | .val e => .val (tidyE w e)
  | .sel c a b => .sel (tidyC c) (tidyE w a) (tidyE w b)

def tidyA (as : List (Width × E)) : List (Width × E) := as.map fun p => (p.1, tidyE p.1 p.2)

theorem bits_two (w : Width) : (w.bits = 32 ∧ w = .w) ∨ (w.bits = 64 ∧ w = .x) := by cases w <;> simp [Width.bits]

theorem xor_top {n : Nat} (h : 0 < n) (a : BitVec n) : a ^^^ BitVec.ofNat n (2 ^ (n - 1)) = a + BitVec.ofNat n (2 ^ (n - 1)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 : BitVec.carry i a (BitVec.ofNat n (2 ^ (n - 1))) false = false := by
    unfold BitVec.carry
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega)), Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by omega))]
    have := Nat.mod_lt a.toNat (Nat.two_pow_pos i)
    simp only [Bool.toNat_false, Nat.add_zero, ge_iff_le, decide_eq_false_iff_not]
    omega
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_add hi, h1, Bool.xor_false]

theorem ones_eq (n : Nat) : BitVec.ofNat n (2 ^ n - 1) = BitVec.allOnes n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_allOnes, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos n) (by decide))]

theorem xor_all {n : Nat} (a : BitVec n) : a ^^^ BitVec.ofNat n (2 ^ n - 1) = BitVec.ofNat n (2 ^ n - 1) - a := by
  rw [ones_eq, BitVec.xor_allOnes, BitVec.allOnes_sub_eq_not]

theorem lit_sum {n : Nat} (h : 0 < n) : BitVec.ofNat n (2 ^ (n - 1) - 1) = BitVec.ofNat n (2 ^ n - 1) - BitVec.ofNat n (2 ^ (n - 1)) := by
  have h1 : (2 : Nat) ^ n = 2 * 2 ^ (n - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have h2 := Nat.two_pow_pos (n - 1)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 2 ^ (n - 1)) (by omega),
    Nat.mod_eq_of_lt (a := 2 ^ n - 1) (by omega), Nat.mod_eq_of_lt (a := 2 ^ (n - 1) - 1) (by omega),
    show 2 ^ n - 2 ^ (n - 1) + (2 ^ n - 1) = 2 ^ (n - 1) - 1 + 2 ^ n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem xor_low {n : Nat} (h : 0 < n) (a : BitVec n) : a ^^^ BitVec.ofNat n (2 ^ (n - 1) - 1) = BitVec.ofNat n (2 ^ (n - 1) - 1) - a := by
  have h1 : BitVec.ofNat n (2 ^ n - 1) - BitVec.ofNat n (2 ^ (n - 1)) = BitVec.ofNat n (2 ^ (n - 1)) ^^^ BitVec.ofNat n (2 ^ n - 1) := (xor_all _).symm
  rw [lit_sum h, h1, ← BitVec.xor_assoc, xor_top h, xor_all, ← h1]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.add_assoc]
  rw [BitVec.add_comm (-a)]

theorem not_all {n : Nat} (a : BitVec n) : ~~~a = BitVec.ofNat n (2 ^ n - 1) - a := by
  rw [← xor_all, ones_eq, BitVec.xor_allOnes]

theorem bits_pos (w : Width) : 0 < w.bits := by cases w <;> decide

theorem tidyE_ev (ρ : Env) (e : E) : ∀ w, (tidyE w e).ev ρ w = e.ev ρ w := by
  induction e with
  | lit n => exact fun w => rfl
  | var k i => exact fun w => rfl
  | bin o a b iha ihb =>
    intro w
    show _ = evBin o (a.ev ρ w) (b.ev ρ w)
    rw [← iha w, ← ihb w]
    simp only [tidyE]
    split
    · rename_i m hb
      rw [hb]
      split
      · rename_i h
        rcases h with rfl | rfl
        · exact (xor_low (bits_pos w) _).symm
        · exact (xor_all _).symm
      · split
        · rename_i h; subst h; exact (xor_top (bits_pos w) _).symm
        · rfl
    · rfl
  | shi o a k ih => exact fun w => by simp only [tidyE, E.ev, ih w]
  | not a ih =>
    intro w
    simp only [tidyE, E.ev, ih w, evBin]
    exact (not_all _).symm
  | low a ih => exact fun w => by simp only [tidyE, E.ev, ih .w]
  | sx a ih => exact fun w => by simp only [tidyE, E.ev, ih .w]
  | mulh s a b iha ihb => exact fun w => by cases s <;> simp only [tidyE, E.ev, iha .x, ihb .x]
  | bit o a ih => exact fun w => by simp only [tidyE, E.ev, ih w]

theorem tidyC_ev (ρ : Env) (c : Cnd) : (tidyC c).ev ρ = c.ev ρ := by
  induction c with
  | tt => rfl
  | ff => rfl
  | not c ih => simp only [tidyC, Cnd.ev, ih]
  | and a b iha ihb => simp only [tidyC, Cnd.ev, iha, ihb]
  | or a b iha ihb => simp only [tidyC, Cnd.ev, iha, ihb]
  | _ => simp only [tidyC, Cnd.ev, tidyE_ev]

theorem tidyR_ev (ρ : Env) (w : Width) (r : Rhs) : (tidyR w r).ev ρ w = r.ev ρ w := by
  cases r <;> simp only [tidyR, Rhs.ev, tidyE_ev, tidyC_ev]

theorem tidyA_ev (ρ : Env) (as : List (Width × E)) : argVals ρ (tidyA as) = argVals ρ as := by
  simp only [tidyA, argVals, List.map_map, Function.comp_def, tidyE_ev]

def size : Q → Nat
  | .ret _ | .jump _ _ => 1
  | .bind _ _ k | .callT _ _ _ k | .callP _ _ _ _ k | .load _ _ _ _ k | .store _ _ _ _ _ k | .loadN _ _ _ _ k | .storeN _ _ _ _ _ k | .note _ _ k => size k + 1
  | .ite _ t f => size t + size f + 1

def half (w : Width) : Nat := 2 ^ (w.bits - 1)

def isNeg (w : Width) (a : E) : Cnd := .cmp .ule w (.lit (half w)) a

def dead : Q := .ret (.lit 0)

def ovAdd (w : Width) (a b : E) (t f o : Q) : Q :=
  .ite (isNeg w a) (.ite (isNeg w b) (.ite (.cmp .ult w (.bin .add a (.lit (half w))) (.bin .sub (.lit 0) b)) t f) o)
    (.ite (isNeg w b) o (.ite (.cmp .ult w (.bin .sub (.lit (half w - 1)) b) a) t f))

def ovSub (w : Width) (a b : E) (t f o : Q) : Q :=
  .ite (isNeg w a) (.ite (isNeg w b) o (.ite (.cmp .ult w (.bin .add a (.lit (half w))) b) t f))
    (.ite (isNeg w b) (.ite (.cmp .ule w (.bin .add b (.lit (half w))) a) t f) o)

def addLit (w : Width) (a : E) (k : Nat) : Cnd :=
  if k < half w then .cmp .ult w (.bin .add a (.lit (half w + k))) (.lit k) else .cmp .ult w (.bin .add a (.lit (half w))) (.lit (2 * half w - k))

def subLit (w : Width) (a : E) (k : Nat) : Cnd :=
  if k < half w then .cmp .ult w (.bin .add a (.lit (half w))) (.lit k) else .cmp .ult w (.bin .add a (.lit ((3 * half w - k) % (2 * half w)))) (.lit (2 * half w - k))

def litSub (w : Width) (k : Nat) (b : E) : Cnd :=
  if k < half w then .cmp .ult w (.bin .add b (.lit (half w))) (.lit (k + 1)) else .cmp .ult w (.bin .add b (.lit (half w + (2 * half w - k) - 1))) (.lit (2 * half w - k - 1))

def sameLow : E → E → Bool
  | .var .x i, .var .w j => i == j
  | _, _ => false

def widened : Cmp → Width → E → E → Bool
  | .ne, .x, e, .sx e' => sameLow e e'
  | _, _, _, _ => false

def twice (c d : Cnd) (t f : Q) : Q := .ite c (.ite d t dead) (.ite d dead f)

def most : Nat := 60

def branch : Cnd → Q → Q → Q
  | .not c, t, f => branch c f t
  | .and a b, t, f => if size f ≤ most then branch a (branch b t f) f else .ite (.and a b) t f
  | .or a b, t, f => if size t ≤ most then branch a t (branch b t f) else .ite (.or a b) t f
  | .addOv w a b, t, f =>
    match litOf a, litOf b with
    | _, some k => if k < 2 * half w then .ite (addLit w a k) t f else .ite (.addOv w a b) t f
    | some k, _ => if k < 2 * half w then .ite (addLit w b k) t f else .ite (.addOv w a b) t f
    | none, none => if size f ≤ most then ovAdd w a b t f f else .ite (.addOv w a b) (ovAdd w a b t dead dead) f
  | .subOv w a b, t, f =>
    match litOf a, litOf b with
    | _, some k => if k < 2 * half w then .ite (subLit w a k) t f else .ite (.subOv w a b) t f
    | some k, _ => if k < 2 * half w then .ite (litSub w k b) t f else .ite (.subOv w a b) t f
    | none, none => if size f ≤ most then ovSub w a b t f f else .ite (.subOv w a b) (ovSub w a b t dead dead) f
  | .carry w a b, t, f => .ite (.cmp .ult w (.bin .sub (.lit (2 * half w - 1)) b) a) t f
  | .cmp o w a b, t, f => if widened o w a b then .ite (.cmp .ule .x (.lit (2 ^ 32)) (.bin .add a (.lit (2 ^ 31)))) t f else match o with
    | .slt => twice (.cmp .slt w a b) (.cmp .ult w (.bin .add a (.lit (half w))) (.bin .add b (.lit (half w)))) t f
    | .sle => twice (.cmp .sle w a b) (.cmp .ule w (.bin .add a (.lit (half w))) (.bin .add b (.lit (half w)))) t f
    | o => .ite (.cmp o w a b) t f
  | c, t, f => .ite c t f

abbrev Defs := List (Nat × Width × Rhs)

def defAt : Defs → Nat → Option (Width × Rhs)
  | [], _ => none
  | (j, d) :: t, i => if j = i then some d else defAt t i

def boolE (D : Defs) : Nat → Width → E → Option Cnd
  | 0, _, _ => none
  | f + 1, w, e => match e with
    | .lit n => if n = 0 then some .ff else if n = 1 then some .tt else none
    | .var k i => if k ≠ w then none else match defAt D i with
      | some (w', .sel c (.lit a) (.lit b)) => if w' ≠ w then none else if a = 1 ∧ b = 0 then some c else if a = 0 ∧ b = 1 then some (.not c) else none
      | some (w', .val e) => if w' = w then boolE D f w e else none
      | _ => none
    | .bin .and a b => match boolE D f w a, boolE D f w b with
      | some a, some b => some (.and a b)
      | _, _ => none
    | .bin .or a b => match boolE D f w a, boolE D f w b with
      | some a, some b => some (.or a b)
      | _, _ => none
    | .bin .xor a (.lit n) => if n = 1 then (boolE D f w a).map .not else none
    | .bin .xor a b => match boolE D f w a, boolE D f w b with
      | some a, some b => some (.or (.and a (.not b)) (.and (.not a) b))
      | _, _ => none
    | _ => none

def onBool (o : Cmp) (w : Width) (m : Nat) (c : Cnd) : Cnd :=
  match evCmp o (1#w.bits) (BitVec.ofNat w.bits m), evCmp o (0#w.bits) (BitVec.ofNat w.bits m) with
  | true, true => .tt
  | true, false => c
  | false, true => .not c
  | false, false => .ff

def sawBit (D : Defs) : Nat → Width → E → Nat → Cnd
  | 0, w, e, k => .bit w e k
  | f + 1, w, e, k => match e with
    | .bin .or a b => .or (sawBit D f w a k) (sawBit D f w b k)
    | .bin .and a b => .and (sawBit D f w a k) (sawBit D f w b k)
    | .var v i => if v ≠ w then .bit w e k else match defAt D i with
      | some (w', .val (.bin o a b)) => if w' = w ∧ (o = .or ∨ o = .and) then sawBit D f w (.bin o a b) k else .bit w e k
      | _ => .bit w e k
    | _ => .bit w e k

def sawZero (D : Defs) : Nat → Width → E → Cnd
  | 0, w, e => .cmp .eq w e (.lit 0)
  | f + 1, w, e => match e with
    | .bin .or a b => .and (sawZero D f w a) (sawZero D f w b)
    | .var v i => if v ≠ w then .cmp .eq w e (.lit 0) else match defAt D i with
      | some (w', .val (.bin .or a b)) => if w' = w then .and (sawZero D f w a) (sawZero D f w b) else .cmp .eq w e (.lit 0)
      | _ => .cmp .eq w e (.lit 0)
    | _ => .cmp .eq w e (.lit 0)

def saw (D : Defs) : Cnd → Cnd
  | .bit w e k => match boolE D 12 w e with
    | some c => if k = 0 then c else .ff
    | none => sawBit D 6 w e k
  | .cmp o w e (.lit m) => match boolE D 12 w e with
    | some c => onBool o w m c
    | none => if m = 0 then (match o with | .eq => sawZero D 6 w e | .ne => .not (sawZero D 6 w e) | o => .cmp o w e (.lit m)) else .cmp o w e (.lit m)
  | .not c => .not (saw D c)
  | .and a b => .and (saw D a) (saw D b)
  | .or a b => .or (saw D a) (saw D b)
  | c => c

def maskOf (w : Width) (m : Nat) : Option Nat :=
  let k := (m + 1).log2
  if m + 1 = 2 ^ k ∧ 0 < k ∧ k < w.bits then some k else none

def lowOf (D : Defs) (w : Width) : E → Option (E × Nat)
  | .bin .and a (.lit m) => (maskOf w m).map fun k => (a, k)
  | .var v i => if v ≠ w then none else match defAt D i with
    | some (w', .val (.bin .and a (.lit m))) => if w' = w then (maskOf w m).map fun k => (a, k) else none
    | _ => none
  | _ => none

def sumOf (D : Defs) (w : Width) : E → Option (Bin × E × E)
  | .bin .add a b => some (.add, a, b)
  | .bin .sub a b => some (.sub, a, b)
  | .var v i => if v ≠ w then none else match defAt D i with
    | some (w', .val (.bin o a b)) => if w' = w ∧ (o = .add ∨ o = .sub) then some (o, a, b) else none
    | _ => none
  | _ => none

def wraps (w : Width) (a b : E) : Cnd := .cmp .ult w (.bin .sub (.lit (2 ^ w.bits - 1)) a) b

def some_ (w : Width) (b : E) (c : Cnd) : Cnd := .and (.not (.cmp .eq w b (.lit 0))) c

def firstLt (D : Defs) (w : Width) (x a : E) : Option Cnd :=
  match sumOf D w x with
  | some (.add, p, q) => if p = a then some (wraps w a q) else if q = a then some (wraps w a p) else none
  | some (.sub, p, q) => if p = a then some (some_ w q (.cmp .ule w q a)) else none
  | _ => none

def lastLt (D : Defs) (w : Width) (x a : E) : Option Cnd :=
  match sumOf D w a with
  | some (.add, p, q) => if p = x then some (some_ w q (.not (wraps w x q))) else if q = x then some (some_ w p (.not (wraps w x p))) else none
  | some (.sub, p, q) => if p = x then some (.cmp .ult w x q) else none
  | _ => none

def ltOf (D : Defs) (w : Width) (x a : E) : Option Cnd := (firstLt D w x a).or (lastLt D w x a)

def order (D : Defs) (o : Cmp) (w : Width) (x a : E) : Cnd :=
  match o with
  | .ult => (ltOf D w x a).getD (.cmp .ult w x a)
  | .ule => ((ltOf D w a x).map .not).getD (.cmp .ule w x a)
  | o => .cmp o w x a

def flush (D : Defs) : Cnd → Cnd
  | .cmp o w e z => if z = .lit 0 ∧ (o = .eq ∨ o = .ne) then match lowOf D w e with
      | some (a, k) => .cmp o w (.shi .lsl a (w.bits - k)) (.lit 0)
      | none => .cmp o w e z
    else order D o w e z
  | .carry w a b => wraps w a b
  | .bit w e k => if k = 0 then .cmp .ne w (.shi .lsl e (w.bits - 1)) (.lit 0) else .bit w e k
  | .not c => .not (flush D c)
  | .and a b => .and (flush D a) (flush D b)
  | .or a b => .or (flush D a) (flush D b)
  | c => c

def facs : E → E → Option (Nat × E)
  | .lit c, x => some (c, x)
  | x, .lit c => some (c, x)
  | _, _ => none

def mulFit (D : Defs) (i j k : Nat) : Cnd := match defAt D i, defAt D j with
  | some (.x, .val (.mulh true a b)), some (.x, .val (.bin .mul p q)) => match facs a b, facs p q with
    | some (c, x), some (d, y) =>
      if k = 63 ∧ c = d ∧ x = y ∧ 1 ≤ c ∧ c < 2 ^ 63 then .cmp .ule .x (.bin .add x (.lit (2 ^ 63 / c))) (.lit (2 ^ 63 / c + (2 ^ 63 - 1) / c))
      else .cmp .eq .x (.var .x i) (.shi .asr (.var .x j) k)
    | _, _ => .cmp .eq .x (.var .x i) (.shi .asr (.var .x j) k)
  | _, _ => .cmp .eq .x (.var .x i) (.shi .asr (.var .x j) k)

def valOf (D : Defs) (w : Width) : E → E
  | .var v i => if v = w then (match defAt D i with
    | some (w', .val e) => if w' = w then e else .var v i
    | _ => .var v i) else .var v i
  | e => e

def remR (D : Defs) (w : Width) : Rhs → Rhs
  | .val (.bin .sub a b) => match valOf D w b with
    | .bin .mul q (.lit c) => match valOf D w q with
      | .bin .udiv a' (.lit c') => match maskOf w (c - 1) with
        | some k => if a' = a ∧ c' = c ∧ c = 2 ^ k then .val (.bin .and a (.lit (c - 1))) else .val (.bin .sub a b)
        | none => .val (.bin .sub a b)
      | _ => .val (.bin .sub a b)
    | _ => .val (.bin .sub a b)
  | r => r

def prod (D : Defs) : Cnd → Cnd
  | .cmp .eq .x (.var .x i) (.shi .asr (.var .x j) k) => mulFit D i j k
  | .cmp .ne .x (.var .x i) (.shi .asr (.var .x j) k) => .not (mulFit D i j k)
  | .not c => .not (prod D c)
  | .and a b => .and (prod D a) (prod D b)
  | .or a b => .or (prod D a) (prod D b)
  | c => c

def sawR (D : Defs) : Rhs → Rhs
  | .val e => .val e
  | .sel c a b => .sel (flush D (saw D (prod D c))) a b

def maskE (w : Width) : E → E
  | .bin .and e (.lit m) => match maskOf w m with
    | some k => if k ≤ 4 then .shi .lsr (.shi .lsl e (w.bits - k)) (w.bits - k) else .bin .and e (.lit m)
    | none => .bin .and e (.lit m)
  | e => e

def maskR (w : Width) : Rhs → Rhs
  | .val e => .val (maskE w e)
  | r => r

def maskA (as : List (Width × E)) : List (Width × E) := as.map fun p => (p.1, maskE p.1 p.2)

def put (D : Defs) (n : Nat) (w : Width) (r : Rhs) : Defs := if rbelow n r then (n, w, r) :: D else D

section

variable {w : Width}

theorem neg_ev (ρ : Env) (a : E) : (isNeg w a).ev ρ = decide (half w ≤ (a.ev ρ w).toNat) := by
  show BitVec.ule (BitVec.ofNat w.bits (half w)) _ = _
  rw [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by cases w <;> decide)]

theorem add_nat {n : Nat} (a b : BitVec n) : (a + b).toNat = if a.toNat + b.toNat < 2 ^ n then a.toNat + b.toNat else a.toNat + b.toNat - 2 ^ n := by
  have := a.isLt
  have := b.isLt
  rw [BitVec.toNat_add]
  split
  · exact Nat.mod_eq_of_lt (by assumption)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem sub_nat {n : Nat} (a b : BitVec n) : (a - b).toNat = if b.toNat ≤ a.toNat then a.toNat - b.toNat else a.toNat + 2 ^ n - b.toNat := by
  have := a.isLt
  have := b.isLt
  rw [BitVec.toNat_sub]
  split
  · rw [show 2 ^ n - b.toNat + a.toNat = a.toNat - b.toNat + 2 ^ n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem int_nat {n : Nat} (hn : 0 < n) (a : BitVec n) : a.toInt = if a.toNat < 2 ^ (n - 1) then (a.toNat : Int) else (a.toNat : Int) - 2 * (2 ^ (n - 1) : Nat) := by
  have h3 : (2 : Nat) ^ n = 2 * 2 ^ (n - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  rw [BitVec.toInt_eq_toNat_cond, h3]
  split <;> split <;> omega

theorem num_nat {n : Nat} {k : Nat} (h : k < 2 ^ n) : (BitVec.ofNat n k).toNat = k := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem sadd_iff {n : Nat} (hn : 0 < n) (a b : BitVec n) : a.saddOverflow b = true ↔
    (a.toNat < 2 ^ (n - 1) ∧ b.toNat < 2 ^ (n - 1) ∧ 2 ^ (n - 1) ≤ a.toNat + b.toNat) ∨
      (2 ^ (n - 1) ≤ a.toNat ∧ 2 ^ (n - 1) ≤ b.toNat ∧ a.toNat + b.toNat < 3 * 2 ^ (n - 1)) := by
  have h3 : (2 : Nat) ^ n = 2 * 2 ^ (n - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have h4 : ((2 : Int) ^ (n - 1)) = ((2 ^ (n - 1) : Nat) : Int) := by rw [Int.natCast_pow]; rfl
  have ha := a.isLt
  have hb := b.isLt
  rw [h3] at ha hb
  simp only [BitVec.saddOverflow, Bool.or_eq_true, decide_eq_true_eq, int_nat hn, h4]
  generalize 2 ^ (n - 1) = H at ha hb ⊢
  generalize a.toNat = x at ha ⊢
  generalize b.toNat = y at hb ⊢
  split <;> split <;> omega

theorem ssub_iff {n : Nat} (hn : 0 < n) (a b : BitVec n) : a.ssubOverflow b = true ↔
    (a.toNat < 2 ^ (n - 1) ∧ 2 ^ (n - 1) ≤ b.toNat ∧ b.toNat ≤ a.toNat + 2 ^ (n - 1)) ∨
      (2 ^ (n - 1) ≤ a.toNat ∧ b.toNat < 2 ^ (n - 1) ∧ a.toNat < b.toNat + 2 ^ (n - 1)) := by
  have h3 : (2 : Nat) ^ n = 2 * 2 ^ (n - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have h4 : ((2 : Int) ^ (n - 1)) = ((2 ^ (n - 1) : Nat) : Int) := by rw [Int.natCast_pow]; rfl
  have ha := a.isLt
  have hb := b.isLt
  rw [h3] at ha hb
  simp only [BitVec.ssubOverflow, Bool.or_eq_true, decide_eq_true_eq, int_nat hn, h4]
  generalize 2 ^ (n - 1) = H at ha hb ⊢
  generalize a.toNat = x at ha ⊢
  generalize b.toNat = y at hb ⊢
  split <;> split <;> omega

theorem half_pos {n : Nat} (hn : 1 < n) : 2 ^ n = 2 * 2 ^ (n - 1) ∧ 2 ≤ 2 ^ (n - 1) :=
  ⟨by rw [← Nat.pow_succ']; congr 1; omega, Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) (show 1 ≤ n - 1 by omega))⟩

theorem ov_add {n : Nat} (hn : 1 < n) (a b : BitVec n) : a.saddOverflow b =
    if 2 ^ (n - 1) ≤ a.toNat then (if 2 ^ (n - 1) ≤ b.toNat then (a + BitVec.ofNat n (2 ^ (n - 1))).ult (BitVec.ofNat n 0 - b) else false)
      else (if 2 ^ (n - 1) ≤ b.toNat then false else (BitVec.ofNat n (2 ^ (n - 1) - 1) - b).ult a) := by
  obtain ⟨h3, h5⟩ := half_pos hn
  have ha := a.isLt
  have hb := b.isLt
  rw [Bool.eq_iff_iff, sadd_iff (by omega)]
  split <;> split <;> simp only [BitVec.ult, decide_eq_true_eq, Bool.false_eq_true, add_nat, sub_nat]
  · rw [num_nat (by omega), num_nat (by omega)]
    generalize 2 ^ n = T at *
    generalize 2 ^ (n - 1) = H at *
    split <;> split <;> omega
  · simp only [iff_false]; omega
  · simp only [iff_false]; omega
  · rw [num_nat (by omega)]
    generalize 2 ^ n = T at *
    generalize 2 ^ (n - 1) = H at *
    split <;> omega

theorem ov_sub {n : Nat} (hn : 1 < n) (a b : BitVec n) : a.ssubOverflow b =
    if 2 ^ (n - 1) ≤ a.toNat then (if 2 ^ (n - 1) ≤ b.toNat then false else (a + BitVec.ofNat n (2 ^ (n - 1))).ult b)
      else (if 2 ^ (n - 1) ≤ b.toNat then (b + BitVec.ofNat n (2 ^ (n - 1))).ule a else false) := by
  obtain ⟨h3, h5⟩ := half_pos hn
  have ha := a.isLt
  have hb := b.isLt
  rw [Bool.eq_iff_iff, ssub_iff (by omega)]
  split <;> split <;> simp only [BitVec.ult, BitVec.ule, decide_eq_true_eq, Bool.false_eq_true, add_nat]
  · simp only [iff_false]; omega
  · rw [num_nat (by omega)]
    generalize 2 ^ n = T at *
    generalize 2 ^ (n - 1) = H at *
    split <;> omega
  · rw [num_nat (by omega)]
    generalize 2 ^ n = T at *
    generalize 2 ^ (n - 1) = H at *
    split <;> omega
  · simp only [iff_false]; omega

theorem w_bits (w : Width) : 1 < w.bits := by cases w <;> decide

theorem addOv_ev (ρ : Env) (a b : E) : (Cnd.addOv w a b).ev ρ =
    if (isNeg w a).ev ρ = true then (if (isNeg w b).ev ρ = true then (Cnd.cmp .ult w (.bin .add a (.lit (half w))) (.bin .sub (.lit 0) b)).ev ρ else false)
      else (if (isNeg w b).ev ρ = true then false else (Cnd.cmp .ult w (.bin .sub (.lit (half w - 1)) b) a).ev ρ) := by
  rw [neg_ev, neg_ev]
  simp only [decide_eq_true_eq]
  exact ov_add (w_bits w) (a.ev ρ w) (b.ev ρ w)

theorem subOv_ev (ρ : Env) (a b : E) : (Cnd.subOv w a b).ev ρ =
    if (isNeg w a).ev ρ = true then (if (isNeg w b).ev ρ = true then false else (Cnd.cmp .ult w (.bin .add a (.lit (half w))) b).ev ρ)
      else (if (isNeg w b).ev ρ = true then (Cnd.cmp .ule w (.bin .add b (.lit (half w))) a).ev ρ else false) := by
  rw [neg_ev, neg_ev]
  simp only [decide_eq_true_eq]
  exact ov_sub (w_bits w) (a.ev ρ w) (b.ev ρ w)

theorem addLit_ev (ρ : Env) (a : E) {k : Nat} (hk : k < 2 * half w) : (addLit w a k).ev ρ = (Cnd.addOv w a (.lit k)).ev ρ := by
  show _ = BitVec.saddOverflow (a.ev ρ w) (BitVec.ofNat w.bits k)
  obtain ⟨h3, h5⟩ := half_pos (w_bits w)
  unfold addLit
  unfold half at *
  have hx := (a.ev ρ w).isLt
  rw [Bool.eq_iff_iff, sadd_iff (bits_pos w), num_nat (n := w.bits) (k := k) (by omega)]
  split <;> simp only [Cnd.ev, evCmp, E.ev, evBin, BitVec.ult, decide_eq_true_eq, add_nat]
  · rw [num_nat (by omega), num_nat (by omega)]
    generalize 2 ^ w.bits = T at *
    generalize 2 ^ (w.bits - 1) = H at *
    split <;> omega
  · rw [num_nat (by omega), num_nat (by omega)]
    generalize 2 ^ w.bits = T at *
    generalize 2 ^ (w.bits - 1) = H at *
    split <;> omega

theorem wrap_lit {H k : Nat} (h1 : H ≤ k) (h2 : k < 2 * H) : (3 * H - k) % (2 * H) = if k = H then 0 else 3 * H - k := by
  split
  · rename_i h; subst h; rw [show 3 * k - k = 2 * k by omega, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem subLit_ev (ρ : Env) (a : E) {k : Nat} (hk : k < 2 * half w) : (subLit w a k).ev ρ = (Cnd.subOv w a (.lit k)).ev ρ := by
  show _ = BitVec.ssubOverflow (a.ev ρ w) (BitVec.ofNat w.bits k)
  obtain ⟨h3, h5⟩ := half_pos (w_bits w)
  unfold subLit
  unfold half at *
  have hx := (a.ev ρ w).isLt
  rw [Bool.eq_iff_iff, ssub_iff (bits_pos w), num_nat (n := w.bits) (k := k) (by omega)]
  split <;> simp only [Cnd.ev, evCmp, E.ev, evBin, BitVec.ult, decide_eq_true_eq, add_nat]
  · rw [num_nat (by omega), num_nat (by omega)]
    generalize 2 ^ w.bits = T at *
    generalize 2 ^ (w.bits - 1) = H at *
    split <;> omega
  · rename_i hk2
    rw [num_nat (k := 2 * 2 ^ (w.bits - 1) - k) (by omega), num_nat (k := (3 * 2 ^ (w.bits - 1) - k) % (2 * 2 ^ (w.bits - 1))) (by rw [h3]; exact Nat.mod_lt _ (by omega)),
      wrap_lit (by omega) (by omega)]
    generalize 2 ^ w.bits = T at *
    generalize 2 ^ (w.bits - 1) = H at *
    split <;> split <;> omega

theorem litSub_ev (ρ : Env) (a : E) {k : Nat} (hk : k < 2 * half w) : (litSub w k a).ev ρ = (Cnd.subOv w (.lit k) a).ev ρ := by
  show _ = BitVec.ssubOverflow (BitVec.ofNat w.bits k) (a.ev ρ w)
  obtain ⟨h3, h5⟩ := half_pos (w_bits w)
  unfold litSub
  unfold half at *
  have hx := (a.ev ρ w).isLt
  rw [Bool.eq_iff_iff, ssub_iff (bits_pos w), num_nat (n := w.bits) (k := k) (by omega)]
  split <;> simp only [Cnd.ev, evCmp, E.ev, evBin, BitVec.ult, decide_eq_true_eq, add_nat]
  · rw [num_nat (by omega), num_nat (by omega)]
    generalize 2 ^ w.bits = T at *
    generalize 2 ^ (w.bits - 1) = H at *
    split <;> omega
  · rw [num_nat (by omega), num_nat (by omega)]
    generalize 2 ^ w.bits = T at *
    generalize 2 ^ (w.bits - 1) = H at *
    split <;> omega

theorem bias {n : Nat} (hn : 1 < n) (a b : BitVec n) :
    (a + BitVec.ofNat n (2 ^ (n - 1))).ult (b + BitVec.ofNat n (2 ^ (n - 1))) = a.slt b ∧ (a + BitVec.ofNat n (2 ^ (n - 1))).ule (b + BitVec.ofNat n (2 ^ (n - 1))) = a.sle b := by
  obtain ⟨h3, h5⟩ := half_pos hn
  have ha := a.isLt
  have hb := b.isLt
  simp only [BitVec.ult, BitVec.ule, BitVec.slt, BitVec.sle, add_nat, int_nat (show 0 < n by omega)]
  rw [num_nat (by omega)]
  generalize 2 ^ n = T at *
  generalize 2 ^ (n - 1) = H at *
  constructor <;> rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq] <;> split <;> split <;> split <;> split <;> omega

theorem add_swap (ρ : Env) (a b : E) : (Cnd.addOv w a b).ev ρ = (Cnd.addOv w b a).ev ρ := by
  show BitVec.saddOverflow _ _ = BitVec.saddOverflow _ _
  unfold BitVec.saddOverflow
  rw [Int.add_comm]

theorem carry_ev (ρ : Env) (a b : E) : (Cnd.cmp .ult w (.bin .sub (.lit (2 * half w - 1)) b) a).ev ρ = (Cnd.carry w a b).ev ρ := by
  show (BitVec.ofNat w.bits (2 * half w - 1) - b.ev ρ w).ult (a.ev ρ w) = BitVec.uaddOverflow (a.ev ρ w) (b.ev ρ w)
  obtain ⟨h3, h5⟩ := half_pos (w_bits w)
  have hx := (a.ev ρ w).isLt
  have hy := (b.ev ρ w).isLt
  unfold half
  rw [Bool.eq_iff_iff]
  simp only [BitVec.uaddOverflow, BitVec.ult, decide_eq_true_eq, sub_nat]
  rw [num_nat (by omega)]
  generalize 2 ^ w.bits = T at *
  generalize 2 ^ (w.bits - 1) = H at *
  split <;> omega

theorem wide_num (x : BitVec 64) : (BitVec.ofNat 64 (2 ^ 32)).ule (x + BitVec.ofNat 64 (2 ^ 31)) = (x != (x.setWidth 32).signExtend 64) := by
  have hx := x.isLt
  have h1 : ((x.setWidth 32).signExtend 64).toNat = if 2147483648 ≤ x.toNat % 4294967296 then x.toNat % 4294967296 + 18446744069414584320 else x.toNat % 4294967296 := by
    have h2 : (x.setWidth 32).toNat = x.toNat % 4294967296 := BitVec.toNat_setWidth ..
    have h3 := (x.setWidth 32).isLt
    rw [BitVec.toNat_signExtend, BitVec.toNat_setWidth, BitVec.msb_eq_decide, Nat.mod_eq_of_lt (Nat.lt_trans h3 (by decide)), h2]
    by_cases h : 2147483648 ≤ x.toNat % 4294967296
    · rw [ite_eq_left h, ite_eq_left (decide_eq_true h)]
    · rw [ite_eq_right h, ite_eq_right (by rw [decide_eq_false h]; decide)]
      rfl
  have h4 : (x + BitVec.ofNat 64 (2 ^ 31)).toNat = if x.toNat + 2147483648 < 18446744073709551616 then x.toNat + 2147483648 else x.toNat + 2147483648 - 18446744073709551616 :=
    add_nat x (BitVec.ofNat 64 (2 ^ 31))
  have h5 : (BitVec.ofNat 64 (2 ^ 32)).toNat = 4294967296 := rfl
  rw [Bool.eq_iff_iff, bne_iff_ne, ne_eq, ← BitVec.toNat_inj, h1, BitVec.ule, decide_eq_true_eq, h4, h5]
  have hx : x.toNat < 18446744073709551616 := hx
  generalize x.toNat = v at hx
  have h6 := Nat.div_add_mod v 4294967296
  have h7 := Nat.mod_lt v (show 4294967296 > 0 by decide)
  generalize v % 4294967296 = r at h6 h7
  generalize v / 4294967296 = q at h6
  subst h6
  clear h1 h4 h5
  split <;> split <;> omega

theorem wide_ev (ρ : Env) (o : Cmp) (a b : E) (h : widened o w a b = true) :
    (Cnd.cmp .ule .x (.lit (2 ^ 32)) (.bin .add a (.lit (2 ^ 31)))).ev ρ = (Cnd.cmp o w a b).ev ρ := by
  unfold widened at h
  split at h
  · rename_i e'
    unfold sameLow at h
    split at h
    · rename_i i j
      rw [beq_iff_eq] at h
      subst h
      show (BitVec.ofNat 64 (2 ^ 32)).ule ((ρ i).at64 + BitVec.ofNat 64 (2 ^ 31)) = ((ρ i).at64 != (ρ i).at32.signExtend 64)
      have h1 : (ρ i).at32 = (ρ i).at64.setWidth 32 := by
        cases ρ i with
        | w v => show v = (v.setWidth 64).setWidth 32; apply BitVec.eq_of_toNat_eq; have := v.isLt; simp only [BitVec.toNat_setWidth]; omega
        | x v => rfl
      rw [h1]
      exact wide_num _
    · cases h
  · cases h

end

variable {rw : Width} {sk : Nat → Bool} {C : Calls} {F : Nat → List Val → Mem → Out rw}

theorem ite_run (c : Cnd) (t f : Q) (n : Nat) (ρ : Env) (m : Mem) :
    (Q.ite c t f).run sk C F n ρ m = if c.ev ρ = true then t.run sk C F n ρ m else f.run sk C F n ρ m := rfl

theorem ovAdd_run (w : Width) (a b : E) (t f o : Q) (n : Nat) (ρ : Env) (m : Mem) (h : (Cnd.addOv w a b).ev ρ = false → f = o) :
    (ovAdd w a b t f o).run sk C F n ρ m = if (Cnd.addOv w a b).ev ρ = true then t.run sk C F n ρ m else f.run sk C F n ρ m := by
  have h1 := addOv_ev (w := w) ρ a b
  unfold ovAdd
  simp only [ite_run]
  by_cases h2 : (isNeg w a).ev ρ = true <;> by_cases h3 : (isNeg w b).ev ρ = true <;>
    simp only [h2, h3, ite_true, ite_false, Bool.false_eq_true] at h1 ⊢ <;> rw [h1] <;>
    simp only [Bool.false_eq_true, ite_false] <;> rw [h h1]

theorem ovSub_run (w : Width) (a b : E) (t f o : Q) (n : Nat) (ρ : Env) (m : Mem) (h : (Cnd.subOv w a b).ev ρ = false → f = o) :
    (ovSub w a b t f o).run sk C F n ρ m = if (Cnd.subOv w a b).ev ρ = true then t.run sk C F n ρ m else f.run sk C F n ρ m := by
  have h1 := subOv_ev (w := w) ρ a b
  unfold ovSub
  simp only [ite_run]
  by_cases h2 : (isNeg w a).ev ρ = true <;> by_cases h3 : (isNeg w b).ev ρ = true <;>
    simp only [h2, h3, ite_true, ite_false, Bool.false_eq_true] at h1 ⊢ <;> rw [h1] <;>
    simp only [Bool.false_eq_true, ite_false] <;> rw [h h1]

theorem twice_run (c d : Cnd) (t f : Q) (n : Nat) (ρ : Env) (m : Mem) (h : d.ev ρ = c.ev ρ) :
    (twice c d t f).run sk C F n ρ m = if c.ev ρ = true then t.run sk C F n ρ m else f.run sk C F n ρ m := by
  unfold twice
  simp only [ite_run, h]
  by_cases h1 : c.ev ρ = true <;> simp [h1]

theorem branch_run (c : Cnd) : ∀ (t f : Q) (n : Nat) (ρ : Env) (m : Mem),
    (branch c t f).run sk C F n ρ m = if c.ev ρ = true then t.run sk C F n ρ m else f.run sk C F n ρ m := by
  induction c with
  | tt | ff | bit => exact fun t f n ρ m => rfl
  | not c ih =>
    intro t f n ρ m
    simp only [branch, ih, Cnd.ev]
    by_cases h : c.ev ρ = true <;> simp [h]
  | and a b iha ihb =>
    intro t f n ρ m
    simp only [branch]
    split
    · simp only [iha, ihb, Cnd.ev]
      by_cases h1 : a.ev ρ = true <;> by_cases h2 : b.ev ρ = true <;> simp [h1, h2]
    · rfl
  | or a b iha ihb =>
    intro t f n ρ m
    simp only [branch]
    split
    · simp only [iha, ihb, Cnd.ev]
      by_cases h1 : a.ev ρ = true <;> by_cases h2 : b.ev ρ = true <;> simp [h1, h2]
    · rfl
  | carry w a b => exact fun t f n ρ m => by simp only [branch, ite_run, carry_ev]
  | cmp o w a b =>
    intro t f n ρ m
    simp only [branch]
    split
    · rename_i h; simp only [ite_run, wide_ev ρ o a b h]
    · have h1 := bias (w_bits w) (a.ev ρ w) (b.ev ρ w)
      split
      · refine twice_run _ _ _ _ _ _ _ ?_
        exact h1.1
      · refine twice_run _ _ _ _ _ _ _ ?_
        exact h1.2
      · rfl
  | addOv w a b =>
    intro t f n ρ m
    simp only [branch]
    split
    · rename_i k h
      split
      · rename_i hk; rw [litOf_eq h, ite_run, addLit_ev ρ a hk]
      · rfl
    · rename_i k h _
      split
      · rename_i hk; rw [litOf_eq h, ite_run, addLit_ev ρ b hk, add_swap]
      · rfl
    · split
      · exact ovAdd_run _ _ _ _ _ _ _ _ _ fun _ => rfl
      · rw [ite_run]
        split
        · rename_i h
          rw [ovAdd_run _ _ _ _ _ _ _ _ _ fun _ => rfl, ite_eq_left h]
        · rfl
  | subOv w a b =>
    intro t f n ρ m
    simp only [branch]
    split
    · rename_i k h
      split
      · rename_i hk; rw [litOf_eq h, ite_run, subLit_ev ρ a hk]
      · rfl
    · rename_i k h _
      split
      · rename_i hk; rw [litOf_eq h, ite_run, litSub_ev ρ b hk]
      · rfl
    · split
      · exact ovSub_run _ _ _ _ _ _ _ _ _ fun _ => rfl
      · rw [ite_run]
        split
        · rename_i h
          rw [ovSub_run _ _ _ _ _ _ _ _ _ fun _ => rfl, ite_eq_left h]
        · rfl

def DOn (D : Defs) (ρ : Env) (n : Nat) : Prop := ∀ p ∈ D, p.1 < n ∧ rbelow p.1 p.2.2 = true ∧ ρ p.1 = Val.mk p.2.1 (p.2.2.ev ρ p.2.1)

theorem set_agree (ρ : Env) (n : Nat) (v : Val) : Agree n (ρ.set n v) ρ := fun i hi => by
  have h : (i == n) = false := beq_false_of_ne (by omega)
  show (bif (i == n) then v else ρ i) = ρ i
  rw [h]
  rfl

theorem DOn.step {D : Defs} {ρ : Env} {n : Nat} (h : DOn D ρ n) (v : Val) : DOn D (ρ.set n v) (n + 1) := fun p hp => by
  obtain ⟨h1, h2, h3⟩ := h p hp
  have h4 : Agree p.1 (ρ.set n v) ρ := fun i hi => set_agree ρ n v i (by omega)
  exact ⟨by omega, h2, by rw [set_agree ρ n v p.1 h1, h3, rev_agree h4 _ h2]⟩

theorem DOn.put {D : Defs} {ρ : Env} {n : Nat} (h : DOn D ρ n) (w : Width) (r : Rhs) : DOn (put D n w r) (ρ.set n (Val.mk w (r.ev ρ w))) (n + 1) := by
  unfold Chk.put
  split
  · rename_i hr
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · refine ⟨Nat.lt_succ_self n, hr, ?_⟩
      show (ρ.set n _) n = _
      rw [rev_agree (set_agree ρ n _) r hr]
      unfold Env.set
      rw [Nat.beq_refl]
      rfl
    · exact h.step _ p hp
  · exact h.step _

theorem defAt_mem : ∀ {D : Defs} {i : Nat} {d : Width × Rhs}, defAt D i = some d → (i, d) ∈ D
  | [], _, _, h => by cases h
  | (j, e) :: t, i, d, h => by
    unfold defAt at h
    split at h
    · rename_i hj; cases h; subst hj; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (defAt_mem h)

theorem var_def {D : Defs} {ρ : Env} {n i : Nat} {w : Width} {r : Rhs} (h : DOn D ρ n) (e : defAt D i = some (w, r)) : (E.var w i).ev ρ w = r.ev ρ w := by
  have h1 := (h _ (defAt_mem e)).2.2
  cases w
  · show of32 .w (ρ i).at32 = _
    rw [h1]; rfl
  · show of64 .x (ρ i).at64 = _
    rw [h1]; rfl

def bv (w : Width) (b : Bool) : BitVec w.bits := if b then 1#w.bits else 0#w.bits

theorem xor_one : ∀ (w : Width) (b : Bool), bv w b ^^^ BitVec.ofNat w.bits 1 = bv w (!b)
  | .w, true => by decide
  | .w, false => by decide
  | .x, true => by decide
  | .x, false => by decide

theorem xor_two : ∀ (w : Width) (a b : Bool), bv w a ^^^ bv w b = bv w ((a && !b) || (!a && b))
  | .w, true, true => by decide
  | .w, true, false => by decide
  | .w, false, true => by decide
  | .w, false, false => by decide
  | .x, true, true => by decide
  | .x, true, false => by decide
  | .x, false, true => by decide
  | .x, false, false => by decide

theorem boolE_ok {D : Defs} {ρ : Env} {n : Nat} (h : DOn D ρ n) (f : Nat) : ∀ (w : Width) (e : E) (c : Cnd), boolE D f w e = some c → e.ev ρ w = bv w (c.ev ρ) := by
  induction f with
  | zero => intro w e c hc; cases hc
  | succ f ih =>
    intro w e c hc
    unfold boolE at hc
    split at hc
    · split at hc
      · rename_i h1; cases hc; subst h1; rfl
      · split at hc
        · rename_i h1; cases hc; subst h1; rfl
        · cases hc
    · rename_i k i
      split at hc
      · cases hc
      · rename_i hk
        have hk : k = w := Classical.not_not.1 hk
        subst hk
        split at hc
        · rename_i w' c' a b hd
          split at hc
          · cases hc
          · rename_i hw
            have hw : w' = k := Classical.not_not.1 hw
            subst hw
            rw [var_def h hd]
            split at hc
            · rename_i hab
              obtain ⟨rfl, rfl⟩ := hab
              cases hc
              show (if c.ev ρ = true then _ else _) = _
              cases c.ev ρ <;> rfl
            · split at hc
              · rename_i hab
                obtain ⟨rfl, rfl⟩ := hab
                cases hc
                show (if c'.ev ρ = true then _ else _) = bv _ (!c'.ev ρ)
                cases c'.ev ρ <;> rfl
              · cases hc
        · rename_i w' e' hd
          split at hc
          · rename_i hw
            subst hw
            rw [var_def h hd]
            exact ih _ _ _ hc
          · cases hc
        · cases hc
    · split at hc
      · rename_i a b h1 h2
        cases hc
        show evBin .and _ _ = _
        rw [ih _ _ _ h1, ih _ _ _ h2]
        show _ = bv w (a.ev ρ && b.ev ρ)
        cases a.ev ρ <;> cases b.ev ρ <;> cases w <;> rfl
      · cases hc
    · split at hc
      · rename_i a b h1 h2
        cases hc
        show evBin .or _ _ = _
        rw [ih _ _ _ h1, ih _ _ _ h2]
        show _ = bv w (a.ev ρ || b.ev ρ)
        cases a.ev ρ <;> cases b.ev ρ <;> cases w <;> rfl
      · cases hc
    · split at hc
      · rename_i hm
        subst hm
        rw [Option.map_eq_some_iff] at hc
        obtain ⟨c1, h1, rfl⟩ := hc
        show evBin .xor _ _ = _
        rw [ih _ _ _ h1]
        exact xor_one w _
      · cases hc
    · split at hc
      · rename_i a b h1 h2
        cases hc
        show evBin .xor _ _ = _
        rw [ih _ _ _ h1, ih _ _ _ h2]
        show _ = bv w ((a.ev ρ && !b.ev ρ) || (!a.ev ρ && b.ev ρ))
        exact xor_two w _ _
      · cases hc
    · cases hc

theorem onBool_ok (ρ : Env) (o : Cmp) (w : Width) (m : Nat) (c : Cnd) : (onBool o w m c).ev ρ = evCmp o (bv w (c.ev ρ)) (BitVec.ofNat w.bits m) := by
  unfold onBool bv
  split <;> rename_i h1 h2 <;> cases hc : c.ev ρ <;> simp only [Cnd.ev, hc, h1, h2, ite_true, ite_false, Bool.false_eq_true, Bool.not_true, Bool.not_false]

theorem sawBit_ok {D : Defs} {ρ : Env} {n : Nat} (h : DOn D ρ n) (f : Nat) : ∀ (w : Width) (e : E) (k : Nat), (sawBit D f w e k).ev ρ = (e.ev ρ w).getLsbD k := by
  induction f with
  | zero => exact fun w e k => rfl
  | succ f ih =>
    intro w e k
    unfold sawBit
    split
    · simp only [Cnd.ev, ih, E.ev, evBin, BitVec.getLsbD_or]
    · simp only [Cnd.ev, ih, E.ev, evBin, BitVec.getLsbD_and]
    · split
      · rfl
      · rename_i v i hk
        have hk : v = w := Classical.not_not.1 hk
        subst hk
        split
        · rename_i w' o a b hd
          split
          · rename_i ho
            rw [ih, var_def h (by rw [← ho.1]; exact hd)]
            rfl
          · rfl
        · rfl
    · rfl

theorem or_zero {n : Nat} (a b : BitVec n) : ((a ||| b) == 0#n) = ((a == 0#n) && (b == 0#n)) := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq]
  exact BitVec.or_eq_zero_iff

theorem sawZero_ok {D : Defs} {ρ : Env} {n : Nat} (h : DOn D ρ n) (f : Nat) : ∀ (w : Width) (e : E), (sawZero D f w e).ev ρ = (e.ev ρ w == 0#w.bits) := by
  induction f with
  | zero => exact fun w e => rfl
  | succ f ih =>
    intro w e
    unfold sawZero
    split
    · simp only [Cnd.ev, ih, E.ev, evBin, or_zero]
    · split
      · rfl
      · rename_i v i hk
        have hk : v = w := Classical.not_not.1 hk
        subst hk
        split
        · rename_i w' a b hd
          split
          · rename_i ho
            rw [var_def h (by rw [← ho]; exact hd)]
            simp only [Cnd.ev, ih, Rhs.ev, E.ev, evBin, or_zero]
          · rfl
        · rfl
    · rfl

theorem saw_ok {D : Defs} {ρ : Env} {n : Nat} (h : DOn D ρ n) (c : Cnd) : (saw D c).ev ρ = c.ev ρ := by
  induction c with
  | not c ih => simp only [saw, Cnd.ev, ih]
  | and a b iha ihb => simp only [saw, Cnd.ev, iha, ihb]
  | or a b iha ihb => simp only [saw, Cnd.ev, iha, ihb]
  | bit w e k =>
    show (saw D (.bit w e k)).ev ρ = (e.ev ρ w).getLsbD k
    unfold saw
    split
    · rename_i c hc
      rw [boolE_ok h _ _ _ _ hc]
      split
      · rename_i hk; subst hk
        cases c.ev ρ <;> cases w <;> rfl
      · rename_i hk
        show false = _
        unfold bv
        split
        · rw [BitVec.getLsbD_one, decide_eq_false hk, Bool.and_false]
        · rw [BitVec.getLsbD_zero]
    · exact sawBit_ok h _ _ _ _
  | cmp o w a b =>
    cases b with
    | lit m =>
      show (saw D (.cmp o w a (.lit m))).ev ρ = evCmp o (a.ev ρ w) (BitVec.ofNat w.bits m)
      simp only [saw]
      split
      · rename_i c hc
        rw [boolE_ok h _ _ _ _ hc]
        exact onBool_ok _ _ _ _ _
      · split
        · rename_i hm
          subst hm
          split
          · exact sawZero_ok h _ _ _
          · show (!(sawZero D 6 w a).ev ρ) = _
            rw [sawZero_ok h]
            rfl
          · rfl
        · rfl
    | _ => rfl
  | _ => rfl

theorem low_zero {n k : Nat} (h0 : 0 < k) (hk : k < n) (a : BitVec n) :
    (a &&& BitVec.ofNat n (2 ^ k - 1) == 0#n) = (a <<< (n - k) == 0#n) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor <;> intro h <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
    by_cases h1 : i < n - k
    · simp [h1]
    · have h2 := congrArg (fun x => x.getLsbD (i - (n - k))) h
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one, BitVec.getLsbD_zero] at h2
      rw [decide_eq_true (by omega : i - (n - k) < n), decide_eq_true (by omega : i - (n - k) < k)] at h2
      simp only [Bool.and_true] at h2
      rw [h2]; simp
  · rw [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one, BitVec.getLsbD_zero]
    by_cases h1 : i < k
    · have h2 := congrArg (fun x => x.getLsbD (i + (n - k))) h
      simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero] at h2
      rw [decide_eq_true (by omega : i + (n - k) < n), decide_eq_false (by omega : ¬i + (n - k) < n - k), show i + (n - k) - (n - k) = i by omega] at h2
      simp only [Bool.not_false, Bool.true_and] at h2
      rw [h2, Bool.false_and]
    · simp [h1]

theorem maskOf_ok {w : Width} {m k : Nat} (h : maskOf w m = some k) : m = 2 ^ k - 1 ∧ 0 < k ∧ k < w.bits := by
  unfold maskOf at h
  dsimp only at h
  split at h
  · rename_i h1; cases h; exact ⟨by omega, h1.2⟩
  · cases h

theorem lowOf_ok {D : Defs} {ρ : Env} {n : Nat} (h : DOn D ρ n) {w : Width} {e a : E} {k : Nat} (he : lowOf D w e = some (a, k)) :
    (e.ev ρ w == 0#w.bits) = ((E.shi .lsl a (w.bits - k)).ev ρ w == 0#w.bits) := by
  have key : ∀ {m : Nat}, maskOf w m = some k → ((E.bin .and a (.lit m)).ev ρ w == 0#w.bits) = ((E.shi .lsl a (w.bits - k)).ev ρ w == 0#w.bits) := by
    intro m hm
    obtain ⟨rfl, h1, h2⟩ := maskOf_ok hm
    exact low_zero h1 h2 (a.ev ρ w)
  unfold lowOf at he
  split at he
  · rw [Option.map_eq_some_iff] at he
    obtain ⟨k', hk, h2⟩ := he
    cases h2
    exact key hk
  · split at he
    · cases he
    · rename_i hv
      have hv := Classical.not_not.1 hv
      subst hv
      split at he
      · rename_i w' a' m hd
        split at he
        · rename_i hw
          subst hw
          rw [Option.map_eq_some_iff] at he
          obtain ⟨k', hk, h2⟩ := he
          cases h2
          rw [var_def h hd]
          exact key hk
        · cases he
      · cases he
  · cases he

theorem bit_low {n : Nat} (hn : 1 < n) (a : BitVec n) : a.getLsbD 0 = (a <<< (n - 1) != 0#n) := by
  have h : (a &&& 1#n == 0#n) = (a <<< (n - 1) == 0#n) := low_zero (n := n) (k := 1) (by omega) hn a
  have h0 : a &&& 1#n = if a.getLsbD 0 = true then 1#n else 0#n := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_one]
    by_cases h3 : i = 0
    · subst h3
      cases h4 : a.getLsbD 0
      · simp
      · rw [ite_eq_left rfl, BitVec.getLsbD_one]; simp [hi]
    · rw [decide_eq_false h3]
      split
      · rw [BitVec.getLsbD_one, decide_eq_false h3]; simp
      · rw [BitVec.getLsbD_zero]; simp
  have h1 : (1#n == 0#n) = false := by
    rw [beq_eq_false_iff_ne]
    intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega)), Nat.zero_mod] at this
    cases this
  rw [bne, ← h, h0]
  cases a.getLsbD 0
  · simp
  · rw [ite_eq_left rfl, h1]; rfl

theorem top_sub {n : Nat} (a : BitVec n) : (BitVec.ofNat n (2 ^ n - 1) - a).toNat = 2 ^ n - 1 - a.toNat := by
  have := a.isLt
  rw [← not_all, BitVec.toNat_not]

theorem wraps_nat {n : Nat} (a b : BitVec n) : (BitVec.ofNat n (2 ^ n - 1) - a).ult b = decide (2 ^ n ≤ a.toNat + b.toNat) := by
  have := a.isLt
  have := b.isLt
  rw [BitVec.ult, top_sub, decide_eq_decide]
  omega

theorem zero_nat {n : Nat} (b : BitVec n) : (b == 0#n) = decide (b.toNat = 0) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h; rw [h]; simp
  · intro h; exact BitVec.eq_of_toNat_eq (by simpa using h)

theorem add_lt {n : Nat} (a b : BitVec n) : (a + b).ult a = (BitVec.ofNat n (2 ^ n - 1) - a).ult b := by
  have := a.isLt
  have := b.isLt
  rw [wraps_nat, BitVec.ult, add_nat, decide_eq_decide]
  split <;> omega

theorem lt_add {n : Nat} (a b : BitVec n) : a.ult (a + b) = (!(b == 0#n) && !(BitVec.ofNat n (2 ^ n - 1) - a).ult b) := by
  have := a.isLt
  have := b.isLt
  rw [wraps_nat, BitVec.ult, add_nat, zero_nat, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  split <;> omega

theorem sub_lt {n : Nat} (a b : BitVec n) : (a - b).ult a = (!(b == 0#n) && b.ule a) := by
  have := a.isLt
  have := b.isLt
  rw [BitVec.ult, sub_nat, zero_nat, BitVec.ule, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  split <;> omega

theorem lt_sub {n : Nat} (a b : BitVec n) : a.ult (a - b) = a.ult b := by
  have := a.isLt
  have := b.isLt
  rw [BitVec.ult, sub_nat, BitVec.ult, decide_eq_decide]
  split <;> omega

theorem sumOf_ok {D : Defs} {ρ : Env} {n : Nat} (h : DOn D ρ n) {w : Width} {e p q : E} {o : Bin} (he : sumOf D w e = some (o, p, q)) :
    e.ev ρ w = evBin o (p.ev ρ w) (q.ev ρ w) := by
  unfold sumOf at he
  split at he
  · cases he; rfl
  · cases he; rfl
  · split at he
    · cases he
    · rename_i hv
      have hv := Classical.not_not.1 hv
      subst hv
      split at he
      · rename_i w' o' a b hd
        split at he
        · rename_i hw
          cases he
          rw [var_def h (by rw [← hw.1]; exact hd)]
          rfl
        · cases he
      · cases he
  · cases he

theorem ltOf_ok {D : Defs} {ρ : Env} {n : Nat} (h : DOn D ρ n) {w : Width} {x a : E} {c : Cnd} (hc : ltOf D w x a = some c) :
    c.ev ρ = (x.ev ρ w).ult (a.ev ρ w) := by
  unfold ltOf at hc
  rw [Option.or_eq_some_iff] at hc
  rcases hc with hc | ⟨_, hc⟩
  · unfold firstLt at hc
    split at hc
    · rename_i p q hs
      have h1 := sumOf_ok h hs
      split at hc
      · rename_i hp; subst hp; cases hc
        rw [h1]; exact (add_lt _ _).symm
      · split at hc
        · rename_i hp; subst hp; cases hc
          rw [h1]
          exact ((congrArg (fun z => BitVec.ult z _) (BitVec.add_comm _ _)).trans (add_lt _ _)).symm
        · cases hc
    · rename_i p q hs
      have h1 := sumOf_ok h hs
      split at hc
      · rename_i hp; subst hp; cases hc
        rw [h1]; exact (sub_lt _ _).symm
      · cases hc
    · cases hc
  · unfold lastLt at hc
    split at hc
    · rename_i p q hs
      have h1 := sumOf_ok h hs
      split at hc
      · rename_i hp; subst hp; cases hc
        rw [h1]; exact (lt_add _ _).symm
      · split at hc
        · rename_i hp; subst hp; cases hc
          rw [h1]
          exact ((congrArg (fun z => BitVec.ult _ z) (BitVec.add_comm _ _)).trans (lt_add _ _)).symm
        · cases hc
    · rename_i p q hs
      have h1 := sumOf_ok h hs
      split at hc
      · rename_i hp; subst hp; cases hc
        rw [h1]; exact (lt_sub _ _).symm
      · cases hc
    · cases hc

theorem order_ok {D : Defs} {ρ : Env} {n : Nat} (h : DOn D ρ n) (o : Cmp) (w : Width) (x a : E) : (order D o w x a).ev ρ = (Cnd.cmp o w x a).ev ρ := by
  unfold order
  split
  · cases hc : ltOf D w x a with
    | none => rfl
    | some c => exact ltOf_ok h hc
  · cases hc : ltOf D w a x with
    | none => rfl
    | some c =>
      show (!c.ev ρ) = (x.ev ρ w).ule (a.ev ρ w)
      rw [ltOf_ok h hc, BitVec.ule_eq_not_ult]
  · rfl

theorem carry_ok (ρ : Env) (w : Width) (a b : E) : (wraps w a b).ev ρ = (Cnd.carry w a b).ev ρ := by
  show BitVec.ult _ _ = _
  refine (wraps_nat _ _).trans ?_
  simp only [Cnd.ev, BitVec.uaddOverflow, ge_iff_le]

theorem flush_ok {D : Defs} {ρ : Env} {n : Nat} (h : DOn D ρ n) (c : Cnd) : (flush D c).ev ρ = c.ev ρ := by
  induction c with
  | not c ih => simp only [flush, Cnd.ev, ih]
  | and a b iha ihb => simp only [flush, Cnd.ev, iha, ihb]
  | or a b iha ihb => simp only [flush, Cnd.ev, iha, ihb]
  | bit w e k =>
    unfold flush
    split
    · rename_i h1
      subst h1
      exact (bit_low (w_bits w) (e.ev ρ w)).symm
    · rfl
  | carry w a b => exact carry_ok ρ w a b
  | cmp o w a b =>
    unfold flush
    split
    · rename_i h1
      obtain ⟨rfl, h2⟩ := h1
      split
      · rename_i a' k hk
        have h3 := lowOf_ok h hk
        rcases h2 with rfl | rfl
        · exact h3.symm
        · exact congrArg not h3.symm
      · rfl
    · exact order_ok h _ _ _ _
  | _ => rfl

theorem facs_ok {a b x : E} {c : Nat} (h : facs a b = some (c, x)) (ρ : Env) :
    smulh (a.ev ρ .x) (b.ev ρ .x) = smulh (BitVec.ofNat 64 c) (x.ev ρ .x) ∧ BitVec.mul (a.ev ρ .x) (b.ev ρ .x) = BitVec.mul (BitVec.ofNat 64 c) (x.ev ρ .x) := by
  unfold facs at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h
    refine ⟨?_, BitVec.mul_comm _ _⟩
    unfold smulh
    rw [Int.mul_comm]
    rfl
  · cases h

theorem mulFit_ok {D : Defs} {ρ : Env} {n : Nat} (h : DOn D ρ n) (i j k : Nat) :
    (mulFit D i j k).ev ρ = (Cnd.cmp .eq .x (.var .x i) (.shi .asr (.var .x j) k)).ev ρ := by
  unfold mulFit
  split
  · rename_i a b p q h1 h2
    split
    · rename_i c x d y f1 f2
      split
      · rename_i hc
        obtain ⟨rfl, rfl, rfl, h3, h4⟩ := hc
        have e1 := var_def h h1
        have e2 := var_def h h2
        show decide _ = ((E.var .x i).ev ρ .x == ((E.var .x j).ev ρ .x).sshiftRight 63)
        rw [e1, e2]
        show _ = (smulh (a.ev ρ .x) (b.ev ρ .x) == (BitVec.mul (p.ev ρ .x) (q.ev ρ .x)).sshiftRight 63)
        rw [(facs_ok f1 ρ).1, (facs_ok f2 ρ).2]
        exact (mul_fits _ h3 h4 _).symm
      · rfl
    · rfl
  · rfl

theorem valOf_ok {D : Defs} {ρ : Env} {n : Nat} (h : DOn D ρ n) (w : Width) (e : E) : (valOf D w e).ev ρ w = e.ev ρ w := by
  unfold valOf
  split
  · rename_i v i
    split
    · rename_i hv
      subst hv
      split
      · rename_i w' e hd
        split
        · rename_i hw
          subst hw
          exact (var_def h hd).symm
        · rfl
      · rfl
    · rfl
  · rfl

theorem rem_mask {n k : Nat} (hk : k < n) (a : BitVec n) :
    a - a / BitVec.ofNat n (2 ^ k) * BitVec.ofNat n (2 ^ k) = a &&& BitVec.ofNat n (2 ^ k - 1) := by
  have h1 : 2 ^ k < 2 ^ n := Nat.pow_lt_pow_right (by decide) hk
  have h2 := Nat.two_pow_pos k
  have h3 := a.isLt
  have h4 := Nat.div_mul_le_self a.toNat (2 ^ k)
  have h5 : (a / BitVec.ofNat n (2 ^ k) * BitVec.ofNat n (2 ^ k)).toNat = a.toNat / 2 ^ k * 2 ^ k := by
    rw [BitVec.toNat_mul, BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h5]; exact h4), h5, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 2 ^ k - 1) (by omega),
    Nat.and_two_pow_sub_one_eq_mod]
  have h6 := Nat.div_add_mod a.toNat (2 ^ k)
  rw [Nat.mul_comm] at h6
  omega

theorem remR_ok {D : Defs} {ρ : Env} {n : Nat} (h : DOn D ρ n) (w : Width) (r : Rhs) : (remR D w r).ev ρ w = r.ev ρ w := by
  unfold remR
  split
  · rename_i a b
    split
    · rename_i q c h1
      split
      · rename_i a' c' h2
        split
        · rename_i k h3
          split
          · rename_i hc
            obtain ⟨rfl, rfl, h4⟩ := hc
            have e1 := valOf_ok h w b
            have e2 := valOf_ok h w q
            rw [h1] at e1
            rw [h2] at e2
            have hk : k < w.bits := by
              unfold maskOf at h3
              dsimp only at h3
              split at h3
              · rename_i hx; cases h3; exact hx.2.2
              · cases h3
            show a'.ev ρ w &&& BitVec.ofNat w.bits (c' - 1) = a'.ev ρ w - b.ev ρ w
            rw [← e1]
            show _ = a'.ev ρ w - q.ev ρ w * BitVec.ofNat w.bits c'
            rw [← e2]
            show _ = a'.ev ρ w - a'.ev ρ w / BitVec.ofNat w.bits c' * BitVec.ofNat w.bits c'
            rw [h4]
            exact (rem_mask hk _).symm
          · rfl
        · rfl
      · rfl
    · rfl
  · rfl

theorem prod_ok {D : Defs} {ρ : Env} {n : Nat} (h : DOn D ρ n) (c : Cnd) : (prod D c).ev ρ = c.ev ρ := by
  fun_induction prod D c with
  | case1 i j k => exact mulFit_ok h i j k
  | case2 i j k => simp only [Cnd.ev, mulFit_ok h i j k]; rfl
  | case3 c ih => simp only [Cnd.ev, ih]
  | case4 a b iha ihb => simp only [Cnd.ev, iha, ihb]
  | case5 a b iha ihb => simp only [Cnd.ev, iha, ihb]
  | case6 => rfl

theorem sawR_ok {D : Defs} {ρ : Env} {n : Nat} (h : DOn D ρ n) (r : Rhs) (w : Width) : (sawR D r).ev ρ w = r.ev ρ w := by
  cases r <;> simp only [sawR, Rhs.ev, flush_ok h, saw_ok h, prod_ok h]

theorem mask_low {n k : Nat} (hk : k ≤ n) (a : BitVec n) : (a <<< (n - k)) >>> (n - k) = a &&& BitVec.ofNat n (2 ^ k - 1) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  by_cases h : i < k
  · simp only [decide_eq_true hi, decide_eq_true h, decide_eq_true (show n - k + i < n by omega), decide_eq_false (show ¬ n - k + i < n - k by omega),
      Bool.not_false, Bool.true_and, Bool.and_true, Nat.add_sub_cancel_left]
  · simp only [decide_eq_false h, decide_eq_false (show ¬ n - k + i < n by omega), Bool.false_and, Bool.and_false]

theorem maskE_ok (ρ : Env) (w : Width) (e : E) : (maskE w e).ev ρ w = e.ev ρ w := by
  unfold maskE
  split
  · rename_i e m
    split
    · rename_i k hk
      split
      · unfold maskOf at hk
        dsimp only at hk
        split at hk
        · rename_i hc
          cases hk
          obtain ⟨h1, _, h3⟩ := hc
          show (e.ev ρ w <<< (w.bits - _)) >>> (w.bits - _) = e.ev ρ w &&& BitVec.ofNat w.bits m
          rw [mask_low (Nat.le_of_lt h3), ← h1, Nat.add_sub_cancel]
        · cases hk
      · rfl
    · rfl
  · rfl

theorem maskR_ok (ρ : Env) (w : Width) (r : Rhs) : (maskR w r).ev ρ w = r.ev ρ w := by
  cases r with
  | val e => exact maskE_ok ρ w e
  | sel c a b => rfl

theorem maskA_ok (ρ : Env) (as : List (Width × E)) : argVals ρ (maskA as) = argVals ρ as := by
  simp only [maskA, argVals, List.map_map, Function.comp_def, maskE_ok]

end A64Safe.Chk
