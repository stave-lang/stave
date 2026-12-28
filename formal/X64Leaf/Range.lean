import X64Leaf.Sym.Cond
import Leaf.ArithMagic

set_option autoImplicit false

namespace X64Leaf

open A64Leaf (SymExpr SymCond SymEnv evalSymExpr evalSymCond CanonIntsOk)

namespace Pairs

def low : SymExpr → SymExpr
  | .un (.zext k) wd e => if 32 ≤ k then low e else .un (.zext k) wd e
  | .un (.sext k) wd e => if 32 ≤ k then low e else .un (.sext k) wd e
  | .load id .w _ _ a => .load id .w false .w a
  | e => e

theorem low_load (o : Option (BitVec 32)) (s : Bool) (wd : A64.Width) :
    ((o.map (fun v => if false = true then A64.State.maskWidth .w (v.signExtend 64) else v.setWidth 64)).getD 0#64).setWidth 32 =
    ((o.map (fun v => if s = true then A64.State.maskWidth wd (v.signExtend 64) else v.setWidth 64)).getD 0#64).setWidth 32 := by
  cases o with
  | none => rfl
  | some v =>
    cases s <;> cases wd <;> simp only [Option.map_some, Option.getD_some, A64.State.maskWidth, ite_true,
      Bool.false_eq_true, ite_false] <;>
      apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
      simp [BitVec.getLsbD_setWidth, BitVec.getElem_signExtend, hi, show i < 64 by omega]

theorem low_ok (ρ : SymEnv) : ∀ e : SymExpr, (evalSymExpr ρ (low e)).setWidth 32 = (evalSymExpr ρ e).setWidth 32
  | .un (.zext k) wd e => by
    unfold low
    split
    · rename_i h
      rw [low_ok ρ e]
      cases wd <;> simp only [evalSymExpr, A64Leaf.evalSymUn, A64Leaf.zextBv, A64.State.maskWidth] <;> split <;>
        apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
        simp [BitVec.getLsbD_setWidth, hi, show i < 64 by omega, show i < k by omega]
    · rfl
  | .un (.sext k) wd e => by
    unfold low
    split
    · rename_i h
      rw [low_ok ρ e]
      cases wd <;> simp only [evalSymExpr, A64Leaf.evalSymUn, A64Leaf.sextBv, A64.State.maskWidth] <;> split <;>
        apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
        simp [BitVec.getLsbD_setWidth, BitVec.getElem_signExtend, hi, show i < 64 by omega, show i < k by omega]
    · rfl
  | .load id .w s wd a => by
    simp only [low, evalSymExpr, A64Leaf.readMemFromFn]
    exact low_load _ s wd
  | .const _ | .var _ | .bin .. | .extr .. | .ite .. => rfl
  | .un .not _ _ | .un .neg _ _ | .un .rev16 _ _ | .un .rev32 _ _ | .un .rev64 _ _ | .un .rbit _ _ | .un .clz _ _
  | .un .ones _ _ => rfl
  | .load _ .b _ _ _ | .load _ .h _ _ _ | .load _ .x _ _ _ => rfl

end Pairs

namespace Range

open Pairs

def keyVal (s : Bool) (wd : A64.Width) (v : BitVec 64) : Int :=
  match wd, s with
  | .w, false => ((v.setWidth 32).toNat : Int)
  | .w, true => (v.setWidth 32).toInt
  | .x, false => (v.toNat : Int)
  | .x, true => v.toInt

def topOf (s : Bool) (wd : A64.Width) : Int :=
  match wd, s with
  | .w, false => 4294967295
  | .w, true => 2147483647
  | .x, false => 18446744073709551615
  | .x, true => 9223372036854775807

def botOf (s : Bool) (wd : A64.Width) : Int :=
  match wd, s with
  | .w, true => -2147483648
  | .x, true => -9223372036854775808
  | _, false => 0

structure Key where
  signed : Bool
  wd : A64.Width
  e : SymExpr
  deriving DecidableEq

def Key.val (ρ : SymEnv) (k : Key) : Int := keyVal k.signed k.wd (evalSymExpr ρ k.e)

def keyOf (ci : CanonInts) (s : Bool) (wd : A64.Width) (e : SymExpr) : Key :=
  match wd with
  | .w => ⟨s, .w, low e⟩
  | .x => if (if s then isS32 ci e else isZ32 ci e) then ⟨s, .w, low e⟩ else ⟨s, .x, e⟩

structure Ord where
  a : Key
  b : Key
  gap : Int

def Holds (ρ : SymEnv) (os : List Ord) : Prop := ∀ o ∈ os, o.a.val ρ + o.gap ≤ o.b.val ρ

def isZero : SymExpr → Bool
  | .const v => v == 0#64
  | _ => false

def litVal (wd : A64.Width) : SymExpr → Int
  | .const v => keyVal false wd v
  | _ => 0

def ordsOf (ci : CanonInts) : SymCond → List Ord
  | .cmp .ult wd a b => [⟨keyOf ci false wd a, keyOf ci false wd b, 1⟩]
  | .cmp .ule wd a b => [⟨keyOf ci false wd a, keyOf ci false wd b, 0⟩]
  | .cmp .slt wd a b => [⟨keyOf ci true wd a, keyOf ci true wd b, 1⟩]
  | .cmp .sle wd a b => [⟨keyOf ci true wd a, keyOf ci true wd b, 0⟩]
  | .cmp .eq wd a b =>
    [⟨keyOf ci false wd a, keyOf ci false wd b, 0⟩, ⟨keyOf ci false wd b, keyOf ci false wd a, 0⟩,
      ⟨keyOf ci true wd a, keyOf ci true wd b, 0⟩, ⟨keyOf ci true wd b, keyOf ci true wd a, 0⟩]
  | .cmp .ne wd a b =>
    if isZero b then [⟨⟨false, wd, b⟩, keyOf ci false wd a, 1⟩]
    else if isZero a then [⟨⟨false, wd, a⟩, keyOf ci false wd b, 1⟩]
    else []
  | .not (.addCarry wd a b) =>
    [⟨keyOf ci false wd a, keyOf ci false wd (.bin .add wd a b), litVal wd b⟩,
      ⟨keyOf ci false wd b, keyOf ci false wd (.bin .add wd a b), litVal wd a⟩]
  | _ => []

def top (ci : CanonInts) (k : Key) : Int :=
  match k.e with
  | .const v => keyVal k.signed k.wd v
  | e =>
    if k.signed then topOf true k.wd
    else if fitsZ ci 8 e then 255
    else if fitsZ ci 16 e then 65535
    else topOf false k.wd

def bot (k : Key) : Int :=
  match k.e with
  | .const v => keyVal k.signed k.wd v
  | _ => botOf k.signed k.wd

def floor (k : Key) : Int :=
  match k.signed, k.e with
  | false, .bin .lsl wd (.const v) _ => if v = 1#64 && (k.wd == .x || k.wd == wd) then 1 else bot k
  | _, _ => bot k

def lo (os : List Ord) : Nat → Key → Int
  | 0, k => bot k
  | n + 1, k => os.foldl (fun m o => if o.b == k then max m (lo os n o.a + o.gap) else m) (floor k)

def isRest (r : Int) (a q : SymExpr) (m : BitVec 64) : Bool :=
  decide (1 < (-m).toNat) && decide ((-m).toNat < 2 ^ 63) &&
    ([8, 16, 32].any (fun n => decide (r < (2 ^ n : Nat)) && Leaf.Arith.quoU32 n a (-m).toNat == some q) ||
      Leaf.Arith.quoU true 64 a (-m).toNat == some q)

def lowNeg (m : BitVec 64) : BitVec 64 := m ||| 0xffffffff00000000#64

def restTop (wd : A64.Width) (r : Int) (p a : SymExpr) : Int :=
  match wd, p with
  | .x, .bin .mul .x q (.const m) => if isRest r a q m then (-m).toNat - 1 else topOf false .x
  | .w, .bin .mul .w q (.const m) =>
    if isRest r a q (lowNeg m) then (-lowNeg m).toNat - 1 else topOf false .x
  | _, _ => topOf false .x

def cap (ci : CanonInts) (f g : Key → Int) : SymExpr → Int
  | .bin .udiv wd a _ => f (keyOf ci false wd a)
  | .bin .lsr wd a (.const c) => f (keyOf ci false wd a) / (2 ^ (c.toNat % wd.bits) : Nat)
  | .bin .and wd _ (.const c) => keyVal false wd c
  | .bin .sub wd a (.const c) =>
    if keyVal false wd c ≤ g (keyOf ci false wd a) then f (keyOf ci false wd a) - keyVal false wd c else topOf false .x
  | .bin .add wd a b =>
    min (min (restTop wd (f (keyOf ci false .x b)) a b) (restTop wd (f (keyOf ci false .x a)) b a))
      (if f (keyOf ci false wd a) + f (keyOf ci false wd b) ≤ topOf false wd then
        f (keyOf ci false wd a) + f (keyOf ci false wd b)
      else topOf false .x)
  | .un .clz _ _ | .un .ones _ _ => 64
  | .un (.zext _) _ a => f (keyOf ci false .x a)
  | .ite _ a b => max (f (keyOf ci false .x a)) (f (keyOf ci false .x b))
  | _ => topOf false .x

def capK (k : Key) (c : Int) : Int := if k.signed && decide (topOf true k.wd < c) then topOf true k.wd else c

def hi (ci : CanonInts) (os : List Ord) : Nat → Key → Int
  | 0, k => top ci k
  | n + 1, k => os.foldl (fun m o => if o.a == k then min m (hi ci os n o.b - o.gap) else m)
    (min (top ci k) (capK k (cap ci (hi ci os n) (lo os (n + 1)) k.e)))

def near (ci : CanonInts) (os : List Ord) (g : Int) (a b : Key) : Bool :=
  (a == b && decide (g ≤ 0)) || decide (hi ci os 4 a + g ≤ lo os 2 b)

def reach (ci : CanonInts) (os : List Ord) : Nat → Int → Key → Key → Bool
  | 0, g, a, b => near ci os g a b
  | n + 1, g, a, b => near ci os g a b || os.any (fun o => o.a == a && reach ci os n (g - o.gap) o.b b)

def isRoom (ci : CanonInts) (wd : A64.Width) (k : Key) (b : SymExpr) : Bool :=
  match k.e with
  | .bin .sub wd' (.const c) b' =>
    !k.signed && k.wd == wd && wd' == wd && keyVal false wd c == topOf false wd &&
      keyOf ci false wd b' == keyOf ci false wd b
  | _ => false

def hasRoom (ci : CanonInts) (os : List Ord) (wd : A64.Width) (a b : SymExpr) : Bool :=
  os.any (fun o => o.a == keyOf ci false wd a && decide (0 ≤ o.gap) && isRoom ci wd o.b b)

def refuted (ci : CanonInts) (os : List Ord) (l : SymCond) : Bool :=
  (ordsOf ci l).any (fun o => reach ci os 2 (1 - o.gap) o.b o.a) ||
  match l with
  | .addCarry wd a b =>
    decide (hi ci os 4 (keyOf ci false wd a) + hi ci os 4 (keyOf ci false wd b) ≤ topOf false wd) ||
      hasRoom ci os wd a b || hasRoom ci os wd b a
  | .addOv wd a b =>
    decide (botOf true wd ≤ lo os 2 (keyOf ci true wd a) + lo os 2 (keyOf ci true wd b)) &&
      decide (hi ci os 4 (keyOf ci true wd a) + hi ci os 4 (keyOf ci true wd b) ≤ topOf true wd)
  | .subOv wd a b =>
    decide (botOf true wd ≤ lo os 2 (keyOf ci true wd a) - hi ci os 4 (keyOf ci true wd b)) &&
      decide (hi ci os 4 (keyOf ci true wd a) - lo os 2 (keyOf ci true wd b) ≤ topOf true wd)
  | .cmp .ne wd a b =>
    reach ci os 1 0 (keyOf ci false wd a) (keyOf ci false wd b) &&
      reach ci os 1 0 (keyOf ci false wd b) (keyOf ci false wd a)
  | _ => false

def clash (ci : CanonInts) (ls : List SymCond) : Bool := ls.any (refuted ci (ls.flatMap (ordsOf ci)))

def bounds (ci : CanonInts) (os : List Ord) (o : Ord) : List SymCond :=
  let op := if o.a.signed then A64Leaf.SymCmp.sle else .ule
  let l := lo os 1 o.a + o.gap
  let h := hi ci os 1 o.b - o.gap
  (if botOf o.b.signed o.b.wd < l then [.cmp op o.b.wd (.const (BitVec.ofInt 64 l)) o.b.e] else []) ++
    (if h < topOf o.a.signed o.a.wd then [.cmp op o.a.wd o.a.e (.const (BitVec.ofInt 64 h))] else [])

def weaker (ci : CanonInts) (ls : List SymCond) (l : SymCond) : List SymCond :=
  (ordsOf ci l).flatMap (bounds ci (ls.flatMap (ordsOf ci)))

theorem keyVal_range (s : Bool) (wd : A64.Width) (v : BitVec 64) :
    botOf s wd ≤ keyVal s wd v ∧ keyVal s wd v ≤ topOf s wd := by
  have h64 := v.isLt
  have h32 := (v.setWidth 32).isLt
  cases wd <;> cases s <;> simp only [keyVal, topOf, botOf]
  · omega
  · rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  · omega
  · rw [BitVec.toInt_eq_toNat_cond]; split <;> omega

theorem keyOf_val {ρ : SymEnv} {ci : CanonInts} (hci : CanonIntsOk ρ ci) (s : Bool) (wd : A64.Width) (e : SymExpr) :
    (keyOf ci s wd e).val ρ = keyVal s wd (evalSymExpr ρ e) := by
  cases wd with
  | w => simp only [keyOf, Key.val]; cases s <;> simp only [keyVal, low_ok]
  | x =>
    cases s with
    | false =>
      by_cases h : isZ32 ci e = true
      · simp only [keyOf, Bool.false_eq_true, ite_false, h, ite_true, Key.val, keyVal, low_ok,
          low_toNat (isZ32_sound hci e h)]
      · simp only [keyOf, Bool.false_eq_true, ite_false, h, Key.val]
    | true =>
      by_cases h : isS32 ci e = true
      · simp only [keyOf, ite_true, h, Key.val, keyVal, low_ok, low_toInt (isS32_sound hci e h)]
      · simp only [keyOf, ite_true, h, Bool.false_eq_true, ite_false, Key.val]

theorem eq_both {s : Bool} {wd : A64.Width} {a b : BitVec 64} (h : A64Leaf.evalSymCmp .eq wd a b = true) :
    keyVal s wd a = keyVal s wd b := by
  cases wd
  · simp only [A64Leaf.evalSymCmp, beq_iff_eq] at h
    cases s <;> simp only [keyVal, h]
  · simp only [A64Leaf.evalSymCmp, beq_iff_eq] at h
    rw [h]

theorem isZero_ok {e : SymExpr} (h : isZero e = true) : e = .const 0#64 := by
  unfold isZero at h
  split at h
  · rw [beq_iff_eq.mp h]
  · cases h

theorem pos_of_ne {wd : A64.Width} {a : BitVec 64} (h : A64Leaf.evalSymCmp .ne wd a 0#64 = true) :
    1 ≤ keyVal false wd a := by
  cases wd
  · simp only [A64Leaf.evalSymCmp, bne_iff_ne, ne_eq] at h
    simp only [keyVal]
    have : (a.setWidth 32).toNat ≠ 0 := fun h0 => h (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
    omega
  · simp only [A64Leaf.evalSymCmp, bne_iff_ne, ne_eq] at h
    simp only [keyVal]
    have : a.toNat ≠ 0 := fun h0 => h (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
    omega

theorem keyVal_zero (wd : A64.Width) : keyVal false wd 0#64 = 0 := by cases wd <;> rfl

theorem litVal_le (ρ : SymEnv) (wd : A64.Width) (e : SymExpr) : litVal wd e ≤ keyVal false wd (evalSymExpr ρ e) := by
  unfold litVal
  split
  · exact Int.le_refl _
  · have := (keyVal_range false wd (evalSymExpr ρ e)).1
    cases wd <;> exact this

theorem carry_sum {ρ : SymEnv} {wd : A64.Width} {a b : SymExpr} (h : evalSymCond ρ (.addCarry wd a b) = false) :
    keyVal false wd (evalSymExpr ρ (.bin .add wd a b)) = keyVal false wd (evalSymExpr ρ a) + keyVal false wd (evalSymExpr ρ b) := by
  simp only [evalSymCond] at h
  simp only [evalSymExpr]
  generalize evalSymExpr ρ a = x at h ⊢
  generalize evalSymExpr ρ b = y at h ⊢
  cases wd <;> simp only [A64Leaf.evalAddCarry, bne_eq_false_iff_eq, BitVec.toNat_ofNat, A64Leaf.evalSymBin, A64.State.maskWidth,
    keyVal, BitVec.toNat_setWidth, BitVec.toNat_add] at h ⊢ <;> omega

theorem ords_ok {ρ : SymEnv} {ci : CanonInts} (hci : CanonIntsOk ρ ci) {l : SymCond}
    (h : evalSymCond ρ l = true) : Holds ρ (ordsOf ci l) := by
  unfold ordsOf
  split
  · intro o ho
    rw [List.mem_singleton.mp ho]
    simp only [keyOf_val hci]
    rename_i wd a b
    cases wd <;> simp only [evalSymCond, A64Leaf.evalSymCmp, decide_eq_true_eq] at h <;> simp only [keyVal] <;> omega
  · intro o ho
    rw [List.mem_singleton.mp ho]
    simp only [keyOf_val hci]
    rename_i wd a b
    cases wd <;> simp only [evalSymCond, A64Leaf.evalSymCmp, decide_eq_true_eq] at h <;> simp only [keyVal] <;> omega
  · intro o ho
    rw [List.mem_singleton.mp ho]
    simp only [keyOf_val hci]
    rename_i wd a b
    cases wd <;> simp only [evalSymCond, A64Leaf.evalSymCmp, decide_eq_true_eq] at h <;> simp only [keyVal] <;> omega
  · intro o ho
    rw [List.mem_singleton.mp ho]
    simp only [keyOf_val hci]
    rename_i wd a b
    cases wd <;> simp only [evalSymCond, A64Leaf.evalSymCmp, decide_eq_true_eq] at h <;> simp only [keyVal] <;> omega
  · rename_i wd a b
    simp only [evalSymCond] at h
    intro o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl <;> simp only [keyOf_val hci]
    · have := eq_both (s := false) h; omega
    · have := eq_both (s := false) h; omega
    · have := eq_both (s := true) h; omega
    · have := eq_both (s := true) h; omega
  · rename_i wd a b
    simp only [evalSymCond] at h
    split
    · rename_i hz
      have hz := isZero_ok hz
      intro o ho
      rw [List.mem_singleton.mp ho]
      simp only [keyOf_val hci]
      subst hz
      have := pos_of_ne h
      simp only [Key.val, evalSymExpr, keyVal_zero]
      omega
    · split
      · rename_i hz
        have hz := isZero_ok hz
        intro o ho
        rw [List.mem_singleton.mp ho]
        simp only [keyOf_val hci]
        subst hz
        rw [cmp_ne_comm] at h
        have := pos_of_ne h
        simp only [Key.val, evalSymExpr, keyVal_zero]
        omega
      · intro o ho; cases ho
  · rename_i wd a b
    have hc : evalSymCond ρ (.addCarry wd a b) = false := by
      simp only [evalSymCond, Bool.not_eq_true'] at h ⊢
      exact h
    have hs := carry_sum hc
    have ha := litVal_le ρ wd a
    have hb := litVal_le ρ wd b
    intro o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl <;> simp only [keyOf_val hci] <;> omega
  · intro o ho; cases ho

theorem foldl_keeps {α β : Type} {P : β → Prop} {f : β → α → β} : ∀ (l : List α) (b : β), P b →
    (∀ b a, a ∈ l → P b → P (f b a)) → P (l.foldl f b)
  | [], _, h, _ => h
  | x :: l, b, h, hs =>
    foldl_keeps l (f b x) (hs b x List.mem_cons_self h) (fun b a ha => hs b a (List.mem_cons_of_mem _ ha))

theorem small_ok {ρ : SymEnv} {ci : CanonInts} (hci : CanonIntsOk ρ ci) {wd : A64.Width} {e : SymExpr} {k : Nat}
    (h : fitsZ ci k e = true) : keyVal false wd (evalSymExpr ρ e) < (2 ^ k : Nat) := by
  have := fitsZ_sound hci k e h
  cases wd <;> simp only [keyVal]
  · rw [BitVec.toNat_setWidth]
    have := Nat.mod_le (evalSymExpr ρ e).toNat (2 ^ 32)
    omega
  · omega

theorem top_ok {ρ : SymEnv} {ci : CanonInts} (hci : CanonIntsOk ρ ci) (k : Key) : k.val ρ ≤ top ci k := by
  obtain ⟨s, wd, e⟩ := k
  unfold top
  split
  · rename_i v he
    simp only at he
    subst he
    exact Int.le_refl _
  · simp only [Key.val]
    cases s with
    | true => exact (keyVal_range true wd _).2
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      split
      · rename_i h8
        have := small_ok hci (wd := wd) h8
        omega
      · split
        · rename_i h16
          have := small_ok hci (wd := wd) h16
          omega
        · exact (keyVal_range false wd _).2

theorem bot_ok {ρ : SymEnv} (k : Key) : bot k ≤ k.val ρ := by
  obtain ⟨s, wd, e⟩ := k
  unfold bot
  split
  · rename_i v he
    simp only at he
    subst he
    exact Int.le_refl _
  · exact (keyVal_range s wd _).1

theorem low_le (wd : A64.Width) (v : BitVec 64) : keyVal false wd v ≤ v.toNat := by
  cases wd <;> simp only [keyVal, BitVec.toNat_setWidth]
  · have := Nat.mod_le v.toNat (2 ^ 32)
    omega
  · omega

theorem lsl_one (wd : A64.Width) (c : BitVec 64) : 1 ≤ keyVal false wd (A64Leaf.evalSymBin .lsl wd 1#64 c) := by
  cases wd <;> simp only [A64Leaf.evalSymBin, A64.State.maskWidth, keyVal]
  · generalize ((c.setWidth 32).setWidth 64).toNat = n
    have h : n % 32 < 32 := Nat.mod_lt _ (by decide)
    generalize n % 32 = k at h ⊢
    revert k; decide
  · generalize c.toNat = n
    have h : n % 64 < 64 := Nat.mod_lt _ (by decide)
    generalize n % 64 = k at h ⊢
    revert k; decide

theorem floor_ok {ρ : SymEnv} (k : Key) : floor k ≤ k.val ρ := by
  obtain ⟨s, wd, e⟩ := k
  unfold floor
  split
  · rename_i wd' v c hs he
    simp only at hs he
    subst hs he
    split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h⟩ := h
      have h1 := lsl_one wd' (evalSymExpr ρ c)
      rcases h with rfl | rfl
      · exact Int.le_trans h1 (low_le wd' _)
      · exact h1
    · exact bot_ok _
  · exact bot_ok _

theorem all_le (v : BitVec 64) : (v.toNat : Int) ≤ topOf false .x := by
  have := v.isLt
  simp only [topOf]
  omega

theorem mask_val (wd : A64.Width) (v : BitVec 64) : ((A64.State.maskWidth wd v).toNat : Int) = keyVal false wd v := by
  cases wd <;> simp only [A64.State.maskWidth, keyVal, BitVec.toNat_setWidth]
  omega

theorem mask_le (wd : A64.Width) (v : BitVec 64) : (A64.State.maskWidth wd v).toNat ≤ v.toNat := by
  have h1 := mask_val wd v
  have h2 := low_le wd v
  omega

theorem udiv_le (wd : A64.Width) (a b : BitVec 64) : ((A64Leaf.evalSymBin .udiv wd a b).toNat : Int) ≤ keyVal false wd a := by
  rw [← mask_val]
  refine Int.ofNat_le.mpr ?_
  show (if ((A64.State.maskWidth wd b).toNat == 0) = true then 0#64
    else A64.State.maskWidth wd (BitVec.ofNat 64 ((A64.State.maskWidth wd a).toNat / (A64.State.maskWidth wd b).toNat))).toNat ≤ _
  by_cases h : ((A64.State.maskWidth wd b).toNat == 0) = true
  · rw [ite_eq_left h]; exact Nat.zero_le _
  · rw [ite_eq_right h]
    refine Nat.le_trans (mask_le wd _) ?_
    rw [BitVec.toNat_ofNat]
    exact Nat.le_trans (Nat.mod_le _ _) (Nat.div_le_self _ _)

theorem lsr_eq (wd : A64.Width) (a c : BitVec 64) :
    ((A64Leaf.evalSymBin .lsr wd a c).toNat : Int) = keyVal false wd a / (2 ^ (c.toNat % wd.bits) : Nat) := by
  cases wd <;> simp only [A64Leaf.evalSymBin, A64.State.maskWidth, keyVal, A64.Width.bits]
  · have e1 : ((a.setWidth 32).setWidth 64).setWidth 32 = a.setWidth 32 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth]
      omega
    have e2 : ((c.setWidth 32).setWidth 64).toNat % 32 = c.toNat % 32 := by simp only [BitVec.toNat_setWidth]; omega
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, e1, e2]
    have h32 := (a.setWidth 32).isLt
    have := Nat.div_le_self (a.setWidth 32).toNat (2 ^ (c.toNat % 32))
    have h64 : (a.setWidth 32).toNat / 2 ^ (c.toNat % 32) < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt h64]
    exact Int.natCast_ediv _ _
  · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Int.natCast_ediv _ _

theorem and_le (wd : A64.Width) (a c : BitVec 64) : ((A64Leaf.evalSymBin .and wd a c).toNat : Int) ≤ keyVal false wd c := by
  cases wd <;> simp only [A64Leaf.evalSymBin, A64.State.maskWidth, keyVal, BitVec.toNat_setWidth, BitVec.toNat_and]
  · have h1 : (a.toNat % 2 ^ 32 % 2 ^ 64 &&& c.toNat % 2 ^ 32 % 2 ^ 64) ≤ c.toNat % 2 ^ 32 % 2 ^ 64 := Nat.and_le_right
    omega
  · have h1 : (a.toNat &&& c.toNat) ≤ c.toNat := Nat.and_le_right
    omega

theorem sub_eq {wd : A64.Width} {a c : BitVec 64} (h : keyVal false wd c ≤ keyVal false wd a) :
    ((A64Leaf.evalSymBin .sub wd a c).toNat : Int) = keyVal false wd a - keyVal false wd c := by
  cases wd
  · simp only [keyVal, A64Leaf.evalSymBin, A64.State.maskWidth, BitVec.toNat_setWidth, BitVec.toNat_sub] at h ⊢
    omega
  · simp only [keyVal, A64Leaf.evalSymBin, A64.State.maskWidth, BitVec.toNat_sub] at h ⊢
    have := a.isLt
    have := c.isLt
    omega

theorem add_swap (wd : A64.Width) (a b : BitVec 64) : A64Leaf.evalSymBin .add wd a b = A64Leaf.evalSymBin .add wd b a := by
  cases wd <;> simp only [A64Leaf.evalSymBin] <;> rw [BitVec.add_comm]

theorem add_le {wd : A64.Width} {a b : BitVec 64} (h : keyVal false wd a + keyVal false wd b ≤ topOf false wd) :
    ((A64Leaf.evalSymBin .add wd a b).toNat : Int) = keyVal false wd a + keyVal false wd b := by
  cases wd
  · simp only [keyVal, topOf, A64Leaf.evalSymBin, A64.State.maskWidth, BitVec.toNat_setWidth, BitVec.toNat_add] at h ⊢
    omega
  · simp only [keyVal, topOf, A64Leaf.evalSymBin, A64.State.maskWidth, BitVec.toNat_add] at h ⊢
    omega

theorem zext_le (k : Nat) (wd : A64.Width) (a : BitVec 64) : (A64Leaf.evalSymUn (.zext k) wd a).toNat ≤ a.toNat := by
  have h : (A64Leaf.zextBv k a).toNat ≤ a.toNat := by
    unfold A64Leaf.zextBv
    split
    · exact Nat.le_refl _
    · rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
      exact Nat.le_trans (Nat.mod_le _ _) (Nat.mod_le _ _)
  cases wd <;> simp only [A64Leaf.evalSymUn, A64.State.maskWidth]
  · rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
    exact Nat.le_trans (Nat.mod_le _ _) (Nat.le_trans (Nat.mod_le _ _) h)
  · exact h

theorem rest_val {a q : SymExpr} {ρ : SymEnv} {m : BitVec 64} (hk : 1 < (-m).toNat)
    (hq : evalSymExpr ρ q = BitVec.ofNat 64 ((evalSymExpr ρ a).toNat / (-m).toNat)) :
    (evalSymExpr ρ q * m + evalSymExpr ρ a).toNat = (evalSymExpr ρ a).toNat % (-m).toNat := by
  rw [hq]
  generalize evalSymExpr ρ a = x
  have hm : m = - BitVec.ofNat 64 (-m).toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.neg_neg]
  generalize hc : (-m).toNat = k at hk hm ⊢
  have hx : x = BitVec.ofNat 64 (x.toNat / k) * BitVec.ofNat 64 k + BitVec.ofNat 64 (x.toNat % k) := by
    rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, Nat.mul_comm, Nat.div_add_mod, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hs : BitVec.ofNat 64 (x.toNat / k) * m + x = BitVec.ofNat 64 (x.toNat % k) := by
    rw [hm, BitVec.mul_neg]
    generalize BitVec.ofNat 64 (x.toNat / k) * BitVec.ofNat 64 k = p at hx ⊢
    generalize BitVec.ofNat 64 (x.toNat % k) = r at hx ⊢
    rw [hx, ← BitVec.add_assoc, BitVec.add_left_neg, BitVec.zero_add]
  rw [hs, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) x.isLt)

theorem isRest_ok {ρ : SymEnv} {r : Int} {a q : SymExpr} {m : BitVec 64} (hr : ((evalSymExpr ρ a).toNat : Int) ≤ r)
    (h : isRest r a q m = true) : ((evalSymExpr ρ q * m + evalSymExpr ρ a).toNat : Int) ≤ (-m).toNat - 1 := by
  unfold isRest at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, List.any_eq_true] at h
  obtain ⟨⟨hk, hk63⟩, h⟩ := h
  have he : evalSymExpr ρ a = BitVec.ofNat 64 (evalSymExpr ρ a).toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hq : evalSymExpr ρ q = BitVec.ofNat 64 ((evalSymExpr ρ a).toNat / (-m).toNat) := by
    rcases h with ⟨n, hn, hlt, hq⟩ | hq
    · have h1 : (evalSymExpr ρ a).toNat < 2 ^ n := by omega
      have h2 : 2 ^ n ≤ 2 ^ 32 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl | rfl <;> decide
      exact Leaf.ArithMagic.quoU32_eval h1 (Nat.lt_of_lt_of_le h1 h2) (by omega) he hq
    · exact Leaf.ArithMagic.quoU_eval (evalSymExpr ρ a).isLt (by omega) (by omega) he hq
  rw [rest_val hk hq]
  have := Nat.mod_lt (evalSymExpr ρ a).toNat (show 0 < (-m).toNat by omega)
  omega

theorem lowNeg_low (m : BitVec 64) : (lowNeg m).setWidth 32 = m.setWidth 32 := by
  unfold lowNeg
  rw [BitVec.setWidth_or]
  have : (0xffffffff00000000#64).setWidth 32 = 0#32 := by decide
  rw [this, BitVec.or_zero]

theorem low_rest (q m a : BitVec 64) : A64Leaf.evalSymBin .add .w (A64Leaf.evalSymBin .mul .w q m) a =
    ((q * lowNeg m + a).setWidth 32).setWidth 64 := by
  have h2 : ∀ v : BitVec 32, (v.setWidth 64).setWidth 32 = v := fun v => by
    rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
  have e1 : ∀ x y : BitVec 64, (x + y).setWidth 32 = x.setWidth 32 + y.setWidth 32 := fun x y => BitVec.setWidth_add x y (by decide)
  have e2 : ∀ x y : BitVec 64, (x * y).setWidth 32 = x.setWidth 32 * y.setWidth 32 := fun x y => BitVec.setWidth_mul x y (by decide)
  simp only [A64Leaf.evalSymBin, A64.State.maskWidth, e1, e2, h2, lowNeg_low]

theorem restTop_ok {ρ : SymEnv} {wd : A64.Width} {r : Int} {p a : SymExpr} (hr : ((evalSymExpr ρ a).toNat : Int) ≤ r) :
    ((A64Leaf.evalSymBin .add wd (evalSymExpr ρ p) (evalSymExpr ρ a)).toNat : Int) ≤ restTop wd r p a := by
  unfold restTop
  split
  · split
    · rename_i h
      exact isRest_ok hr h
    · exact all_le _
  · split
    · rename_i h
      refine Int.le_trans ?_ (isRest_ok hr h)
      simp only [evalSymExpr]
      rw [low_rest]
      simp only [BitVec.toNat_setWidth]
      exact Int.ofNat_le.mpr (Nat.le_trans (Nat.mod_le _ _) (Nat.mod_le _ _))
    · exact all_le _
  · exact all_le _

theorem cap_ok {ρ : SymEnv} {ci : CanonInts} (hci : CanonIntsOk ρ ci) {f g : Key → Int} (hf : ∀ k, k.val ρ ≤ f k)
    (hg : ∀ k, g k ≤ k.val ρ) (e : SymExpr) : ((evalSymExpr ρ e).toNat : Int) ≤ cap ci f g e := by
  have ha : ∀ wd a, keyVal false wd (evalSymExpr ρ a) ≤ f (keyOf ci false wd a) := fun wd a => by
    rw [← keyOf_val hci]; exact hf _
  have hx : ∀ a, ((evalSymExpr ρ a).toNat : Int) ≤ f (keyOf ci false .x a) := fun a => ha .x a
  unfold cap
  split
  · exact Int.le_trans (udiv_le _ _ _) (ha _ _)
  · rename_i wd a c
    simp only [evalSymExpr]
    rw [lsr_eq]
    exact Int.ediv_le_ediv (by exact_mod_cast Nat.two_pow_pos _) (ha _ _)
  · exact and_le _ _ _
  · rename_i wd a c
    split
    · rename_i h
      have h1 := hg (keyOf ci false wd a)
      rw [keyOf_val hci] at h1
      have h2 := ha wd a
      simp only [evalSymExpr]
      rw [sub_eq (Int.le_trans h h1)]
      omega
    · exact all_le _
  · rename_i wd a b
    refine Int.le_min.mpr ⟨Int.le_min.mpr ⟨restTop_ok (hx b), ?_⟩, ?_⟩
    · have := restTop_ok (ρ := ρ) (wd := wd) (p := b) (hx a)
      simp only [evalSymExpr]
      rw [add_swap]
      exact this
    · split
      · rename_i h
        have h1 := ha wd a
        have h2 := ha wd b
        simp only [evalSymExpr]
        rw [add_le (by omega)]
        omega
      · exact all_le _
  · rename_i wd a
    have h1 := clz_le (evalSymExpr ρ a) 32
    have h2 := clz_le (evalSymExpr ρ a) 64
    cases wd <;> simp only [evalSymExpr, A64Leaf.evalSymUn, BitVec.toNat_ofNat] <;> omega
  · rename_i wd a
    have h1 := count_le (evalSymExpr ρ a) 32
    have h2 := count_le (evalSymExpr ρ a) 64
    cases wd <;> simp only [evalSymExpr, A64Leaf.evalSymUn, BitVec.toNat_ofNat] <;> omega
  · rename_i k wd a
    have h1 := zext_le k wd (evalSymExpr ρ a)
    have h2 := hx a
    simp only [evalSymExpr]
    omega
  · rename_i c a b
    simp only [evalSymExpr]
    split
    · exact Int.le_trans (hx a) (Int.le_max_left _ _)
    · exact Int.le_trans (hx b) (Int.le_max_right _ _)
  · exact all_le _

theorem capK_ok {ρ : SymEnv} {k : Key} {c : Int} (h : ((evalSymExpr ρ k.e).toNat : Int) ≤ c) : k.val ρ ≤ capK k c := by
  obtain ⟨s, wd, e⟩ := k
  unfold capK
  cases s with
  | false =>
    simp only [Bool.false_and, Bool.false_eq_true, ite_false, Key.val]
    exact Int.le_trans (low_le wd _) h
  | true =>
    simp only [Bool.true_and, decide_eq_true_eq, Key.val]
    split
    · exact (keyVal_range true wd _).2
    · rename_i hc
      refine Int.le_trans ?_ h
      cases wd <;> simp only [keyVal]
      · rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth]
        have := Nat.mod_le (evalSymExpr ρ e).toNat (2 ^ 32)
        split <;> omega
      · rw [BitVec.toInt_eq_toNat_cond]
        split <;> omega

theorem lo_ok {ρ : SymEnv} {os : List Ord} (h : Holds ρ os) :
    ∀ (n : Nat) (k : Key), lo os n k ≤ k.val ρ
  | 0, k => bot_ok k
  | n + 1, k => by
    unfold lo
    refine foldl_keeps (P := fun m => m ≤ k.val ρ) os _ (floor_ok k) (fun m o ho hm => ?_)
    split
    · rename_i he
      have he := beq_iff_eq.mp he
      have h1 := h o ho
      have h2 := lo_ok h n o.a
      rw [he] at h1
      exact Int.max_le.mpr ⟨hm, by omega⟩
    · exact hm

theorem hi_ok {ρ : SymEnv} {ci : CanonInts} (hci : CanonIntsOk ρ ci) {os : List Ord} (h : Holds ρ os) :
    ∀ (n : Nat) (k : Key), k.val ρ ≤ hi ci os n k
  | 0, k => top_ok hci k
  | n + 1, k => by
    unfold hi
    refine foldl_keeps (P := fun m => k.val ρ ≤ m) os _ (Int.le_min.mpr ⟨top_ok hci k,
      capK_ok (cap_ok hci (hi_ok hci h n) (lo_ok h (n + 1)) k.e)⟩) (fun m o ho hm => ?_)
    split
    · rename_i he
      have he := beq_iff_eq.mp he
      have h1 := h o ho
      have h2 := hi_ok hci h n o.b
      rw [he] at h1
      exact Int.le_min.mpr ⟨hm, by omega⟩
    · exact hm

theorem near_ok {ρ : SymEnv} {ci : CanonInts} (hci : CanonIntsOk ρ ci) {os : List Ord} (h : Holds ρ os) {g : Int}
    {a b : Key} (hn : near ci os g a b = true) : a.val ρ + g ≤ b.val ρ := by
  simp only [near, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hn
  rcases hn with ⟨rfl, hg⟩ | hn
  · omega
  · have h1 := hi_ok hci h 4 a
    have h2 := lo_ok h 2 b
    omega

theorem reach_ok {ρ : SymEnv} {ci : CanonInts} (hci : CanonIntsOk ρ ci) {os : List Ord} (h : Holds ρ os) :
    ∀ (n : Nat) {g : Int} {a b : Key}, reach ci os n g a b = true → a.val ρ + g ≤ b.val ρ
  | 0, _, _, _, hr => near_ok hci h hr
  | n + 1, g, a, b, hr => by
    simp only [reach, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hr
    rcases hr with hr | ⟨o, ho, rfl, hr⟩
    · exact near_ok hci h hr
    · have h1 := h o ho
      have h2 := reach_ok hci h n hr
      omega

theorem sub_top {wd : A64.Width} {c b : BitVec 64} (hc : keyVal false wd c = topOf false wd) :
    keyVal false wd (A64Leaf.evalSymBin .sub wd c b) = topOf false wd - keyVal false wd b := by
  cases wd
  · simp only [keyVal, topOf, A64Leaf.evalSymBin, A64.State.maskWidth, BitVec.toNat_setWidth, BitVec.toNat_sub] at hc ⊢
    omega
  · simp only [keyVal, topOf, A64Leaf.evalSymBin, A64.State.maskWidth, BitVec.toNat_sub] at hc ⊢
    have := b.isLt
    omega

theorem room_ok {ρ : SymEnv} {ci : CanonInts} (hci : CanonIntsOk ρ ci) {wd : A64.Width} {k : Key} {b : SymExpr}
    (h : isRoom ci wd k b = true) : k.val ρ = topOf false wd - keyVal false wd (evalSymExpr ρ b) := by
  obtain ⟨s, wk, e⟩ := k
  unfold isRoom at h
  split at h
  · rename_i wd' c b' he
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h he
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hc⟩, hk⟩ := h
    subst he
    have := congrArg (Key.val ρ) hk
    rw [keyOf_val hci, keyOf_val hci] at this
    simp only [Key.val, evalSymExpr]
    rw [sub_top hc, this]
  · cases h

theorem carry_no {wd : A64.Width} {a b : BitVec 64} (h : keyVal false wd a + keyVal false wd b ≤ topOf false wd) :
    A64Leaf.evalAddCarry wd a b = false := by
  cases wd
  · simp only [keyVal, topOf] at h
    simp only [A64Leaf.evalAddCarry, bne_eq_false_iff_eq, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  · simp only [keyVal, topOf] at h
    simp only [A64Leaf.evalAddCarry, bne_eq_false_iff_eq, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)

theorem addOv_no {wd : A64.Width} {a b : BitVec 64} (h1 : botOf true wd ≤ keyVal true wd a + keyVal true wd b)
    (h2 : keyVal true wd a + keyVal true wd b ≤ topOf true wd) : A64Leaf.evalAddOv wd a b = false := by
  cases wd
  · simp only [keyVal, topOf, botOf] at h1 h2
    simp only [A64Leaf.evalAddOv, bne_eq_false_iff_eq]
    rw [BitVec.toInt_add]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  · simp only [keyVal, topOf, botOf] at h1 h2
    simp only [A64Leaf.evalAddOv, bne_eq_false_iff_eq]
    rw [BitVec.toInt_add]
    exact Int.bmod_eq_of_le (by omega) (by omega)

theorem subOv_no {wd : A64.Width} {a b : BitVec 64} (h1 : botOf true wd ≤ keyVal true wd a - keyVal true wd b)
    (h2 : keyVal true wd a - keyVal true wd b ≤ topOf true wd) : A64Leaf.evalSubOv wd a b = false := by
  cases wd
  · simp only [keyVal, topOf, botOf] at h1 h2
    simp only [A64Leaf.evalSubOv, bne_eq_false_iff_eq]
    rw [BitVec.toInt_sub]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  · simp only [keyVal, topOf, botOf] at h1 h2
    simp only [A64Leaf.evalSubOv, bne_eq_false_iff_eq]
    rw [BitVec.toInt_sub]
    exact Int.bmod_eq_of_le (by omega) (by omega)

theorem hasRoom_ok {ρ : SymEnv} {ci : CanonInts} (hci : CanonIntsOk ρ ci) {os : List Ord} (h : Holds ρ os)
    {wd : A64.Width} {a b : SymExpr} (hr : hasRoom ci os wd a b = true) :
    keyVal false wd (evalSymExpr ρ a) + keyVal false wd (evalSymExpr ρ b) ≤ topOf false wd := by
  simp only [hasRoom, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr
  obtain ⟨o, ho, ⟨ha, hg⟩, hb⟩ := hr
  have h1 := h o ho
  rw [ha, keyOf_val hci, room_ok hci hb] at h1
  omega

theorem key_same {ρ : SymEnv} {wd : A64.Width} {a b : SymExpr}
    (h : keyVal false wd (evalSymExpr ρ a) = keyVal false wd (evalSymExpr ρ b)) :
    evalSymCond ρ (.cmp .ne wd a b) = false := by
  cases wd
  · simp only [keyVal] at h
    simp only [evalSymCond, A64Leaf.evalSymCmp, bne_eq_false_iff_eq]
    exact BitVec.eq_of_toNat_eq (by omega)
  · simp only [keyVal] at h
    simp only [evalSymCond, A64Leaf.evalSymCmp, bne_eq_false_iff_eq]
    exact BitVec.eq_of_toNat_eq (by omega)

theorem refuted_ok {ρ : SymEnv} {ci : CanonInts} (hci : CanonIntsOk ρ ci) {os : List Ord} (h : Holds ρ os)
    {l : SymCond} (hr : refuted ci os l = true) : evalSymCond ρ l = false := by
  unfold refuted at hr
  rw [Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · cases hl : evalSymCond ρ l with
    | false => rfl
    | true =>
      exfalso
      rw [List.any_eq_true] at hr
      obtain ⟨o, ho, hr⟩ := hr
      have h1 := ords_ok hci hl o ho
      have h2 := reach_ok hci h 2 hr
      omega
  · split at hr
    · rename_i wd a b
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hr
      simp only [evalSymCond]
      refine carry_no ?_
      rcases hr with (hr | hr) | hr
      · have h1 := hi_ok hci h 4 (keyOf ci false wd a)
        have h2 := hi_ok hci h 4 (keyOf ci false wd b)
        rw [keyOf_val hci] at h1 h2
        omega
      · exact hasRoom_ok hci h hr
      · have := hasRoom_ok hci h hr
        omega
    · rename_i wd a b
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
      have h1 := hi_ok hci h 4 (keyOf ci true wd a)
      have h2 := hi_ok hci h 4 (keyOf ci true wd b)
      have h3 := lo_ok h 2 (keyOf ci true wd a)
      have h4 := lo_ok h 2 (keyOf ci true wd b)
      rw [keyOf_val hci] at h1 h2 h3 h4
      simp only [evalSymCond]
      exact addOv_no (by omega) (by omega)
    · rename_i wd a b
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
      have h1 := hi_ok hci h 4 (keyOf ci true wd a)
      have h2 := hi_ok hci h 4 (keyOf ci true wd b)
      have h3 := lo_ok h 2 (keyOf ci true wd a)
      have h4 := lo_ok h 2 (keyOf ci true wd b)
      rw [keyOf_val hci] at h1 h2 h3 h4
      simp only [evalSymCond]
      exact subOv_no (by omega) (by omega)
    · rename_i wd a b
      simp only [Bool.and_eq_true] at hr
      have h1 := reach_ok hci h 1 hr.1
      have h2 := reach_ok hci h 1 hr.2
      rw [keyOf_val hci, keyOf_val hci] at h1 h2
      exact key_same (by omega)
    · cases hr

theorem clash_ok {ρ : SymEnv} {ci : CanonInts} (hci : CanonIntsOk ρ ci) {ls : List SymCond}
    (h : ∀ l ∈ ls, evalSymCond ρ l = true) : clash ci ls = false := by
  cases hc : clash ci ls with
  | false => rfl
  | true =>
    exfalso
    unfold clash at hc
    rw [List.any_eq_true] at hc
    obtain ⟨l, hl, hr⟩ := hc
    have hos : Holds ρ (ls.flatMap (ordsOf ci)) := by
      intro o ho
      obtain ⟨x, hx, ho⟩ := List.mem_flatMap.mp ho
      exact ords_ok hci (h x hx) o ho
    have := refuted_ok hci hos hr
    rw [h l hl] at this
    cases this

end Range

end X64Leaf
