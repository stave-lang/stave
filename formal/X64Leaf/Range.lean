import X64Leaf.Sym.Cond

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
  | .un .not _ _ | .un .neg _ _ | .un .rev16 _ _ | .un .rev32 _ _ | .un .rev64 _ _ | .un .rbit _ _ | .un .clz _ _ => rfl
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

def hi (ci : CanonInts) (os : List Ord) : Nat → Key → Int
  | 0, k => top ci k
  | n + 1, k => os.foldl (fun m o => if o.a == k then min m (hi ci os n o.b - o.gap) else m) (top ci k)

def lo (os : List Ord) : Nat → Key → Int
  | 0, k => bot k
  | n + 1, k => os.foldl (fun m o => if o.b == k then max m (lo os n o.a + o.gap) else m) (bot k)

def near (ci : CanonInts) (os : List Ord) (g : Int) (a b : Key) : Bool :=
  (a == b && decide (g ≤ 0)) || decide (hi ci os 2 a + g ≤ lo os 2 b)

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
    decide (hi ci os 2 (keyOf ci false wd a) + hi ci os 2 (keyOf ci false wd b) ≤ topOf false wd) ||
      hasRoom ci os wd a b || hasRoom ci os wd b a
  | .addOv wd a b =>
    decide (botOf true wd ≤ lo os 2 (keyOf ci true wd a) + lo os 2 (keyOf ci true wd b)) &&
      decide (hi ci os 2 (keyOf ci true wd a) + hi ci os 2 (keyOf ci true wd b) ≤ topOf true wd)
  | .subOv wd a b =>
    decide (botOf true wd ≤ lo os 2 (keyOf ci true wd a) - hi ci os 2 (keyOf ci true wd b)) &&
      decide (hi ci os 2 (keyOf ci true wd a) - lo os 2 (keyOf ci true wd b) ≤ topOf true wd)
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

theorem hi_ok {ρ : SymEnv} {ci : CanonInts} (hci : CanonIntsOk ρ ci) {os : List Ord} (h : Holds ρ os) :
    ∀ (n : Nat) (k : Key), k.val ρ ≤ hi ci os n k
  | 0, k => top_ok hci k
  | n + 1, k => by
    unfold hi
    refine foldl_keeps (P := fun m => k.val ρ ≤ m) os _ (top_ok hci k) (fun m o ho hm => ?_)
    split
    · rename_i he
      have he := beq_iff_eq.mp he
      have h1 := h o ho
      have h2 := hi_ok hci h n o.b
      rw [he] at h1
      exact Int.le_min.mpr ⟨hm, by omega⟩
    · exact hm

theorem lo_ok {ρ : SymEnv} {os : List Ord} (h : Holds ρ os) :
    ∀ (n : Nat) (k : Key), lo os n k ≤ k.val ρ
  | 0, k => bot_ok k
  | n + 1, k => by
    unfold lo
    refine foldl_keeps (P := fun m => m ≤ k.val ρ) os _ (bot_ok k) (fun m o ho hm => ?_)
    split
    · rename_i he
      have he := beq_iff_eq.mp he
      have h1 := h o ho
      have h2 := lo_ok h n o.a
      rw [he] at h1
      exact Int.max_le.mpr ⟨hm, by omega⟩
    · exact hm

theorem near_ok {ρ : SymEnv} {ci : CanonInts} (hci : CanonIntsOk ρ ci) {os : List Ord} (h : Holds ρ os) {g : Int}
    {a b : Key} (hn : near ci os g a b = true) : a.val ρ + g ≤ b.val ρ := by
  simp only [near, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hn
  rcases hn with ⟨rfl, hg⟩ | hn
  · omega
  · have h1 := hi_ok hci h 2 a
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
      · have h1 := hi_ok hci h 2 (keyOf ci false wd a)
        have h2 := hi_ok hci h 2 (keyOf ci false wd b)
        rw [keyOf_val hci] at h1 h2
        omega
      · exact hasRoom_ok hci h hr
      · have := hasRoom_ok hci h hr
        omega
    · rename_i wd a b
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
      have h1 := hi_ok hci h 2 (keyOf ci true wd a)
      have h2 := hi_ok hci h 2 (keyOf ci true wd b)
      have h3 := lo_ok h 2 (keyOf ci true wd a)
      have h4 := lo_ok h 2 (keyOf ci true wd b)
      rw [keyOf_val hci] at h1 h2 h3 h4
      simp only [evalSymCond]
      exact addOv_no (by omega) (by omega)
    · rename_i wd a b
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
      have h1 := hi_ok hci h 2 (keyOf ci true wd a)
      have h2 := hi_ok hci h 2 (keyOf ci true wd b)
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
