import WasmLeaf.Shape
import WasmLeaf.CallHeld

set_option autoImplicit false

namespace WasmLeaf.Path

open Wasm (IntTy IntRel IntUn IntBin LoadOp StoreOp Memory Value ValTy Instr Label)

structure Know where
  facts : List Fact
  spans : List (Tm × Nat)
  cells : List (Nat × LoadOp × SV)
  atoms : Nat
  ver : Nat
  need : Nat
  offs : List (Nat × Nat)
  cap : Nat
deriving Repr, Inhabited

structure Spot where
  pc : Nat
  locals : List SV
  stack : List SV
  labels : List Label
deriving Repr, Inhabited

inductive Next
  | to (w : Spot)
  | ask (t : Tm)
  | put (w : Spot) (i : Nat) (op : StoreOp) (v : SV)
  | stop

def learn2 (fs : List Fact) (t : Tm) (b : Bool) : List Fact :=
  let s := strip t
  (.rel .i64 .eq s.1 (.const 0), !(b == s.2)) :: learn fs t b

theorem learn2_holds {θ : Env} {fs : List Fact} (hf : Holds θ fs) {t : Tm} {b : Bool} (h : eval θ t ≠ 0 ↔ b = true) :
    Holds θ (learn2 fs t b) := by
  intro f hm
  rcases List.mem_cons.mp hm with rfl | hm
  · dsimp only
    rw [strip_eval] at h
    show relV .i64 .eq (eval θ (strip t).1) 0 ≠ 0 ↔ _
    have e : relV .i64 .eq (eval θ (strip t).1) 0 = b2 (eval θ (strip t).1 == 0) := rfl
    rw [e, b2_ne, beq_iff_eq]
    revert h
    by_cases hz : eval θ (strip t).1 = 0 <;> cases b <;> cases (strip t).2 <;> simp [hz]
  · exact learn_holds hf h f hm

def learnN : Nat → List Fact → Tm → Bool → List Fact
  | 0, fs, _, _ => fs
  | n + 1, fs, t, b => learnN n (learn2 fs t b) (strip t).1 (b == (strip t).2)

theorem learnN_holds {θ : Env} : ∀ (n : Nat) {fs : List Fact}, Holds θ fs → ∀ {t : Tm} {b : Bool}, (eval θ t ≠ 0 ↔ b = true) → Holds θ (learnN n fs t b)
  | 0, _, hf, _, _, _ => hf
  | n + 1, _, hf, t, b, h => by
    refine learnN_holds n (learn2_holds hf h) ?_
    rw [strip_eval] at h
    revert h
    cases b <;> cases (strip t).2 <;> simp

def Know.learn (k : Know) (t : Tm) (b : Bool) : Know := { k with facts := learnN 3 k.facts t b }

def sumB (θ : Env) (w : Nat) (xs : List Tm) : BitVec w := (xs.map fun t => (eval θ t).setWidth w).sum

def lin32 : Tm → List Tm × BitVec 32
  | .const v => ([], lo v)
  | .low a => lin32 a
  | .bin .i32 .add a b => ((lin32 a).1 ++ (lin32 b).1, (lin32 a).2 + (lin32 b).2)
  | .bin .i64 .add a b => ((lin32 a).1 ++ (lin32 b).1, (lin32 a).2 + (lin32 b).2)
  | t => ([mkLow t], 0)

def lin64 : Tm → List Tm × BitVec 64
  | .const v => ([], v)
  | .bin .i64 .add a b => ((lin64 a).1 ++ (lin64 b).1, (lin64 a).2 + (lin64 b).2)
  | t => ([t], 0)

theorem sumB_append (θ : Env) (w : Nat) (xs ys : List Tm) : sumB θ w (xs ++ ys) = sumB θ w xs + sumB θ w ys := by
  unfold sumB
  rw [List.map_append, List.sum_append]

theorem sumB_one (θ : Env) (w : Nat) (t : Tm) : sumB θ w [t] = (eval θ t).setWidth w := by
  show (eval θ t).setWidth w + 0 = _
  exact BitVec.add_zero _

theorem sumB_perm {θ : Env} {w : Nat} {xs ys : List Tm} (h : xs.Perm ys) : sumB θ w xs = sumB θ w ys := by
  unfold sumB
  have key : ∀ {l r : List (BitVec w)}, l.Perm r → l.sum = r.sum := by
    intro l r h
    induction h with
    | nil => rfl
    | cons x _ ih => rw [List.sum_cons, List.sum_cons, ih]
    | swap x y l => rw [List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons, ← BitVec.add_assoc, ← BitVec.add_assoc, BitVec.add_comm x y]
    | trans _ _ h1 h2 => exact h1.trans h2
  exact key (h.map fun t => (eval θ t).setWidth w)

theorem lin32_ok (θ : Env) : ∀ t : Tm, lo (eval θ t) = sumB θ 32 (lin32 t).1 + (lin32 t).2 := by
  have one : ∀ t : Tm, lo (eval θ t) = sumB θ 32 [mkLow t] + 0 := by
    intro t
    rw [sumB_one, mkLow_eval]
    exact ((BitVec.add_zero _).trans (lo_up _)).symm
  have two : ∀ (xs ys : List Tm) (c d : BitVec 32), sumB θ 32 xs + c + (sumB θ 32 ys + d) = sumB θ 32 (xs ++ ys) + (c + d) := by
    intro xs ys c d
    rw [sumB_append, BitVec.add_assoc, BitVec.add_assoc]
    congr 1
    rw [← BitVec.add_assoc, ← BitVec.add_assoc, BitVec.add_comm c]
  intro t
  induction t with
  | const v => exact (BitVec.zero_add _).symm
  | low a ih => show lo (up (lo (eval θ a))) = _; rw [lo_up]; exact ih
  | bin t op a b ha hb =>
    cases t <;> cases op <;> first
      | exact one _
      | (show lo (up (lo (eval θ a) + lo (eval θ b))) = _
         rw [lo_up, ha, hb]; exact two _ _ _ _)
      | (show lo (eval θ a + eval θ b) = _
         rw [lo_add, ha, hb]; exact two _ _ _ _)
  | _ => exact one _

theorem lin64_ok (θ : Env) : ∀ t : Tm, eval θ t = sumB θ 64 (lin64 t).1 + (lin64 t).2 := by
  have one : ∀ t : Tm, eval θ t = sumB θ 64 [t] + 0 := by
    intro t
    rw [sumB_one, BitVec.setWidth_eq]
    exact (BitVec.add_zero _).symm
  have two : ∀ (xs ys : List Tm) (c d : BitVec 64), sumB θ 64 xs + c + (sumB θ 64 ys + d) = sumB θ 64 (xs ++ ys) + (c + d) := by
    intro xs ys c d
    rw [sumB_append, BitVec.add_assoc, BitVec.add_assoc]
    congr 1
    rw [← BitVec.add_assoc, ← BitVec.add_assoc, BitVec.add_comm c]
  intro t
  induction t with
  | const v => exact (BitVec.zero_add _).symm
  | bin t op a b ha hb =>
    cases t <;> cases op <;> first
      | exact one _
      | (show eval θ a + eval θ b = _
         rw [ha, hb]; exact two _ _ _ _)
  | _ => exact one _

def off32 (a b : Tm) (d : Nat) : Bool := (lin32 a).1.isPerm (lin32 b).1 && (lin32 a).2 == (lin32 b).2 + BitVec.ofNat 32 d

def same64 (a b : Tm) : Bool := (lin64 a).1.isPerm (lin64 b).1 && (lin64 a).2 == (lin64 b).2

theorem off32_ok {a b : Tm} {d : Nat} (h : off32 a b d = true) (θ : Env) : lo (eval θ a) = lo (eval θ b) + BitVec.ofNat 32 d := by
  unfold off32 at h
  rw [Bool.and_eq_true, List.isPerm_iff, beq_iff_eq] at h
  rw [lin32_ok θ a, lin32_ok θ b, h.2, sumB_perm h.1, BitVec.add_assoc]

theorem same64_ok {a b : Tm} (h : same64 a b = true) (θ : Env) : eval θ a = eval θ b := by
  unfold same64 at h
  rw [Bool.and_eq_true, List.isPerm_iff, beq_iff_eq] at h
  rw [lin64_ok θ a, lin64_ok θ b, h.2, sumB_perm h.1]

def Spot.go (w : Spot) (st : List SV) : Spot := { w with pc := w.pc + 1, stack := st }

def tyI : IntTy → ValTy | .i32 => .i32 | .i64 => .i64

def storeTy : StoreOp → ValTy
  | .i64 => .i64 | .f32 => .f32 | .f64 => .f64 | _ => .i32

def loadTy : LoadOp → ValTy
  | .i64 => .i64 | .f32 => .f32 | .f64 => .f64 | _ => .i32

def fo (need : Nat) : Tm → Option Nat
  | .atom 0 => some need
  | .low t => fo need t
  | .bin .i32 .add t (.const c) => (fo need t).bind fun j =>
    if 4294967296 ≤ c.toNat then none
    else if j + c.toNat ≤ need then some (j + c.toNat)
    else if 4294967296 - c.toNat ≤ j then some (j - (4294967296 - c.toNat)) else none
  | .bin .i64 .add t (.const c) => (fo need t).bind fun j =>
    if j + c.toNat ≤ need then some (j + c.toNat)
    else if 18446744073709551616 - c.toNat ≤ j then some (j - (18446744073709551616 - c.toNat)) else none
  | _ => none

def frT (need j : Nat) : Tm := mkAdd .i32 (.low (.atom 0)) (.const (BitVec.ofNat 64 ((4294967296 - (need - j)) % 4294967296)))

def Scr (θ : Env) (need : Nat) (offs : List (Nat × Nat)) (x : Nat) : Prop :=
  (θ.atom 0).toNat - need ≤ x ∧ x < (θ.atom 0).toNat ∧
    ∀ o ∈ offs, ¬ ((θ.atom 0).toNat - need + o.1 ≤ x ∧ x < (θ.atom 0).toNat - need + o.1 + o.2)

structure View (θ : Env) (g : Memory) (k : Know) : Prop where
  size : (θ.mem k.ver).size = g.size
  get : ∀ x, ¬ Scr θ k.need k.offs x → (θ.mem k.ver).get x = g.get x

theorem View.slice {θ : Env} {g : Memory} {k : Know} (V : View θ g k) {a n : Nat} (h : ∀ i, i < n → ¬ Scr θ k.need k.offs (a + i)) :
    (θ.mem k.ver).slice a n = g.slice a n := by
  unfold Memory.slice
  exact List.map_congr_left fun i hi => V.get _ (h i (List.mem_range.mp hi))

def SpanOk (θ : Env) (g : Memory) (k : Know) (p : Tm × Nat) : Prop :=
  0 < p.2 ∧ (eval θ p.1).toNat + p.2 ≤ g.size ∧ k.cap ≤ (eval θ p.1).toNat ∧ ∀ i, i < p.2 → ¬ Scr θ k.need k.offs ((eval θ p.1).toNat + i)

structure Knows (θ : Env) (g : Memory) (k : Know) : Prop where
  facts : Holds θ k.facts
  view : View θ g k
  spans : ∀ p ∈ k.spans, SpanOk θ g k p
  size : g.size ≤ 2 ^ 32
  base : k.need ≤ (θ.atom 0).toNat ∧ (θ.atom 0).toNat ≤ g.size ∧ (θ.atom 0).toNat < 2 ^ 32
  cells : ∀ c ∈ k.cells, c.1 + c.2.1.bytes ≤ k.need ∧ apartFrom k.offs c.1 c.2.1.bytes = true ∧
    c.2.1.value (Ir.nat (g.slice ((θ.atom 0).toNat - k.need + c.1) c.2.1.bytes)) = val θ c.2.2

theorem fo_ok {θ : Env} {need : Nat} (hn : need ≤ (θ.atom 0).toNat) (hz : (θ.atom 0).toNat < 2 ^ 32) :
    ∀ {t : Tm} {j : Nat}, fo need t = some j → (eval θ t).toNat = (θ.atom 0).toNat - need + j ∧ j ≤ need := by
  intro t
  induction t with
  | atom n =>
    intro j h
    unfold fo at h
    split at h
    · rename_i e
      cases e
      cases h
      show (θ.atom 0).toNat = _ ∧ _
      omega
    · rename_i e; cases e
    · rename_i e; cases e
    · rename_i e; cases e
    · cases h
  | low t ih =>
    intro j h
    obtain ⟨h1, h2⟩ := ih h
    refine ⟨?_, h2⟩
    show (up (lo (eval θ t))).toNat = _
    rw [up_toNat, lo_toNat]
    omega
  | bin t op a b ha _ =>
    intro j h
    unfold fo at h
    split at h
    · rename_i e; cases e
    · rename_i e; cases e
    · rename_i a' c e
      cases e
      obtain ⟨i, h1, h2⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨h3, h4⟩ := ha h1
      show (up (lo (eval θ a) + lo c)).toNat = _ ∧ _
      rw [up_toNat, BitVec.toNat_add, lo_toNat, lo_toNat]
      split at h2
      · cases h2
      · split at h2
        · cases h2; omega
        · split at h2 <;> cases h2
          omega
    · rename_i a' c e
      cases e
      obtain ⟨i, h1, h2⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨h3, h4⟩ := ha h1
      show (eval θ a + c).toNat = _ ∧ _
      have := c.isLt
      rw [BitVec.toNat_add]
      split at h2
      · cases h2; omega
      · split at h2 <;> cases h2
        omega
    · cases h
  | _ => intro j h; exact absurd h (by unfold fo; exact fun e => (nomatch e))

theorem frT_ok {θ : Env} {need j : Nat} (hn : need ≤ (θ.atom 0).toNat) (hz : (θ.atom 0).toNat < 2 ^ 32) (hj : j ≤ need) :
    (eval θ (frT need j)).toNat = (θ.atom 0).toNat - need + j := by
  unfold frT
  rw [mkAdd_eval]
  show (up (lo (up (lo (θ.atom 0))) + lo (BitVec.ofNat 64 _))).toNat = _
  rw [lo_up, up_toNat, BitVec.toNat_add, lo_toNat, lo_toNat, BitVec.toNat_ofNat]
  omega

def covers (k : Know) (a : Tm) (off n : Nat) (p : Tm × Nat) : Bool :=
  decide (n ≤ p.2) &&
    ((off == 0 && mkLow p.1 == mkLow a) ||
     (match a, p.1 with | .const x, .const y => (lo x).toNat + off == y.toNat | _, _ => false) ||
     (match p.1 with
     | .bin .i64 .add r (.const d) => d.toNat == off && decide (off < 4294967296) && (mkLow r == mkLow a || off32 r a 0) &&
        (decide (off ≤ k.cap) || (k.spans.any fun q => q.1 == r) || decide (ubF k.facts r < 4294967296))
     | _ => false) ||
     (decide (off ≤ k.cap ∧ off < 4294967296) && off32 p.1 a off) ||
     match fo k.need a, fo k.need p.1 with | some i, some j => i + off == j | _, _ => false)

theorem small_low {θ : Env} {t a : Tm} (h : (eval θ t).toNat < 2 ^ 32) (e : mkLow t = mkLow a) :
    (lo (eval θ a)).toNat = (eval θ t).toNat := by
  have h1 := congrArg (eval θ) e
  rw [mkLow_eval, mkLow_eval] at h1
  rw [← up_inj h1, lo_toNat, Nat.mod_eq_of_lt h]

theorem covers_ok {θ : Env} {g : Memory} {k : Know} (K : Knows θ g k) {a : Tm} {off n : Nat} {p : Tm × Nat} (hp : p ∈ k.spans)
    (h : covers k a off n p = true) :
    (lo (eval θ a)).toNat + off = (eval θ p.1).toNat ∧ (lo (eval θ a)).toNat + off + n ≤ g.size ∧ n ≤ p.2 := by
  have hk := K.spans p hp
  unfold SpanOk at hk
  have hz := K.size
  have hb := K.base
  unfold covers at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hn, h⟩ := h
  have key : (lo (eval θ a)).toNat + off = (eval θ p.1).toNat := by
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with (((h | h) | h) | h) | h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, small_low (by omega) h.2, Nat.add_zero]
    · split at h
      · rename_i x y e
        rw [e]
        exact beq_iff_eq.mp h
      · cases h
    · split at h
      · rename_i r d e
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨h1, h0⟩, h2⟩, h3⟩ := h
        have e1 : eval θ p.1 = eval θ r + d := by rw [e]; rfl
        have h2 : mkLow r = mkLow a ∨ lo (eval θ r) = lo (eval θ a) := h2.imp id fun h2 => (off32_ok h2 θ).trans (BitVec.add_zero _)
        have hr := (eval θ r).isLt
        have h5 : (eval θ r).toNat < 2 ^ 32 := by
          rcases h3 with (h3 | ⟨q, h3, h4⟩) | h3
          · rw [e1, BitVec.toNat_add] at hk
            omega
          · have hq := K.spans q h3
            unfold SpanOk at hq
            rw [h4] at hq
            omega
          · exact Nat.lt_of_le_of_lt (ubF_le K.facts r) h3
        have h6 : (lo (eval θ a)).toNat = (eval θ r).toNat := by
          rcases h2 with h2 | h2
          · exact small_low h5 h2
          · rw [← h2, lo_toNat, Nat.mod_eq_of_lt h5]
        rw [h6]
        rw [e1] at hk ⊢
        rw [BitVec.toNat_add] at hk ⊢
        rw [Nat.mod_eq_of_lt (by omega), h1]
      · cases h
    · rw [Bool.and_eq_true, decide_eq_true_eq] at h
      have h1 := congrArg BitVec.toNat (off32_ok h.2 θ)
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, lo_toNat] at h1
      have := (lo (eval θ a)).isLt
      omega
    · split at h
      · rename_i i j e1 e2
        have h1 := fo_ok hb.1 hb.2.2 e1
        have h2 := fo_ok hb.1 hb.2.2 e2
        have h3 := beq_iff_eq.mp h
        rw [lo_toNat, h2.1]
        omega
      · cases h
  exact ⟨key, by omega, hn⟩

theorem val32 {θ : Env} {x : SV} (h : x.ty = .i32) : val θ x = .i32 (lo (eval θ x.tm)) := by unfold val; rw [h]
theorem val64 {θ : Env} {x : SV} (h : x.ty = .i64) : val θ x = .i64 (eval θ x.tm) := by unfold val; rw [h]

theorem v32 (θ : Env) (t : Tm) : val θ ⟨.i32, t⟩ = .i32 (lo (eval θ t)) := rfl
theorem v64 (θ : Env) (t : Tm) : val θ ⟨.i64, t⟩ = .i64 (eval θ t) := rfl

def binS (k : Know) (t : IntTy) (op : IntBin) (a b : Tm) : Option Tm :=
  match op with
  | .divU | .remU | .remS => if decideT k.facts (mkRel t .eq b (.const 0)) = some false then some (mkBin t op a b) else none
  | .divS =>
    if decideT k.facts (mkRel t .eq b (.const 0)) = some false ∧
      (decideT k.facts (mkRel t .eq b (.const (match t with | .i32 => 4294967295 | .i64 => BitVec.allOnes 64))) = some false ∨
        decideT k.facts (mkRel t .eq a (.const (match t with | .i32 => 2147483648 | .i64 => BitVec.intMin 64))) = some false)
    then some (mkBin t op a b) else none
  | _ => some (mkBin t op a b)

theorem rel_false {θ : Env} {fs : List Fact} (hf : Holds θ fs) {t : IntTy} {a : Tm} {c : W64}
    (h : decideT fs (mkRel t .eq a (.const c)) = some false) : match t with | .i32 => lo (eval θ a) ≠ lo c | .i64 => eval θ a ≠ c := by
  have h1 := decideT_eval hf h
  rw [mkRel_eval] at h1
  cases t with
  | i32 =>
    intro e
    have : relV .i32 .eq (eval θ a) (eval θ (.const c)) = 1 := by
      show b2 (lo (eval θ a) == lo c) = 1
      rw [e]; simp [b2]
    rw [this] at h1
    exact absurd (h1.mp (by decide)) (by decide)
  | i64 =>
    intro e
    have : relV .i64 .eq (eval θ a) (eval θ (.const c)) = 1 := by
      show b2 (eval θ a == c) = 1
      rw [e]; simp [b2]
    rw [this] at h1
    exact absurd (h1.mp (by decide)) (by decide)

theorem of_guard {α : Type} {p : Prop} [Decidable p] {x y : α} (h : (if p then some x else none) = some y) : p ∧ x = y := by
  by_cases hp : p
  · rw [ite_eq_left hp] at h; exact ⟨hp, Option.some.inj h⟩
  · rw [ite_eq_right hp] at h; cases h

theorem binS_ok {θ : Env} {g : Memory} {k : Know} (K : Knows θ g k) {t : IntTy} {op : IntBin} {a b c : Tm} (h : binS k t op a b = some c) :
    match t with
    | .i32 => op.eval (lo (eval θ a)) (lo (eval θ b)) = .ok (lo (eval θ c))
    | .i64 => op.eval (eval θ a) (eval θ b) = .ok (eval θ c) := by
  have key : ∀ {w : Nat} (x y : BitVec w), (y = 0 → op ≠ .divS ∧ op ≠ .divU ∧ op ≠ .remS ∧ op ≠ .remU) →
      (x = BitVec.intMin w ∧ y = BitVec.allOnes w → op ≠ .divS) → op.eval x y = .ok (tot op x y) := by
    intro w x y h1 h2
    unfold tot
    cases op
    case divS =>
      have h0 : ¬ y = 0 := fun e => (h1 e).1 rfl
      have h3 : ¬ (x = BitVec.intMin w ∧ y = BitVec.allOnes w) := fun e => h2 e rfl
      unfold IntBin.eval
      dsimp only
      rw [ite_eq_right h0, ite_eq_right h3]
    all_goals first
      | rfl
      | (have h0 : ¬ y = 0 := fun e => by have := h1 e; simp at this
         unfold IntBin.eval
         dsimp only
         rw [ite_eq_right h0])
  have done : c = mkBin t op a b ∧ (match t with
      | .i32 => (lo (eval θ b) = 0 → op ≠ .divS ∧ op ≠ .divU ∧ op ≠ .remS ∧ op ≠ .remU) ∧
        (lo (eval θ a) = BitVec.intMin 32 ∧ lo (eval θ b) = BitVec.allOnes 32 → op ≠ .divS)
      | .i64 => (eval θ b = 0 → op ≠ .divS ∧ op ≠ .divU ∧ op ≠ .remS ∧ op ≠ .remU) ∧
        (eval θ a = BitVec.intMin 64 ∧ eval θ b = BitVec.allOnes 64 → op ≠ .divS)) := by
    unfold binS at h
    split at h
    case h_5 =>
      cases h
      refine ⟨rfl, ?_⟩
      cases t <;> cases op <;> simp_all
    case h_4 =>
      obtain ⟨⟨h1, h2⟩, rfl⟩ := of_guard h
      have h1 := rel_false K.facts h1
      refine ⟨rfl, ?_⟩
      cases t with
      | i32 =>
        refine ⟨fun e => absurd e h1, fun e => ?_⟩
        rcases h2 with h2 | h2
        · exact absurd e.2 (rel_false K.facts h2)
        · exact absurd e.1 (rel_false K.facts h2)
      | i64 =>
        refine ⟨fun e => absurd e h1, fun e => ?_⟩
        rcases h2 with h2 | h2
        · exact absurd e.2 (rel_false K.facts h2)
        · exact absurd e.1 (rel_false K.facts h2)
    all_goals
      obtain ⟨h1, rfl⟩ := of_guard h
      have h1 := rel_false K.facts h1
      refine ⟨rfl, ?_⟩
      cases t with
      | i32 => exact ⟨fun e => absurd e h1, fun _ => by simp⟩
      | i64 => exact ⟨fun e => absurd e h1, fun _ => by simp⟩
  obtain ⟨rfl, h2⟩ := done
  cases t with
  | i32 =>
    dsimp only at h2 ⊢
    rw [key _ _ h2.1 h2.2, mkBin_eval]
    show _ = Except.ok (lo (up _))
    rw [lo_up]
  | i64 =>
    dsimp only at h2 ⊢
    rw [key _ _ h2.1 h2.2, mkBin_eval]
    rfl

def findSpan (k : Know) (a : Tm) (off n : Nat) : Option (Tm × Nat) := k.spans.find? (covers k a off n)

def findCell (k : Know) (a : Tm) (off : Nat) (op : LoadOp) : Option (Nat × LoadOp × SV) :=
  (fo k.need a).bind fun i => k.cells.find? fun c => c.1 == i + off && c.2.1 == op

def loadS (k : Know) (op : LoadOp) (a : Tm) (off : Nat) : Option SV :=
  match findCell k a off op with
  | some c => some c.2.2
  | none => (findSpan k a off op.bytes).map fun p => ⟨loadTy op, .load op k.ver p.1⟩

def wplain (k : Know) (i : Instr) (st : List SV) : Option (List SV) :=
  match i with
  | .nop => some st
  | .drop => match st with | _ :: st => some st | _ => none
  | .i32Const v => some (⟨.i32, .const (up v)⟩ :: st)
  | .i64Const v => some (⟨.i64, .const v⟩ :: st)
  | .f32Const v => some (⟨.f32, .const (up v)⟩ :: st)
  | .f64Const v => some (⟨.f64, .const v⟩ :: st)
  | .select => match st with
    | c :: b :: a :: st =>
      if c.ty = .i32 ∧ a.ty = b.ty then match decideT k.facts (mkLow c.tm) with
        | some true => some (a :: st)
        | some false => some (b :: st)
        | none => some (⟨a.ty, mkIte (mkLow c.tm) a.tm b.tm⟩ :: st)
      else none
    | _ => none
  | .eqz t => match st with
    | a :: st => if a.ty = tyI t then some (⟨.i32, mkRel t .eq a.tm (.const 0)⟩ :: st) else none
    | _ => none
  | .intRel t op => match st with
    | b :: a :: st => if a.ty = tyI t ∧ b.ty = tyI t then some (⟨.i32, mkRel t op a.tm b.tm⟩ :: st) else none
    | _ => none
  | .intUn t op => match st with
    | a :: st => if a.ty = tyI t then some (⟨tyI t, mkUn t op a.tm⟩ :: st) else none
    | _ => none
  | .intBin t op => match st with
    | b :: a :: st => if a.ty = tyI t ∧ b.ty = tyI t then (binS k t op a.tm b.tm).map fun c => ⟨tyI t, c⟩ :: st else none
    | _ => none
  | .cvt .wrap => match st with | a :: st => if a.ty = .i64 then some (⟨.i32, mkLow a.tm⟩ :: st) else none | _ => none
  | .cvt .extendU => match st with | a :: st => if a.ty = .i32 then some (⟨.i64, mkLow a.tm⟩ :: st) else none | _ => none
  | .cvt .extendS => match st with | a :: st => if a.ty = .i32 then some (⟨.i64, mkSext 32 a.tm⟩ :: st) else none | _ => none
  | .cvt .ext8 => match st with | a :: st => if a.ty = .i32 then some (⟨.i32, mkLow (mkSext 8 a.tm)⟩ :: st) else none | _ => none
  | .cvt .ext16 => match st with | a :: st => if a.ty = .i32 then some (⟨.i32, mkLow (mkSext 16 a.tm)⟩ :: st) else none | _ => none
  | .load op x => match st with
    | a :: st => if a.ty = .i32 then (loadS k op a.tm x.offset).map (· :: st) else none
    | _ => none
  | _ => none

theorem lo_sext {n : Nat} (hn : n ≤ 32) (x : W64) : lo (sextV n x) = ((lo x).setWidth n).signExtend 32 := by
  unfold sextV lo
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, BitVec.msb_eq_getLsbD_last]
  by_cases h1 : i < n
  · simp [h1, hi]; omega
  · simp [h1, hi]
    by_cases h2 : n = 0
    · subst h2; simp
    · have : n - 1 < 32 := by omega
      simp [this, show i < 64 by omega]

theorem load_val (θ : Env) (op : LoadOp) (v : Nat) (t : Tm) :
    val θ ⟨loadTy op, .load op v t⟩ = op.value (Ir.nat ((θ.mem v).slice (eval θ t).toNat op.bytes)) := by
  cases op <;> simp only [loadTy, val, eval, loadV, LoadOp.value, bitsV, lo_up]

theorem loadS_ok {θ : Env} {g : Memory} {k : Know} (K : Knows θ g k) {op : LoadOp} {a : Tm} {off : Nat} {s : SV}
    (h : loadS k op a off = some s) : g.load ((lo (eval θ a)).toNat + off) op.bytes = some (Ir.nat (g.slice ((lo (eval θ a)).toNat + off) op.bytes)) ∧
      op.value (Ir.nat (g.slice ((lo (eval θ a)).toNat + off) op.bytes)) = val θ s := by
  have hb := K.base
  unfold loadS at h
  unfold Memory.load
  split at h
  · rename_i c hc
    cases h
    unfold findCell at hc
    obtain ⟨i, h1, h2⟩ := Option.bind_eq_some_iff.mp hc
    have h3 := List.find?_some h2
    simp only [Bool.and_eq_true, beq_iff_eq] at h3
    obtain ⟨h4, _, h5⟩ := K.cells c (List.mem_of_find?_eq_some h2)
    have h6 := fo_ok hb.1 hb.2.2 h1
    rw [h3.1, h3.2] at h5
    rw [h3.1, h3.2] at h4
    have e : (lo (eval θ a)).toNat + off = (θ.atom 0).toNat - k.need + (i + off) := by rw [lo_toNat]; omega
    rw [e]
    exact ⟨ite_eq_left (by omega), h5⟩
  · obtain ⟨p, hf, h2⟩ := Option.map_eq_some_iff.mp h
    cases h2
    have h1 := covers_ok K (List.mem_of_find?_eq_some hf) (List.find?_some hf)
    refine ⟨ite_eq_left h1.2.1, ?_⟩
    rw [load_val, h1.1, K.view.slice fun i hi => (K.spans p (List.mem_of_find?_eq_some hf)).2.2.2 i (by have := h1.2.2; omega)]

theorem wplain_ok {θ : Env} {g : Memory} {k : Know} (K : Knows θ g k) {most : Nat} {i : Instr} {st st' : List SV}
    (h : wplain k i st = some st') : Wasm.plain most i (st.map (val θ)) g = .ok (st'.map (val θ)) g := by
  unfold wplain at h
  split at h
  case h_1 => cases h; unfold Wasm.plain; cases st <;> rfl
  case h_2 => split at h <;> cases h; rfl
  case h_3 v => cases h; unfold Wasm.plain; simp only [List.map_cons, val, eval, lo_up]
  case h_4 => cases h; unfold Wasm.plain; simp only [List.map_cons, val, eval]
  case h_5 => cases h; unfold Wasm.plain; simp only [List.map_cons, val, eval, lo_up]
  case h_6 => cases h; unfold Wasm.plain; simp only [List.map_cons, val, eval]
  case h_7 =>
    split at h
    · rename_i c b a st
      split at h
      · rename_i hc
        obtain ⟨hc, hab⟩ := hc
        simp only [List.map_cons, val32 hc]
        unfold Wasm.plain
        dsimp only
        have e : (eval θ (mkLow c.tm) ≠ 0) ↔ ¬ lo (eval θ c.tm) = 0 := by rw [mkLow_eval]; exact not_congr up_zero
        split at h <;> cases h
        · rename_i hd
          have h1 := e.mp ((decideT_eval K.facts hd).mpr rfl)
          rw [ite_eq_right h1]; rfl
        · rename_i hd
          have h1 : lo (eval θ c.tm) = 0 := Classical.byContradiction fun h2 => by
            have := (decideT_eval K.facts hd).mp (e.mpr h2)
            cases this
          rw [ite_eq_left h1]; rfl
        · congr 1
          simp only [List.map_cons, List.cons.injEq, and_true]
          by_cases h1 : lo (eval θ c.tm) = 0
          · rw [ite_eq_left h1]
            unfold val
            simp only [mkIte_eval, mkLow_eval, h1, ← hab]
            rfl
          · rw [ite_eq_right h1]
            unfold val
            have h2 : ¬ up (lo (eval θ c.tm)) = 0 := fun h3 => h1 (up_zero.mp h3)
            simp only [mkIte_eval, mkLow_eval, h2, ite_false]
      · cases h
    · cases h
  case h_8 t =>
    split at h
    · rename_i a st
      split at h <;> cases h
      rename_i ha
      cases t with
      | i32 =>
        simp only [List.map_cons, val32 ha, v32, mkRel_eval]
        unfold Wasm.plain Wasm.bool relV IntRel.eval
        simp only [lo_b2]; rfl
      | i64 =>
        simp only [List.map_cons, val64 ha, v32, mkRel_eval]
        unfold Wasm.plain Wasm.bool relV IntRel.eval
        simp only [lo_b2]; rfl
    · cases h
  case h_9 t op =>
    split at h
    · rename_i b a st
      split at h <;> cases h
      rename_i ha
      cases t with
      | i32 =>
        simp only [List.map_cons, val32 ha.1, val32 ha.2, v32, mkRel_eval]
        unfold Wasm.plain Wasm.bool relV
        simp only [lo_b2]
      | i64 =>
        simp only [List.map_cons, val64 ha.1, val64 ha.2, v32, mkRel_eval]
        unfold Wasm.plain Wasm.bool relV
        simp only [lo_b2]
    · cases h
  case h_10 t op =>
    split at h
    · rename_i a st
      split at h <;> cases h
      rename_i ha
      cases t with
      | i32 => simp only [List.map_cons, val32 ha, tyI, v32, mkUn_eval, unV, lo_up]; rfl
      | i64 => simp only [List.map_cons, val64 ha, tyI, v64, mkUn_eval, unV]; rfl
    · cases h
  case h_11 t op =>
    split at h
    · rename_i b a st
      split at h
      · rename_i ha
        cases hb : binS k t op a.tm b.tm with
        | none => rw [hb] at h; cases h
        | some c =>
          rw [hb] at h
          cases h
          have h1 := binS_ok K hb
          cases t with
          | i32 =>
            simp only [List.map_cons, val32 ha.1, val32 ha.2, tyI, v32]
            unfold Wasm.plain
            dsimp only at h1 ⊢
            rw [h1]
          | i64 =>
            simp only [List.map_cons, val64 ha.1, val64 ha.2, tyI, v64]
            unfold Wasm.plain
            dsimp only at h1 ⊢
            rw [h1]
      · cases h
    · cases h
  case h_12 => 
    split at h
    · split at h <;> cases h
      rename_i ha
      simp only [List.map_cons, val64 ha, v32, mkLow_eval, lo_up]; rfl
    · cases h
  case h_13 => 
    split at h
    · split at h <;> cases h
      rename_i ha
      simp only [List.map_cons, val32 ha, v64, mkLow_eval]; rfl
    · cases h
  case h_14 => 
    split at h
    · split at h <;> cases h
      rename_i ha
      simp only [List.map_cons, val32 ha, v64, mkSext_eval]; rfl
    · cases h
  case h_15 => 
    split at h
    · split at h <;> cases h
      rename_i ha
      simp only [List.map_cons, val32 ha, v32, mkLow_eval, mkSext_eval, lo_up, lo_sext (show 8 ≤ 32 by decide)]; rfl
    · cases h
  case h_16 => 
    split at h
    · split at h <;> cases h
      rename_i ha
      simp only [List.map_cons, val32 ha, v32, mkLow_eval, mkSext_eval, lo_up, lo_sext (show 16 ≤ 32 by decide)]; rfl
    · cases h
  case h_17 op x =>
    split at h
    · rename_i a st
      split at h
      · rename_i ha
        obtain ⟨v, hv, e⟩ := Option.map_eq_some_iff.mp h
        cases e
        obtain ⟨h1, h2⟩ := loadS_ok K hv
        simp only [List.map_cons, val32 ha]
        unfold Wasm.plain
        dsimp only
        rw [h1, ← h2]
      · cases h
    · cases h
  case h_18 => cases h

def bran (w : Spot) (st : List SV) (l : Nat) : Option Spot :=
  match w.labels[l]? with
  | none => none
  | some b => if st.length < b.arity + b.height then none
    else some { w with pc := b.cont, stack := st.take b.arity ++ st.drop (st.length - b.height), labels := w.labels.drop (l + 1) }

def Next.of : Option Spot → Next
  | some w => .to w
  | none => .stop

def Next.on (k : Know) (x : SV) (yes no : Next) : Next :=
  if x.ty = .i32 then match decideT k.facts (mkLow x.tm) with
    | some true => yes
    | some false => no
    | none => .ask (mkLow x.tm)
  else .stop

theorem lo_const {t : Tm} {v : W64} (h : mkLow t = .const v) (θ : Env) : lo (eval θ t) = BitVec.ofNat 32 v.toNat := by
  have h1 := congrArg (eval θ) h
  rw [mkLow_eval] at h1
  have h1 : up (lo (eval θ t)) = v := h1
  apply BitVec.eq_of_toNat_eq
  rw [← h1, up_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lo (eval θ t)).isLt]

def wnext (b : Wasm.Body) (k : Know) (w : Spot) : Next :=
  match b.code[w.pc]? with
  | none => .stop
  | some i => match i with
    | .localGet x => .of ((w.locals[x]?).map fun v => w.go (v :: w.stack))
    | .localSet x => match w.stack with
      | v :: st => if x < w.locals.length then .to { w.go st with locals := w.locals.set x v } else .stop
      | _ => .stop
    | .localTee x => match w.stack with
      | v :: st => if x < w.locals.length then .to { w.go (v :: st) with locals := w.locals.set x v } else .stop
      | _ => .stop
    | .globalGet x => if x = 0 then .to (w.go (⟨.i32, frT k.need 0⟩ :: w.stack)) else .stop
    | .block t => .of ((b.span w.pc).map fun e =>
        { w with pc := w.pc + 1, labels := ⟨e.stop + 1, t.arity, w.stack.length⟩ :: w.labels })
    | .loop _ => .to { w with pc := w.pc + 1, labels := ⟨w.pc, 0, w.stack.length⟩ :: w.labels }
    | .if_ t => match w.stack, b.span w.pc with
      | x :: st, some e => .on k x
          (.to { w with pc := w.pc + 1, stack := st, labels := ⟨e.stop + 1, t.arity, st.length⟩ :: w.labels })
          (match e.other with
            | some p => .to { w with pc := p + 1, stack := st, labels := ⟨e.stop + 1, t.arity, st.length⟩ :: w.labels }
            | none => .to { w with pc := e.stop + 1, stack := st })
      | _, _ => .stop
    | .else_ => match w.labels with
      | l :: ls => .to { w with pc := l.cont, labels := ls }
      | [] => .stop
    | .end_ => match w.labels with
      | _ :: ls => .to { w with pc := w.pc + 1, labels := ls }
      | [] => .stop
    | .br l => .of (bran w w.stack l)
    | .brTable ls d => match w.stack with
      | x :: st => match mkLow x.tm with
        | .const z => if x.ty = .i32 then .of (bran w st ((ls[(BitVec.ofNat 32 z.toNat).toNat]?).getD d)) else .stop
        | _ => .stop
      | _ => .stop
    | .brIf l => match w.stack with
      | x :: st => .on k x (.of (bran w st l)) (.to (w.go st))
      | _ => .stop
    | .store op x => match w.stack with
      | v :: a :: st => if a.ty = .i32 ∧ v.ty = storeTy op then match fo k.need a.tm with
          | some i => if i + x.offset + op.bytes ≤ k.need ∧ apartFrom k.offs (i + x.offset) op.bytes = true
            then .put (w.go st) (i + x.offset) op v else .stop
          | none => .stop
        else .stop
      | _ => .stop
    | i => .of ((wplain k i w.stack).map w.go)

def frameOf (θ : Env) (wf ar : Nat) (w : Spot) : Wasm.Frame :=
  ⟨wf, w.pc, ar, w.locals.map (val θ), w.stack.map (val θ), w.labels⟩

theorem Next.of_to {o : Option Spot} {w : Spot} (h : Next.of o = .to w) : o = some w := by
  cases o <;> cases h; rfl

theorem Next.on_to {θ : Env} {g : Memory} {k : Know} (K : Knows θ g k) {x : SV} {yes no : Next} {w : Spot}
    (h : Next.on k x yes no = .to w) :
    (∃ c : BitVec 32, val θ x = .i32 c ∧ ((c ≠ 0 ∧ yes = .to w) ∨ (c = 0 ∧ no = .to w))) := by
  unfold Next.on at h
  split at h
  · rename_i ht
    refine ⟨_, val32 ht, ?_⟩
    have e : (eval θ (mkLow x.tm) ≠ 0) ↔ ¬ lo (eval θ x.tm) = 0 := by rw [mkLow_eval]; exact not_congr up_zero
    split at h
    · rename_i hd
      exact .inl ⟨e.mp ((decideT_eval K.facts hd).mpr rfl), h⟩
    · rename_i hd
      refine .inr ⟨Classical.byContradiction fun h2 => ?_, h⟩
      have := (decideT_eval K.facts hd).mp (e.mpr h2)
      cases this
    · cases h
  · cases h

theorem map_set {α β : Type} (f : α → β) (l : List α) (n : Nat) (x : α) : (l.set n x).map f = (l.map f).set n (f x) := by
  exact List.map_set

theorem bran_ok {θ : Env} {wf ar : Nat} {w w' : Spot} {st : List SV} {l : Nat} (h : bran w st l = some w') (a : Wasm.State)
    (rest : List Wasm.Frame) :
    Wasm.branch a { frameOf θ wf ar w with stack := st.map (val θ) } rest l = .next { a with frames := frameOf θ wf ar w' :: rest } := by
  unfold bran at h
  cases hl : w.labels[l]? with
  | none => rw [hl] at h; cases h
  | some b =>
    rw [hl] at h
    dsimp only at h
    split at h <;> cases h
    rename_i hs
    unfold Wasm.branch frameOf
    dsimp only
    rw [ite_eq_right (Nat.ne_of_lt (List.getElem?_eq_some_iff.mp hl).1), hl]
    dsimp only
    rw [List.length_map, ite_eq_right hs]
    simp only [List.map_append, List.map_take, List.map_drop]

def settled (a : Wasm.State) (fr : Wasm.Frame) (rest : List Wasm.Frame) : Wasm.Eff → Wasm.Out
  | .ok st m => .next { a with frames := fr.go st :: rest, mem := m }
  | .trap k => .trap k
  | .stuck w => .stuck w
  | .ask q k => .ask q fun v => (k v).map fun p => { a with frames := fr.go p.1 :: rest, mem := p.2 }

theorem plain_exec {θ : Env} {k : Know} {wf ar : Nat} {w w' : Spot} {M : Wasm.Module} {b : Wasm.Body} {a : Wasm.State}
    {rest : List Wasm.Frame} {i : Instr} (K : Knows θ a.mem k) (h : Next.of ((wplain k i w.stack).map w.go) = .to w')
    (hi : Wasm.exec M b a (frameOf θ wf ar w) rest i =
      settled a (frameOf θ wf ar w) rest (Wasm.plain M.mostPages i (w.stack.map (val θ)) a.mem)) :
    Wasm.exec M b a (frameOf θ wf ar w) rest i = .next { a with frames := frameOf θ wf ar w' :: rest } := by
  cases hp : wplain k i w.stack with
  | none => rw [hp] at h; cases h
  | some st =>
    rw [hp] at h
    cases h
    rw [hi, wplain_ok K hp]
    rfl

theorem wnext_ok {θ : Env} {k : Know} {wf ar : Nat} {w w' : Spot} {M : Wasm.Module} {b : Wasm.Body} {a : Wasm.State}
    {rest : List Wasm.Frame} (K : Knows θ a.mem k) (hb : M.body? wf = some b) (hf : a.frames = frameOf θ wf ar w :: rest)
    (hg : ∃ gs, a.globals = .i32 (lo (eval θ (frT k.need 0))) :: gs) (h : wnext b k w = .to w') : Wasm.step M a = .next { a with frames := frameOf θ wf ar w' :: rest } := by
  unfold wnext at h
  cases hc : b.code[w.pc]? with
  | none => rw [hc] at h; cases h
  | some i =>
    rw [hc] at h
    rw [Wasm.step_eq hf hb hc]
    cases i with
    | localGet x =>
      have h := Next.of_to h
      cases hx : w.locals[x]? with
      | none => rw [hx] at h; cases h
      | some v =>
        rw [hx] at h
        cases h
        unfold Wasm.exec frameOf
        dsimp only
        rw [List.getElem?_map, hx]
        rfl
    | localSet x =>
      dsimp only at h
      split at h
      · rename_i v st hs
        split at h <;> cases h
        rename_i hx
        have e : frameOf θ wf ar w = { frameOf θ wf ar w with stack := val θ v :: st.map (val θ) } := by
          unfold frameOf; rw [hs, List.map_cons]
        rw [e]
        unfold Wasm.exec
        dsimp only
        rw [ite_eq_left (show x < (frameOf θ wf ar w).locals.length by unfold frameOf; rw [List.length_map]; exact hx)]
        simp only [frameOf, Spot.go, Wasm.Frame.go, List.map_set]
      · cases h
    | localTee x =>
      dsimp only at h
      split at h
      · rename_i v st hs
        split at h <;> cases h
        rename_i hx
        have e : frameOf θ wf ar w = { frameOf θ wf ar w with stack := val θ v :: st.map (val θ) } := by
          unfold frameOf; rw [hs, List.map_cons]
        rw [e]
        unfold Wasm.exec
        dsimp only
        rw [ite_eq_left (show x < (frameOf θ wf ar w).locals.length by unfold frameOf; rw [List.length_map]; exact hx)]
        simp only [frameOf, Spot.go, Wasm.Frame.go, List.map_set, List.map_cons]
      · cases h
    | globalGet x =>
      dsimp only at h
      split at h <;> cases h
      rename_i hx
      subst hx
      obtain ⟨gs, hg⟩ := hg
      unfold Wasm.exec frameOf
      dsimp only
      rw [hg]
      rfl
    | block t =>
      have h := Next.of_to h
      cases hs : b.span w.pc with
      | none => rw [hs] at h; cases h
      | some e =>
        rw [hs] at h
        cases h
        unfold Wasm.exec frameOf
        dsimp only
        rw [hs]
        simp only [List.length_map]
    | loop t =>
      cases h
      unfold Wasm.exec frameOf
      simp only [List.length_map]
    | if_ t =>
      dsimp only at h
      split at h
      · rename_i x st e hs he
        obtain ⟨c, h1, h2⟩ := Next.on_to K h
        have e' : frameOf θ wf ar w = { frameOf θ wf ar w with stack := .i32 c :: st.map (val θ) } := by
          unfold frameOf; rw [hs, List.map_cons, h1]
        rw [e']
        unfold Wasm.exec
        dsimp only
        rw [show (frameOf θ wf ar w).pc = w.pc from rfl, he]
        dsimp only
        rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · cases h4
          rw [ite_eq_left h3]
          simp only [frameOf, List.length_map]
        · rw [ite_eq_right (not_not_intro h3)]
          cases ho : e.other with
          | none => rw [ho] at h4; cases h4; rfl
          | some p => rw [ho] at h4; cases h4; simp only [frameOf, List.length_map]
      · cases h
    | else_ =>
      dsimp only at h
      split at h <;> cases h
      rename_i l ls hl
      unfold Wasm.exec frameOf
      dsimp only
      rw [hl]
    | end_ =>
      dsimp only at h
      split at h <;> cases h
      rename_i l ls hl
      unfold Wasm.exec frameOf
      dsimp only
      rw [hl]
    | br l =>
      have h := Next.of_to h
      exact bran_ok h a rest
    | brTable ls d =>
      dsimp only at h
      split at h
      · rename_i x st hs
        split at h
        · rename_i z hz
          split at h
          · rename_i ht
            have e : frameOf θ wf ar w = { frameOf θ wf ar w with stack := .i32 (BitVec.ofNat 32 z.toNat) :: st.map (val θ) } := by
              unfold frameOf; rw [hs, List.map_cons, val32 ht, lo_const hz θ]
            rw [e]
            unfold Wasm.exec
            dsimp only
            exact bran_ok (Next.of_to h) a rest
          · cases h
        · cases h
      · cases h
    | brIf l =>
      dsimp only at h
      split at h
      · rename_i x st hs
        obtain ⟨c, h1, h2⟩ := Next.on_to K h
        have e : frameOf θ wf ar w = { frameOf θ wf ar w with stack := .i32 c :: st.map (val θ) } := by
          unfold frameOf; rw [hs, List.map_cons, h1]
        rw [e]
        unfold Wasm.exec
        dsimp only
        rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · rw [ite_eq_right h3]
          exact bran_ok (Next.of_to h4) a rest
        · rw [ite_eq_left h3]
          cases h4
          rfl
      · cases h
    | nop => exact plain_exec K h rfl
    | drop => exact plain_exec K h rfl
    | select => exact plain_exec K h rfl
    | i32Const _ => exact plain_exec K h rfl
    | i64Const _ => exact plain_exec K h rfl
    | f32Const _ => exact plain_exec K h rfl
    | f64Const _ => exact plain_exec K h rfl
    | eqz _ => exact plain_exec K h rfl
    | intRel _ _ => exact plain_exec K h rfl
    | intUn _ _ => exact plain_exec K h rfl
    | intBin _ _ => exact plain_exec K h rfl
    | cvt _ => exact plain_exec K h rfl
    | load _ _ => exact plain_exec K h rfl
    | store op x =>
      dsimp only at h
      split at h
      · split at h
        · split at h
          · split at h <;> cases h
          · cases h
        · cases h
      · cases h
    | _ => exact absurd h (by simp [wplain, Next.of])

def cellOf (i : Nat) (v : SV) : StoreOp → List (Nat × LoadOp × SV)
  | .i64 => [(i, .i64, v)]
  | .i32 => [(i, .i32, v)]
  | .f64 => [(i, .f64, v)]
  | .f32 => [(i, .f32, v)]
  | _ => []

def awayFrom (i n : Nat) (cs : List (Nat × LoadOp × SV)) : List (Nat × LoadOp × SV) :=
  cs.filter fun c => decide (c.1 + c.2.1.bytes ≤ i) || decide (i + n ≤ c.1)

def Know.put (k : Know) (i : Nat) (op : StoreOp) (v : SV) : Know := { k with cells := cellOf i v op ++ awayFrom i op.bytes k.cells }

theorem number_some {θ : Env} {op : StoreOp} {v : SV} (h : v.ty = storeTy op) : ∃ n, op.number (val θ v) = some n := by
  obtain ⟨t, tm⟩ := v
  cases h
  cases op <;> exact ⟨_, rfl⟩

theorem slice_put {g : Memory} {a : Nat} {bs : List UInt8} : (g.put a bs).slice a bs.length = bs := by
  unfold Memory.slice
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.getElem_map, List.getElem_range, Wasm.Memory.get_put, ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem h2]
  rfl

theorem slice_apart {g : Memory} {a b n : Nat} {bs : List UInt8} (h : b + n ≤ a ∨ a + bs.length ≤ b) : (g.put a bs).slice b n = g.slice b n := by
  unfold Memory.slice
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.mp hi
  rw [Wasm.Memory.get_put]
  split
  · rw [List.getElem?_eq_none (by omega)]
    rfl
  · rfl

theorem cellOf_ok {θ : Env} {i n : Nat} {op : StoreOp} {v : SV} (hv : op.number (val θ v) = some n) :
    ∀ c ∈ cellOf i v op, c.1 = i ∧ c.2.1.bytes = op.bytes ∧ c.2.1.value (Ir.nat (Ir.bytes op.bytes n)) = val θ c.2.2 := by
  obtain ⟨t, tm⟩ := v
  intro c hc
  cases op <;> first
    | (cases t <;> first
        | (cases hv
           cases List.mem_singleton.mp hc
           refine ⟨rfl, rfl, ?_⟩
           rw [num_bytes, Nat.mod_eq_of_lt (by exact BitVec.isLt _)]
           unfold val LoadOp.value
           simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq])
        | (cases hv; cases hc)
        | cases hv)
    | cases hc

theorem wput_ok {θ : Env} {k : Know} {wf ar : Nat} {w w' : Spot} {M : Wasm.Module} {b : Wasm.Body} {a : Wasm.State} {i : Nat}
    {op : StoreOp} {v : SV} {rest : List Wasm.Frame} (K : Knows θ a.mem k) (hb : M.body? wf = some b)
    (hf : a.frames = frameOf θ wf ar w :: rest) (h : wnext b k w = .put w' i op v) :
    ∃ n, i + op.bytes ≤ k.need ∧ apartFrom k.offs i op.bytes = true ∧
      Wasm.step M a = .next { a with frames := frameOf θ wf ar w' :: rest, mem := a.mem.put ((θ.atom 0).toNat - k.need + i) (Ir.bytes op.bytes n) } ∧
      Knows θ (a.mem.put ((θ.atom 0).toNat - k.need + i) (Ir.bytes op.bytes n)) (k.put i op v) := by
  have hbs := K.base
  unfold wnext at h
  cases hc : b.code[w.pc]? with
  | none => rw [hc] at h; cases h
  | some ins =>
    rw [hc] at h
    rw [Wasm.step_eq hf hb hc]
    cases ins with
    | store op' x =>
      dsimp only at h
      split at h
      · rename_i _ a' st hs
        split at h
        · rename_i ht
          split at h
          · rename_i j hj
            split at h <;> cases h
            rename_i hi
            obtain ⟨n, hn⟩ := number_some (θ := θ) ht.2
            have h1 := fo_ok hbs.1 hbs.2.2 hj
            have e1 : (lo (eval θ a'.tm)).toNat + x.offset = (θ.atom 0).toNat - k.need + (j + x.offset) := by rw [lo_toNat]; omega
            have hl : (Ir.bytes op.bytes n).length = op.bytes := held_len _ _
            refine ⟨n, hi.1, hi.2, ?_, ?_⟩
            · have e2 : frameOf θ wf ar w = { frameOf θ wf ar w with stack := val θ v :: .i32 (lo (eval θ a'.tm)) :: st.map (val θ) } := by
                unfold frameOf; rw [hs, List.map_cons, List.map_cons, val32 ht.1]
              rw [e2]
              show settled a _ rest (Wasm.plain _ _ _ _) = _
              unfold Wasm.plain
              dsimp only
              rw [hn]
              dsimp only
              unfold Memory.store
              rw [e1, ite_eq_left (by omega)]
              rfl
            · have hz : (a.mem.put ((θ.atom 0).toNat - k.need + (j + x.offset)) (Ir.bytes op.bytes n)).size = a.mem.size := Wasm.Memory.put_size _ _ _
              refine ⟨K.facts, ⟨K.view.size.trans hz.symm, fun y hy => ?_⟩, fun p hp => ?_, by rw [hz]; exact K.size, by rw [hz]; exact hbs, ?_⟩
              · show (θ.mem k.ver).get y = _
                rw [K.view.get y hy, Wasm.Memory.get_put]
                split
                · rename_i hy0
                  by_cases h3 : y - ((θ.atom 0).toNat - k.need + (j + x.offset)) < op.bytes
                  · refine absurd (show Scr θ k.need k.offs y from ⟨by omega, by omega, fun o ho => ?_⟩) hy
                    have := List.all_eq_true.mp hi.2 o ho
                    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
                    omega
                  · rw [List.getElem?_eq_none (by omega)]; rfl
                · rfl
              · obtain ⟨p1, p2, p3⟩ := K.spans p hp
                exact ⟨p1, by rw [hz]; exact p2, p3⟩
              · intro c hc'
                rcases List.mem_append.mp hc' with hc' | hc'
                · obtain ⟨c1, c2, c3⟩ := cellOf_ok hn c hc'
                  rw [c1, c2]
                  refine ⟨hi.1, hi.2, ?_⟩
                  have := slice_put (g := a.mem) (a := (θ.atom 0).toNat - k.need + (j + x.offset)) (bs := Ir.bytes op.bytes n)
                  rw [hl] at this
                  show c.2.1.value (Ir.nat (Memory.slice _ ((θ.atom 0).toNat - k.need + (j + x.offset)) op.bytes)) = _
                  rw [this]
                  exact c3
                · obtain ⟨c1, c2⟩ := List.mem_filter.mp hc'
                  simp only [Bool.or_eq_true, decide_eq_true_eq] at c2
                  obtain ⟨c3, c4, c5⟩ := K.cells c c1
                  refine ⟨c3, c4, ?_⟩
                  show c.2.1.value (Ir.nat (Memory.slice _ ((θ.atom 0).toNat - k.need + c.1) c.2.1.bytes)) = _
                  rw [slice_apart (by rw [hl]; omega)]
                  exact c5
          · cases h
        · cases h
      · cases h
    | if_ t =>
      dsimp only at h
      split at h
      · unfold Next.on at h
        split at h
        · split at h
          · cases h
          · split at h <;> cases h
          · cases h
        · cases h
      · cases h
    | brTable ls d =>
      dsimp only at h
      split at h
      · split at h
        · split at h
          · unfold Next.of at h; split at h <;> cases h
          · cases h
        · cases h
      · cases h
    | brIf l =>
      dsimp only at h
      split at h
      · unfold Next.on at h
        split at h
        · split at h
          · unfold Next.of at h; split at h <;> cases h
          · cases h
          · cases h
        · cases h
      · cases h
    | _ =>
      dsimp only at h
      first
        | (unfold Next.of at h; split at h <;> cases h)
        | (split at h <;> first | cases h | (split at h <;> cases h))
        | cases h

end WasmLeaf.Path
