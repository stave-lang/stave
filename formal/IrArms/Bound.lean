import IrArms.Rules
set_option autoImplicit false

namespace Ir.Arms.Bound

open Tab

variable {F : Fixed} {T : Tables} {tab : Tab} {φ : Nat → Val} {own : Nat → Option IT}

abbrev Rim := Int × Int
def Rim.Has (r : Rim) (z : Int) : Prop := r.1 ≤ z ∧ z ≤ r.2
def Rim.of (t : IT) : Rim := (t.lo, t.hi)
def Rim.inside (r : Rim) (t : IT) : Bool := t.fits r.1 && t.fits r.2
def Told (r : Option Rim) (z : Int) : Prop := ∀ a, r = some a → a.Has z

def both : Option Rim → Option Rim → Option Rim
  | some a, some b => some (max a.1 b.1, min a.2 b.2)
  | some a, none => some a
  | none, b => b

theorem fits_def {t : IT} {z : Int} : t.fits z = true ↔ t.lo ≤ z ∧ z ≤ t.hi := by
  simp only [IT.fits, Bool.and_eq_true, decide_eq_true_eq]

theorem of_has {t : IT} {z : Int} : (Rim.of t).Has z ↔ t.fits z = true := fits_def.symm

theorem inside_fits {t : IT} {r : Rim} {z : Int} (h : r.inside t = true) (k : r.Has z) : t.fits z = true := by
  simp only [Rim.inside, Bool.and_eq_true, fits_def] at h
  exact fits_def.mpr ⟨Int.le_trans h.1.1 k.1, Int.le_trans k.2 h.2.2⟩

theorem told_some {r : Rim} {z : Int} (h : r.Has z) : Told (some r) z := fun _ e => by cases e; exact h
theorem told_none {z : Int} : Told none z := fun _ e => by cases e

theorem both_told {a b : Option Rim} {z : Int} (ha : Told a z) (hb : Told b z) : Told (both a b) z := by
  unfold both
  split
  · rename_i x y
    have h1 := ha x rfl
    have h2 := hb y rfl
    exact told_some ⟨Int.max_le.mpr ⟨h1.1, h2.1⟩, Int.le_min.mpr ⟨h1.2, h2.2⟩⟩
  · exact ha
  · exact hb

def turned (t : IT) (r : Option Rim) : Rim := match r with
  | some r => if r.inside t then r else .of t
  | none => .of t

theorem turned_has {s : Bool} {w : IntW} {r : Option Rim} {z : Int} (h : Told r z) :
    (turned ⟨s, w.bits⟩ r).Has ((IT.mk s w.bits).wrap z) := by
  unfold turned
  split
  · rename_i r
    split
    · rename_i c
      rw [wrap_same (inside_fits c (h r rfl))]; exact h r rfl
    · exact of_has.mpr (wrap_fits s w z)
  · exact of_has.mpr (wrap_fits s w z)

def spread (t : IT) (o : Arith) (a b : Rim) : Option Rim :=
  match o with
  | .add => some (min 0 (a.1 + b.1), max 0 (a.2 + b.2))
  | .sub => some (min 0 (a.1 - b.2), max 0 (a.2 - b.1))
  | .mul => if 0 ≤ a.1 ∧ 0 ≤ b.1 then some (0, a.2 * b.2) else none
  | .div => if 0 ≤ a.1 ∧ 0 ≤ b.1 then some (0, a.2) else none
  | .rem => if 0 ≤ a.1 ∧ 0 ≤ b.1 then some (0, max 0 (b.2 - 1)) else none
  | .shr => if 0 ≤ a.1 ∧ 0 ≤ b.1 ∧ b.1 < t.bits then some (0, a.2 / 2 ^ b.1.toNat) else none
  | _ => none

def outcome : Res → Int | .ok z => z | .trap _ => 0

theorem keep_ok {t : IT} {z y : Int} (h : t.keep z = .ok y) : y = z ∧ t.fits z = true := by
  unfold IT.keep at h; split at h
  · cases h; exact ⟨rfl, by assumption⟩
  · cases h

theorem has_zero {a : Rim} {z : Int} (h : a.Has z) (h0 : 0 ≤ a.1) : 0 ≤ a.2 := Int.le_trans h0 (Int.le_trans h.1 h.2)

theorem spread_has {t : IT} {o : Arith} {a b r : Rim} {x y : Int} (h : spread t o a b = some r) (ha : a.Has x) (hb : b.Has y) :
    r.Has (outcome (o.run t x y)) := by
  obtain ⟨a1, a2⟩ := ha
  obtain ⟨b1, b2⟩ := hb
  cases o <;> simp only [spread, reduceCtorEq] at h
  · cases h
    cases e : Arith.run t .add x y with
    | trap _ => exact ⟨Int.min_le_left _ _, Int.le_max_left _ _⟩
    | ok z => obtain ⟨rfl, _⟩ := keep_ok e; simp only [outcome, Rim.Has]; omega
  · cases h
    cases e : Arith.run t .sub x y with
    | trap _ => exact ⟨Int.min_le_left _ _, Int.le_max_left _ _⟩
    | ok z => obtain ⟨rfl, _⟩ := keep_ok e; simp only [outcome, Rim.Has]; omega
  · split at h
    · rename_i c
      cases h
      have p : 0 ≤ x * y ∧ x * y ≤ a.2 * b.2 :=
        ⟨Int.mul_nonneg (by omega) (by omega), Int.mul_le_mul a2 b2 (by omega) (by omega)⟩
      cases e : Arith.run t .mul x y with
      | trap _ => exact ⟨Int.le_refl _, Int.le_trans p.1 p.2⟩
      | ok z => obtain ⟨rfl, _⟩ := keep_ok e; exact p
    · cases h
  · split at h
    · rename_i c
      cases h
      cases e : Arith.run t .div x y with
      | trap _ => exact ⟨Int.le_refl _, by simp only [outcome]; omega⟩
      | ok z =>
        simp only [Arith.run] at e
        split at e
        · cases e
        · obtain ⟨rfl, _⟩ := keep_ok e
          simp only [outcome, Rim.Has]
          rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]
          exact ⟨Int.ediv_nonneg (by omega) (by omega), Int.le_trans (Int.ediv_le_self _ (by omega)) a2⟩
    · cases h
  · split at h
    · rename_i c
      cases h
      cases e : Arith.run t .rem x y with
      | trap _ => exact ⟨Int.le_refl _, Int.le_max_left _ _⟩
      | ok z =>
        simp only [Arith.run] at e
        split at e
        · cases e
        · split at e
          · cases e
            simp only [outcome, Rim.Has]
            rw [Int.tmod_eq_emod_of_nonneg (by omega)]
            have h1 := Int.emod_nonneg x (b := y) (by omega)
            have h2 := Int.emod_lt_of_pos x (b := y) (by omega)
            omega
          · cases e
    · cases h
  · split at h
    · rename_i c
      cases h
      have top : 0 ≤ a.2 / 2 ^ b.1.toNat := Int.ediv_nonneg (by omega) (Int.le_of_lt (Int.pow_pos (by decide)))
      cases e : Arith.run t .shr x y with
      | trap _ => exact ⟨Int.le_refl _, top⟩
      | ok z =>
        simp only [Arith.run] at e
        split at e
        · rename_i k hk
          cases e
          unfold IT.amount at hk
          split at hk
          · cases hk
            have low : (2 : Int) ^ b.1.toNat ≤ 2 ^ y.toNat := by
              exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : b.1.toNat ≤ y.toNat)
            have pk : (0 : Int) < 2 ^ y.toNat := Int.pow_pos (by decide)
            refine ⟨Int.ediv_nonneg (by omega) (Int.le_of_lt pk), Int.le_trans ?_ (Int.ediv_le_ediv (Int.pow_pos (by decide)) a2)⟩
            refine Int.le_ediv_of_mul_le (Int.pow_pos (by decide)) (Int.le_trans (Int.mul_le_mul_of_nonneg_left low (Int.ediv_nonneg (by omega) (Int.le_of_lt pk))) ?_)
            exact Int.ediv_mul_le x (Int.ne_of_gt pk)
          · cases hk
        · cases e
    · cases h

def wraps : Cast → Bool | .exact | .wrap => true | _ => false

def under (t : IT) (r : Option Rim) : Option Rim := match r with
  | some r => if 0 ≤ r.1 ∧ t.fits r.2 then some (0, r.2) else none
  | none => none

def shape (T : Types) (look : Tm → Option Rim) : Tm → Option Rim
  | .app (.cast c) ty tys [a] => match num T ty with
    | some (s, w) => if wraps c && T.plain (.cast c) ty tys then some (turned ⟨s, w.bits⟩ (look a)) else none
    | none => none
  | .app (.arith o) ty tys [a, b] => match num T ty, look a, look b with
    | some (s, w), some p, some q => if T.plain (.arith o) ty tys then spread ⟨s, w.bits⟩ o p q else none
    | _, _, _ => none
  | .app (.total .and) ty tys [a, b] => match num T ty with
    | some (s, w) => if T.plain (.total .and) ty tys then both (under ⟨s, w.bits⟩ (look a)) (under ⟨s, w.bits⟩ (look b)) else none
    | none => none
  | _ => none

theorem arith_eval {o : Arith} {ty : Option Ty} {tys : List (Option Ty)} {s : Bool} {w : IntW} (hn : num T.types ty = some (s, w))
    (hp : T.types.plain (.arith o) ty tys = true) (a b : Tm) :
    ((Tm.app (.arith o) ty tys [a, b]).eval F T φ).toInt = outcome (o.run ⟨s, w.bits⟩ (a.eval F T φ).toInt (b.eval F T φ).toInt) := by
  obtain ⟨u, rfl, hu⟩ := num_key hn
  rw [Tm.eval, got_plain hp rfl]
  simp only [runScalar, Option.getD_some, hu, Key.it, Tm.evals, List.getD_cons_zero, List.getD_cons_succ]
  cases o.run ⟨s, w.bits⟩ (a.eval F T φ).toInt (b.eval F T φ).toInt <;> rfl

theorem under_has {s : Bool} {w : IntW} {r : Option Rim} {z : Int} (h : Told r z) (x : Nat) :
    Told (under ⟨s, w.bits⟩ r) ((IT.mk s w.bits).wrap (Nat.land x ((IT.mk s w.bits).rep z))) := by
  unfold under
  split
  · rename_i r
    split
    · rename_i c
      have k := h r rfl
      have z0 : 0 ≤ z := Int.le_trans c.1 k.1
      have zf : (IT.mk s w.bits).fits z = true :=
        fits_def.mpr ⟨Int.le_trans (fits_def.mp (fits_zero s w)).1 z0, Int.le_trans k.2 (fits_def.mp c.2).2⟩
      have := and_range z0 zf x
      exact told_some ⟨this.1, Int.le_trans this.2 k.2⟩
    · exact told_none
  · exact told_none

theorem shape_spec {look : Tm → Option Rim} (hl : ∀ a, Told (look a) (a.eval F T φ).toInt) (t : Tm) :
    Told (shape T.types look t) (t.eval F T φ).toInt := by
  unfold shape
  split
  · rename_i c ty tys a
    split
    · rename_i s w hn
      split
      · rename_i hp
        rw [Bool.and_eq_true] at hp
        obtain ⟨u, rfl, hu⟩ := num_key hn
        refine told_some ?_
        rw [Tm.eval, got_plain hp.2 rfl]
        simp only [runScalar, Got.out, Option.getD_some, Tm.evals, List.getD_cons_zero]
        have e : (c.run T.types u (a.eval F T φ)).toInt = (IT.mk s w.bits).wrap (a.eval F T φ).toInt := by
          cases c <;> first | (cases hp.1; done) | simp only [Cast.run, hu, Key.isInt, ite_true, Key.val, Key.it, Val.toInt]
        rw [e]
        exact turned_has (hl a)
      · exact told_none
    · exact told_none
  · rename_i o ty tys a b
    split
    · rename_i s w p q hn h1 h2
      split
      · rename_i hp
        intro r hr
        rw [arith_eval hn hp]
        exact spread_has hr (hl a p h1) (hl b q h2)
      · exact told_none
    · exact told_none
  · rename_i ty tys a b
    split
    · rename_i s w hn
      split
      · rename_i hp
        have e : ((Tm.app (.total .and) ty tys [a, b]).eval F T φ).toInt =
            (IT.mk s w.bits).wrap (Nat.land ((IT.mk s w.bits).rep (a.eval F T φ).toInt) ((IT.mk s w.bits).rep (b.eval F T φ).toInt)) := by
          rw [Tm.eval, got_plain hp rfl, num_run (r := (IT.mk s w.bits).wrap (Nat.land ((IT.mk s w.bits).rep (a.eval F T φ).toInt) ((IT.mk s w.bits).rep (b.eval F T φ).toInt))) hn rfl]
          rfl
        rw [e]
        refine both_told ?_ (under_has (hl b) _)
        rw [show Nat.land ((IT.mk s w.bits).rep (a.eval F T φ).toInt) ((IT.mk s w.bits).rep (b.eval F T φ).toInt) =
          Nat.land ((IT.mk s w.bits).rep (b.eval F T φ).toInt) ((IT.mk s w.bits).rep (a.eval F T φ).toInt) from Nat.and_comm _ _]
        exact under_has (hl a) _
      · exact told_none
    · exact told_none
  · exact told_none

def hull (T : Types) (tab : Tab) (own : Nat → Option IT) : Nat → Tm → Option Rim
  | _, .int z => some (z, z)
  | 0, .name i => (own i).map .of
  | n + 1, .name i => both ((own i).map .of) ((tab.nodes[i]?).bind (shape T (hull T tab own n)))
  | _, _ => none

theorem own_told (ho : Vouched φ own) (i : Nat) : Told ((own i).map .of) (φ i).toInt := by
  intro r hr
  obtain ⟨t, h1, rfl⟩ := Option.map_eq_some_iff.mp hr
  exact of_has.mpr (ho i t h1)

theorem hull_spec (h : Fit F T tab φ) (ho : Vouched φ own) : ∀ (n : Nat) (a : Tm), Told (hull T.types tab own n a) (a.eval F T φ).toInt
  | n, .int z => by cases n <;> exact told_some ⟨Int.le_refl _, Int.le_refl _⟩
  | 0, .name i => own_told ho i
  | n + 1, .name i => by
    refine both_told (own_told ho i) ?_
    intro r hr
    obtain ⟨t, h1, h2⟩ := Option.bind_eq_some_iff.mp hr
    have := shape_spec (F := F) (φ := φ) (hull_spec h ho n) t r h2
    rw [h.node i t h1] at this
    exact this
  | 0, .bool _ | 0, .word _ | 0, .cst _ | 0, .app .. | 0, .elem .. | 0, .off .. => told_none
  | _ + 1, .bool _ | _ + 1, .word _ | _ + 1, .cst _ | _ + 1, .app .. | _ + 1, .elem .. | _ + 1, .off .. => told_none

structure Gap where
  low : Tm
  high : Tm
  step : Int

def Gap.Holds (F : Fixed) (T : Tables) (φ : Nat → Val) (g : Gap) : Prop := (g.low.eval F T φ).toInt + g.step ≤ (g.high.eval F T φ).toInt

def lined (o : Total) (b : Bool) (x y : Tm) : List Gap :=
  match o, b with
  | .lt, true | .ge, false => [⟨x, y, 1⟩]
  | .ge, true | .lt, false => [⟨y, x, 0⟩]
  | .gt, true | .le, false => [⟨y, x, 1⟩]
  | .le, true | .gt, false => [⟨x, y, 0⟩]
  | _, _ => []

def gapOf (T : Types) (b : Bool) : Tm → List Gap
  | .app (.total o) ty tys [x, y] => if T.plain (.total o) ty tys && isBool T ty then lined o b x y else []
  | _ => []

def gapIn : Tm → List Gap
  | .app .checkBounds _ _ [x, y] => [⟨x, y, 1⟩]
  | _ => []

def gaps (T : Types) (tab : Tab) : List Gap :=
  (tab.truth.toList.flatMap fun p => match tab.nodes[p.1]? with | some t => gapOf T p.2 t | none => []) ++
  tab.passed.toList.flatMap fun p => match tab.nodes[p.1]? with | some t => gapIn t | none => []

theorem lined_holds {o : Total} {b : Bool} {x y : Tm} {g : Gap} {k : IT}
    (h : (o.int k (x.eval F T φ).toInt (y.eval F T φ).toInt != 0) = b) (hg : g ∈ lined o b x y) : g.Holds F T φ := by
  unfold lined at hg
  split at hg <;> first | (cases hg; done) | (rw [List.mem_singleton] at hg; subst hg; simp only [Total.int, one_if, decide_eq_true_eq, decide_eq_false_iff_not] at h; simp only [Gap.Holds]; omega)

theorem lined_plain {o : Total} {b : Bool} {x y : Tm} {g : Gap} (hg : g ∈ lined o b x y) :
    o = .lt ∨ o = .le ∨ o = .gt ∨ o = .ge := by
  unfold lined at hg
  split at hg <;> first | (cases hg; done) | simp

theorem gapOf_holds {b : Bool} {t : Tm} {g : Gap} (h : (t.eval F T φ).isTrue = b) (hg : g ∈ gapOf T.types b t) : g.Holds F T φ := by
  unfold gapOf at hg
  split at hg
  · rename_i o ty tys x y
    split at hg
    · rename_i hp
      rw [Bool.and_eq_true, isBool, beq_iff_eq] at hp
      refine lined_holds (k := Key.bool.it) ?_ hg
      rw [Tm.eval, got_plain hp.1 rfl] at h
      simp only [runScalar, Got.out, Tm.evals, List.getD_cons_zero, List.getD_cons_succ] at h
      rcases lined_plain hg with rfl | rfl | rfl | rfl <;> · simp only [Total.run, hp.2, Key.val, Val.isTrue] at h; exact h
    · cases hg
  · cases hg

theorem got_check {ty : Option Ty} {tys : List (Option Ty)} {x y : Val} :
    got F T .checkBounds ty tys [x, y] = if x.toInt < y.toInt then .val none else .trap .bounds := by
  have e : act F T ⟨∅, [], 0⟩ (fun _ => 0) .checkBounds ty tys [x, y] =
      if x.toInt < y.toInt then Act.val none ⟨∅, [], 0⟩ else .trap .bounds := rfl
  unfold got
  rw [e]
  by_cases h : x.toInt < y.toInt
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

theorem gapIn_holds {t : Tm} {g : Gap} (h : t.passes F T φ) (hg : g ∈ gapIn t) : g.Holds F T φ := by
  unfold gapIn at hg
  split at hg
  · rename_i ty tys x y
    rw [List.mem_singleton] at hg
    subst hg
    obtain ⟨v, hv⟩ := h
    simp only [Tm.evals] at hv
    rw [got_check] at hv
    split at hv
    · rename_i c; simp only [Gap.Holds]; omega
    · cases hv
  · cases hg

theorem gaps_hold (h : Fit F T tab φ) {g : Gap} (hg : g ∈ gaps T.types tab) : g.Holds F T φ := by
  unfold gaps at hg
  rcases List.mem_append.mp hg with hg | hg
  · obtain ⟨⟨i, b⟩, h1, h2⟩ := List.mem_flatMap.mp hg
    dsimp only at h2
    split at h2
    · rename_i t ht
      refine gapOf_holds ?_ h2
      rw [h.node i t ht]
      exact (h.truth i b (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp h1)).2
    · cases h2
  · obtain ⟨⟨i, b⟩, h1, h2⟩ := List.mem_flatMap.mp hg
    dsimp only at h2
    split at h2
    · rename_i t ht
      obtain ⟨u, h3, h4⟩ := h.passed i b (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp h1)
      rw [ht] at h3
      cases h3
      exact gapIn_holds h4 h2
    · cases h2

def awayOf (T : Types) (b : Bool) : Tm → List (Tm × Int)
  | .app (.total .eq) ty tys [x, .int z] => if T.plain (.total .eq) ty tys && isBool T ty && !b then [(x, z)] else []
  | .app (.total .ne) ty tys [x, .int z] => if T.plain (.total .ne) ty tys && isBool T ty && b then [(x, z)] else []
  | _ => []

def aways (T : Types) (tab : Tab) : List (Tm × Int) :=
  (tab.truth.toList.flatMap fun p => match tab.nodes[p.1]? with | some t => awayOf T p.2 t | none => []) ++
  tab.ints.toList.flatMap fun p => p.2.filterMap fun q => if q.2 then none else some (.name p.1, q.1)

def Away (F : Fixed) (T : Tables) (φ : Nat → Val) (p : Tm × Int) : Prop := (p.1.eval F T φ).toInt ≠ p.2

theorem same_int {v : Val} {z : Int} : v.same (.int z) = (v.toInt == z) := by cases v <;> rfl

theorem awayOf_holds {b : Bool} {t : Tm} {p : Tm × Int} (h : (t.eval F T φ).isTrue = b) (hg : p ∈ awayOf T.types b t) : Away F T φ p := by
  unfold awayOf at hg
  split at hg
  · rename_i ty tys x z
    split at hg
    · rename_i hp
      simp only [Bool.and_eq_true, isBool, beq_iff_eq, Bool.not_eq_true'] at hp
      rw [List.mem_singleton] at hg
      subst hg
      rw [Tm.eval, got_plain hp.1.1 rfl, hp.2] at h
      simp only [runScalar, Got.out, Tm.evals, Tm.eval, List.getD_cons_zero, List.getD_cons_succ, Total.run, Val.isTrue, same_int, beq_eq_false_iff_ne] at h
      exact h
    · cases hg
  · rename_i ty tys x z
    split at hg
    · rename_i hp
      simp only [Bool.and_eq_true, isBool, beq_iff_eq] at hp
      rw [List.mem_singleton] at hg
      subst hg
      rw [Tm.eval, got_plain hp.1.1 rfl, hp.2] at h
      simp only [runScalar, Got.out, Tm.evals, Tm.eval, List.getD_cons_zero, List.getD_cons_succ, Total.run, Val.isTrue, same_int, Bool.not_eq_true', beq_eq_false_iff_ne] at h
      exact h
    · cases hg
  · cases hg

theorem aways_hold (h : Fit F T tab φ) {p : Tm × Int} (hg : p ∈ aways T.types tab) : Away F T φ p := by
  unfold aways at hg
  rcases List.mem_append.mp hg with hg | hg
  · obtain ⟨⟨i, b⟩, h1, h2⟩ := List.mem_flatMap.mp hg
    dsimp only at h2
    split at h2
    · rename_i t ht
      refine awayOf_holds ?_ h2
      rw [h.node i t ht]
      exact (h.truth i b (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp h1)).2
    · cases h2
  · obtain ⟨⟨i, l⟩, h1, h2⟩ := List.mem_flatMap.mp hg
    obtain ⟨⟨z, b⟩, h3, h4⟩ := List.mem_filterMap.mp h2
    dsimp only at h4
    split at h4
    · cases h4
    · rename_i c
      cases h4
      have := (h.ints i l (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp h1)).2 _ h3
      simp only [Bool.not_eq_true] at c
      dsimp only at this c
      rw [c, decide_eq_false_iff_not] at this
      exact this

def tight (look : Tm → Option Rim) (a : Tm) (r : Rim) (g : Gap) : Rim :=
  let r := if g.low.same a then (match look g.high with | some h => (r.1, min r.2 (h.2 - g.step)) | none => r) else r
  if g.high.same a then (match look g.low with | some l => (max r.1 (l.1 + g.step), r.2) | none => r) else r

theorem tight_has {look : Tm → Option Rim} (hl : ∀ a, Told (look a) (a.eval F T φ).toInt) {a : Tm} {r : Rim} {g : Gap}
    (h : r.Has (a.eval F T φ).toInt) (hg : g.Holds F T φ) : (tight look a r g).Has (a.eval F T φ).toInt := by
  unfold tight
  dsimp only
  have h1 : (if g.low.same a then (match look g.high with | some h => (r.1, min r.2 (h.2 - g.step)) | none => r) else r : Rim).Has (a.eval F T φ).toInt := by
    split
    · rename_i c
      have c := Tm.same_eq c
      split
      · rename_i u hu
        have := (hl _ u hu).2
        simp only [Gap.Holds, c] at hg
        exact ⟨h.1, Int.le_min.mpr ⟨h.2, by omega⟩⟩
      · exact h
    · exact h
  generalize (if g.low.same a then (match look g.high with | some h => (r.1, min r.2 (h.2 - g.step)) | none => r) else r : Rim) = q at h1 ⊢
  split
  · rename_i c
    have c := Tm.same_eq c
    split
    · rename_i u hu
      have := (hl _ u hu).1
      simp only [Gap.Holds, c] at hg
      exact ⟨Int.max_le.mpr ⟨h1.1, by omega⟩, h1.2⟩
    · exact h1
  · exact h1

def shrink (a : Tm) (r : Rim) (p : Tm × Int) : Rim :=
  if p.1.same a then (if p.2 = r.1 then (r.1 + 1, r.2) else if p.2 = r.2 then (r.1, r.2 - 1) else r) else r

theorem shrink_has {a : Tm} {r : Rim} {p : Tm × Int} (h : r.Has (a.eval F T φ).toInt) (hp : Away F T φ p) :
    (shrink a r p).Has (a.eval F T φ).toInt := by
  unfold shrink
  obtain ⟨h1, h2⟩ := h
  split
  · rename_i c
    have c := Tm.same_eq c
    simp only [Away, c] at hp
    split
    · exact ⟨by dsimp only; omega, h2⟩
    · split
      · exact ⟨h1, by dsimp only; omega⟩
      · exact ⟨h1, h2⟩
  · exact ⟨h1, h2⟩

theorem fold_has {α : Type} {f : Rim → α → Rim} {z : Int} : ∀ (l : List α) (r : Rim), r.Has z → (∀ r x, x ∈ l → r.Has z → (f r x).Has z) →
    (l.foldl f r).Has z
  | [], _, h, _ => h
  | x :: l, r, h, k => fold_has l (f r x) (k r x (by simp) h) fun r y hy => k r y (by simp [hy])

structure Facts where
  gaps : List Gap := []
  aways : List (Tm × Int) := []

structure Facts.Hold (F : Fixed) (T : Tables) (φ : Nat → Val) (k : Facts) : Prop where
  gaps : ∀ g ∈ k.gaps, g.Holds F T φ
  aways : ∀ p ∈ k.aways, Away F T φ p

def narrow (look : Tm → Option Rim) (k : Facts) (a : Tm) (r : Rim) : Rim :=
  k.aways.foldl (shrink a) (k.gaps.foldl (tight look a) r)

theorem narrow_has {look : Tm → Option Rim} (hl : ∀ a, Told (look a) (a.eval F T φ).toInt) {k : Facts} (hk : k.Hold F T φ) {a : Tm} {r : Rim}
    (h : r.Has (a.eval F T φ).toInt) : (narrow look k a r).Has (a.eval F T φ).toInt :=
  fold_has _ _ (fold_has _ _ h fun _ g hg hr => tight_has hl hr (hk.gaps g hg)) fun _ p hp hr => shrink_has hr (hk.aways p hp)

def apart (k : Facts) (n : Int) (a b : Tm) : Bool := k.gaps.any fun g => g.low.same a && g.high.same b && decide (n ≤ g.step)

theorem apart_le {k : Facts} (hk : k.Hold F T φ) {n : Int} {a b : Tm} (h : apart k n a b = true) :
    (a.eval F T φ).toInt + n ≤ (b.eval F T φ).toInt := by
  obtain ⟨g, h1, h2⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  have := hk.gaps g h1
  simp only [Gap.Holds, Tm.same_eq h2.1.1, Tm.same_eq h2.1.2] at this
  omega

def room (t : IT) (o : Arith) (above : Bool) (a b : Rim) : Bool :=
  match o with
  | .add => t.fits (a.1 + b.1) && t.fits (a.2 + b.2)
  | .sub => t.fits (if above then max 0 (a.1 - b.2) else a.1 - b.2) && t.fits (a.2 - b.1)
  | .mul => decide (0 ≤ a.1) && decide (0 ≤ b.1) && t.fits 0 && t.fits (a.2 * b.2)
  | .div | .rem => decide (0 ≤ a.1) && decide (1 ≤ b.1) && t.fits 0 && t.fits a.2
  | .shl | .shr => decide (0 ≤ b.1) && decide (b.2 < t.bits)
  | .neg => t.fits (-a.1) && t.fits (-a.2)

theorem keep_fit {t : IT} {z : Int} (h : t.fits z = true) : t.keep z = .ok z := by unfold IT.keep; rw [ite_eq_left h]

theorem amount_some {t : IT} {z : Int} (h : 0 ≤ z ∧ z < t.bits) : t.amount z = some z.toNat := by unfold IT.amount; rw [ite_eq_left h]

theorem room_runs {t : IT} {o : Arith} {above : Bool} {a b : Rim} {x y : Int} (h : room t o above a b = true) (ha : a.Has x) (hb : b.Has y)
    (hab : above = true → y ≤ x) : ∃ z, o.run t x y = .ok z := by
  obtain ⟨a1, a2⟩ := ha
  obtain ⟨b1, b2⟩ := hb
  cases o <;> simp only [room, Bool.and_eq_true, decide_eq_true_eq, fits_def] at h
  · exact ⟨_, keep_fit (fits_def.mpr (by omega))⟩
  · refine ⟨_, keep_fit (fits_def.mpr ⟨?_, by omega⟩)⟩
    cases above with
    | false => simp only [Bool.false_eq_true, ite_false] at h; omega
    | true => have := hab rfl; simp only [ite_true] at h; omega
  · have p : 0 ≤ x * y ∧ x * y ≤ a.2 * b.2 :=
      ⟨Int.mul_nonneg (by omega) (by omega), Int.mul_le_mul a2 b2 (by omega) (by omega)⟩
    exact ⟨_, keep_fit (fits_def.mpr ⟨Int.le_trans h.1.2.1 p.1, Int.le_trans p.2 h.2.2⟩)⟩
  · have ne : ¬ y = 0 := by omega
    simp only [Arith.run, ite_eq_right ne]
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]
    have q0 := Int.ediv_nonneg (a := x) (b := y) (by omega) (by omega)
    have q1 := Int.ediv_le_self (a := x) y (by omega)
    exact ⟨_, keep_fit (fits_def.mpr ⟨Int.le_trans h.1.2.1 q0, by omega⟩)⟩
  · have ne : ¬ y = 0 := by omega
    have q0 := Int.ediv_nonneg (a := x) (b := y) (by omega) (by omega)
    have q1 := Int.ediv_le_self (a := x) y (by omega)
    have f : t.fits (x.tdiv y) = true := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]
      exact fits_def.mpr ⟨Int.le_trans h.1.2.1 q0, by omega⟩
    simp only [Arith.run, ite_eq_right ne, ite_eq_left f]
    exact ⟨_, rfl⟩
  · exact ⟨_, keep_fit (fits_def.mpr (by omega))⟩
  · simp only [Arith.run, amount_some (t := t) (z := y) (by omega)]; exact ⟨_, rfl⟩
  · simp only [Arith.run, amount_some (t := t) (z := y) (by omega)]; exact ⟨_, rfl⟩

def rim (T : Types) (tab : Tab) (own : Nat → Option IT) (k : Facts) (a : Tm) (ty : Option Ty) : Option Rim :=
  (both (hull T tab own 4 a) ((num T ty).map fun q => .of ⟨q.1, q.2.bits⟩)).map (narrow (hull T tab own 2) k a)

theorem rim_has (h : Fit F T tab φ) (ho : Vouched φ own) {k : Facts} (hk : k.Hold F T φ) {a : Tm} {ty : Option Ty}
    (ht : ∀ t, ty = some t → T.types.ok t (a.eval F T φ)) : Told (rim T.types tab own k a ty) (a.eval F T φ).toInt := by
  intro r hr
  obtain ⟨q, h1, rfl⟩ := Option.map_eq_some_iff.mp hr
  refine narrow_has (hull_spec h ho 2) hk (both_told (hull_spec h ho 4 a) ?_ q h1)
  intro r hr
  obtain ⟨⟨s, w⟩, h2, rfl⟩ := Option.map_eq_some_iff.mp hr
  obtain ⟨u, rfl, hu⟩ := num_key h2
  obtain ⟨z, hz, hf⟩ := ok_int (ht u rfl) hu
  rw [hz]
  exact of_has.mpr hf

def fitting (T : Types) (tab : Tab) (own : Nat → Option IT) (k : Facts) (op : Op) (ty : Option Ty) (tys : List (Option Ty)) (as : List Tm) : Bool :=
  match op, as with
  | .arith o, [a, b] => match num T ty, rim T tab own k a (tys.getD 0 none), rim T tab own k b (tys.getD 1 none) with
    | some (s, w), some p, some q => T.plain (.arith o) ty tys && room ⟨s, w.bits⟩ o (apart k 0 b a) p q
    | _, _, _ => false
  | .checkBounds, [a, b] => apart k 1 a b || match rim T tab own k a (tys.getD 0 none), rim T tab own k b (tys.getD 1 none) with
    | some p, some q => decide (p.2 < q.1)
    | _, _ => false
  | _, _ => false

theorem typed_at {tys : List (Option Ty)} {vs : List Val} (h : Typed T tys vs) {n : Nat} {v : Val} (hv : vs[n]? = some v) :
    ∀ t, tys.getD n none = some t → T.types.ok t v := by
  intro t ht
  refine h n t v ?_ hv
  rw [List.getD_eq_getElem?_getD] at ht
  cases e : tys[n]? with
  | none => rw [e] at ht; cases ht
  | some x => rw [e] at ht; exact congrArg some ht

theorem fitting_spec (h : Fit F T tab φ) (ho : Vouched φ own) {k : Facts} (hk : k.Hold F T φ) {op : Op} {ty : Option Ty}
    {tys : List (Option Ty)} {as : List Tm} (ht : Typed T tys (Tm.evals F T φ as)) (hs : fitting T.types tab own k op ty tys as = true) :
    ∃ v, got F T op ty tys (Tm.evals F T φ as) = .val v := by
  unfold fitting at hs
  split at hs
  · rename_i o a b
    split at hs
    · rename_i s w p q hn h1 h2
      rw [Bool.and_eq_true] at hs
      have ha := rim_has h ho hk (typed_at ht (n := 0) (v := a.eval F T φ) rfl) p h1
      have hb := rim_has h ho hk (typed_at ht (n := 1) (v := b.eval F T φ) rfl) q h2
      obtain ⟨z, hz⟩ := room_runs hs.2 ha hb fun e => by have := apart_le hk e; omega
      obtain ⟨u, rfl, hu⟩ := num_key hn
      refine ⟨some (.int z), ?_⟩
      rw [got_plain hs.1 rfl]
      simp only [runScalar, Option.getD_some, hu, Key.it, Tm.evals, List.getD_cons_zero, List.getD_cons_succ, hz, Key.val]
    · cases hs
  · rename_i a b
    have key : (a.eval F T φ).toInt < (b.eval F T φ).toInt := by
      rw [Bool.or_eq_true] at hs
      rcases hs with hs | hs
      · have := apart_le hk hs; omega
      · split at hs
        · rename_i p q h1 h2
          have ha := rim_has h ho hk (typed_at ht (n := 0) (v := a.eval F T φ) rfl) p h1
          have hb := rim_has h ho hk (typed_at ht (n := 1) (v := b.eval F T φ) rfl) q h2
          have := of_decide_eq_true hs
          exact Int.lt_of_le_of_lt ha.2 (Int.lt_of_lt_of_le this hb.1)
        · cases hs
    exact ⟨none, by simp only [Tm.evals]; rw [got_check, ite_eq_left key]⟩
  · cases hs

end Ir.Arms.Bound

namespace Ir.Arms

open Tab Bound

def many : Nat := 256

def sureBound : Sure where
  run T tab own op ty tys as :=
    fitting T.types tab own {} op ty tys as ||
      decide (tab.truth.size + tab.passed.size ≤ many) && fitting T.types tab own ⟨gaps T.types tab, aways T.types tab⟩ op ty tys as
  sound h ho _ ht hs := by
    rw [Bool.or_eq_true, Bool.and_eq_true] at hs
    rcases hs with hs | ⟨_, hs⟩
    · exact fitting_spec h ho ⟨fun _ e => absurd e List.not_mem_nil, fun _ e => absurd e List.not_mem_nil⟩ ht hs
    · exact fitting_spec h ho ⟨fun _ e => gaps_hold h e, fun _ e => aways_hold h e⟩ ht hs

def allSures : List Sure := sures ++ [sureBound]

end Ir.Arms
