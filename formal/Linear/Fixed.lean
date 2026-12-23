import Linear.Row

open Checked Model

namespace Linear

abbrev FixedLin := List (W128 × Node)

structure FixedRow where
  terms : FixedLin
  bound : W128
deriving DecidableEq, Repr

def FixedLin.exact (ts : FixedLin) : Lin := ts.map (fun t => (t.1.toInt, t.2))

def FixedRow.exact (r : FixedRow) : Row := ⟨r.terms.exact, r.bound.toInt⟩

def MAX_FACTOR : Nat := 65536

def scaleFixed (m : Nat) (a : W128) : Option W128 := if m ≤ MAX_FACTOR then (W128.mulU32 a m 0).toOption else none

def addFixed (a b : W128) : Option W128 := (W128.addSub a b false 0).toOption

def subFixed (a b : W128) : Option W128 := (W128.addSub a b true 0).toOption

def scaleTerms (m : Nat) : FixedLin → Option FixedLin
  | [] => some []
  | (c, n) :: rest => do
    let d ← scaleFixed m c
    let ds ← scaleTerms m rest
    some ((d, n) :: ds)

def negTerms : FixedLin → Option FixedLin
  | [] => some []
  | (c, n) :: rest => do
    let d ← subFixed W128.zero c
    let ds ← negTerms rest
    some ((d, n) :: ds)

def addTermFixed (t : W128 × Node) : FixedLin → Option FixedLin
  | [] => some (if t.1 = W128.zero then [] else [t])
  | s :: rest =>
    if s.2 = t.2 then do
      let c ← addFixed s.1 t.1
      some (if c = W128.zero then rest else (c, s.2) :: rest)
    else (addTermFixed t rest).map (s :: ·)

def addAllFixed : FixedLin → FixedLin → Option FixedLin
  | [], sum => some sum
  | t :: ts, sum => do
    let next ← addTermFixed t sum
    if next.length ≤ WIDTH then addAllFixed ts next else none

def addUsesFixed (facts : List FixedRow) : List Use → FixedRow → Option FixedRow
  | [], sum => some sum
  | u :: us, sum => do
    let fact ← facts[u.fact]?
    let part ← scaleTerms u.mul fact.terms
    let bound ← scaleFixed u.mul fact.bound
    let terms ← addAllFixed part sum.terms
    let total ← addFixed sum.bound bound
    addUsesFixed facts us ⟨terms, total⟩

def proveFixed (facts : List FixedRow) (uses : List Use) (goal : FixedRow) : Bool :=
  (do
    let sum ← addUsesFixed facts uses ⟨[], W128.zero⟩
    let want ← addAllFixed goal.terms []
    let factor := factorOf sum.terms.exact want.exact
    let d := factor.toNat
    let part ← scaleTerms d want
    let back ← negTerms part
    let left ← addAllFixed back sum.terms
    let bound ← scaleFixed d goal.bound
    let slack ← addFixed bound ⟨0, UInt64.ofNat d⟩
    let limit ← subFixed slack W128.one
    some (decide (0 ≤ factor) && decide (left = []) && !W128.lt limit sum.bound)).getD false

theorem scaleFixed_exact {m : Nat} {a r : W128} (h : scaleFixed m a = some r) : r.toInt = m * a.toInt := by
  unfold scaleFixed at h
  split at h
  · rename_i hm
    cases hr : W128.mulU32 a m 0 with
    | error => rw [hr] at h; cases h
    | ok s =>
      rw [hr] at h; cases h
      have := W128.mulU32_ok (by simp only [MAX_FACTOR] at hm; omega) hr
      rw [this, Int.mul_comm]
  · cases h

theorem addFixed_exact {a b r : W128} (h : addFixed a b = some r) : r.toInt = a.toInt + b.toInt := by
  unfold addFixed at h
  cases hr : W128.addSub a b false 0 with
  | error => rw [hr] at h; cases h
  | ok s => rw [hr] at h; cases h; have := W128.addSub_ok hr; simpa using this

theorem subFixed_exact {a b r : W128} (h : subFixed a b = some r) : r.toInt = a.toInt - b.toInt := by
  unfold subFixed at h
  cases hr : W128.addSub a b true 0 with
  | error => rw [hr] at h; cases h
  | ok s => rw [hr] at h; cases h; have := W128.addSub_ok hr; simpa using this

theorem scaleTerms_exact {m : Nat} {ts out : FixedLin} (h : scaleTerms m ts = some out) :
    out.exact = ts.exact.times m := by
  induction ts generalizing out with
  | nil => cases h; rfl
  | cons t ts ih =>
    obtain ⟨c, n⟩ := t
    simp only [scaleTerms, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨d, hd, ds, hds, rfl⟩ := h
    have := ih hds
    simp only [FixedLin.exact, Lin.times, List.map_cons, scaleFixed_exact hd] at *
    rw [this]

theorem negTerms_exact {ts out : FixedLin} (h : negTerms ts = some out) : out.exact = ts.exact.times (-1) := by
  induction ts generalizing out with
  | nil => cases h; rfl
  | cons t ts ih =>
    obtain ⟨c, n⟩ := t
    simp only [negTerms, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨d, hd, ds, hds, rfl⟩ := h
    have := ih hds
    have e := subFixed_exact hd
    rw [W128.zero_toInt] at e
    simp only [FixedLin.exact, Lin.times, List.map_cons] at *
    rw [this, e]
    simp

theorem zero_iff (a : W128) : a = W128.zero ↔ a.toInt = 0 :=
  ⟨fun h => by rw [h, W128.zero_toInt], fun h => W128.eq_of_toInt (by rw [h, W128.zero_toInt])⟩

theorem addTermFixed_exact {t : W128 × Node} {sum out : FixedLin} (h : addTermFixed t sum = some out) :
    addTerm (t.1.toInt, t.2) sum.exact = out.exact := by
  induction sum generalizing out with
  | nil =>
    simp only [addTermFixed, Option.some.injEq] at h
    subst h
    simp only [FixedLin.exact, List.map_nil, addTerm, zero_iff]
    split <;> simp
  | cons s rest ih =>
    unfold addTermFixed at h
    simp only [FixedLin.exact, List.map_cons, addTerm] at *
    split at h
    · rename_i hs
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨c, hc, rfl⟩ := h
      have e := addFixed_exact hc
      rw [ite_eq_left hs, ← e]
      simp only [zero_iff]
      split <;> simp
    · rename_i hs
      obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [ite_eq_right hs, ih ho]
      simp

theorem addAllFixed_exact {ts sum out : FixedLin} (h : addAllFixed ts sum = some out) :
    (addAll ts.exact sum.exact).val = some out.exact := by
  induction ts generalizing sum with
  | nil => cases h; rfl
  | cons t ts ih =>
    simp only [addAllFixed, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨next, hn, h⟩ := h
    split at h
    · rename_i hw
      have e := addTermFixed_exact hn
      have hl : next.exact.length ≤ WIDTH := by simpa [FixedLin.exact] using hw
      have he : FixedLin.exact (t :: ts) = (t.1.toInt, t.2) :: FixedLin.exact ts := rfl
      rw [he]
      unfold addAll
      simp only [e, hl, ↓reduceIte]
      exact ih h
    · cases h

theorem addUsesFixed_exact {facts : List FixedRow} {uses : List Use} {sum out : FixedRow}
    (h : addUsesFixed facts uses sum = some out) :
    (addUses (facts.map FixedRow.exact) uses sum.exact).val = some out.exact := by
  induction uses generalizing sum with
  | nil => cases h; rfl
  | cons u us ih =>
    simp only [addUsesFixed, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨fact, hf, part, hp, bound, hb, terms, ht, total, hs, h⟩ := h
    have e1 := scaleTerms_exact hp
    have e2 := scaleFixed_exact hb
    have e3 := addAllFixed_exact ht
    have e4 := addFixed_exact hs
    have e5 : (scaled u.mul fact.exact).terms = part.exact := by rw [e1]; rfl
    unfold addUses
    simp only [List.getElem?_map, hf, Option.map_some]
    rw [e5]
    simp only [FixedRow.exact] at *
    rw [e3]
    simp only
    have := ih h
    simp only [scaled]
    rw [← e2, ← e4]
    exact this

theorem proveFixed_exact {facts : List FixedRow} {uses : List Use} {goal : FixedRow}
    (h : proveFixed facts uses goal = true) : (prove (facts.map FixedRow.exact) uses goal.exact).val = true := by
  unfold proveFixed at h
  cases hv : (do
    let sum ← addUsesFixed facts uses ⟨[], W128.zero⟩
    let want ← addAllFixed goal.terms []
    let factor := factorOf sum.terms.exact want.exact
    let d := factor.toNat
    let part ← scaleTerms d want
    let back ← negTerms part
    let left ← addAllFixed back sum.terms
    let bound ← scaleFixed d goal.bound
    let slack ← addFixed bound ⟨0, UInt64.ofNat d⟩
    let limit ← subFixed slack W128.one
    some (decide (0 ≤ factor) && decide (left = []) && !W128.lt limit sum.bound) : Option Bool) with
  | none => rw [hv] at h; cases h
  | some b =>
    rw [hv] at h
    simp only [Option.getD_some] at h
    subst h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at hv
    obtain ⟨sum, hsum, want, hwant, part, hpart, back, hback, left, hleft, bound, hbound, slack, hslack, limit, hlimit,
      ⟨hd, hl⟩, hlt⟩ := hv
    have e1 := addUsesFixed_exact hsum
    have e2 := addAllFixed_exact hwant
    have z : (FixedRow.exact ⟨[], W128.zero⟩) = ⟨[], 0⟩ := by simp [FixedRow.exact, FixedLin.exact, W128.zero_toInt]
    rw [z] at e1
    have e3 : back.exact = want.exact.times (-factorOf sum.terms.exact want.exact) := by
      rw [negTerms_exact hback, scaleTerms_exact hpart]
      simp only [Lin.times, List.map_map]
      apply List.map_congr_left
      intro t _
      have : ((factorOf sum.terms.exact want.exact).toNat : Int) = factorOf sum.terms.exact want.exact := Int.toNat_of_nonneg hd
      simp only [Function.comp_apply, this, Prod.mk.injEq, and_true]
      rw [← Int.mul_assoc]; simp
    have e4 := addAllFixed_exact hleft
    rw [e3, hl] at e4
    have hsmall : (factorOf sum.terms.exact want.exact).toNat ≤ MAX_FACTOR := by
      unfold scaleFixed at hbound
      split at hbound
      · assumption
      · cases hbound
    have e5 : (⟨0, UInt64.ofNat (factorOf sum.terms.exact want.exact).toNat⟩ : W128).toInt = factorOf sum.terms.exact want.exact := by
      simp only [MAX_FACTOR] at hsmall
      have h0 : (0 : UInt64).toNat = 0 := rfl
      have h1 : (UInt64.ofNat (factorOf sum.terms.exact want.exact).toNat).toNat = (factorOf sum.terms.exact want.exact).toNat :=
        UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
      unfold W128.toInt W128.toNat
      simp only [h0, h1]
      split <;> omega
    have e6 := scaleFixed_exact hbound
    have e7 := addFixed_exact hslack
    have e8 := subFixed_exact hlimit
    have e9 := (W128.lt_false_iff _ _).mp hlt
    rw [e5, e6] at e7
    rw [Checked.one_toInt, e7] at e8
    have hnat : ((factorOf sum.terms.exact want.exact).toNat : Int) = factorOf sum.terms.exact want.exact := Int.toNat_of_nonneg hd
    rw [hnat] at e8
    unfold prove
    have w0 : FixedLin.exact [] = [] := rfl
    rw [w0] at e2
    simp only [FixedRow.exact] at *
    rw [e1, e2]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨hd, ?_⟩, decide_eq_true (by rw [e8] at e9; omega)⟩
    rw [e4]; rfl

theorem proveFixed_sound {facts : List FixedRow} {uses : List Use} {goal : FixedRow} {ρ : Node → Int}
    (h : proveFixed facts uses goal = true) (hf : ∀ r ∈ facts, r.exact.Holds ρ) : goal.exact.Holds ρ :=
  prove_sound (proveFixed_exact h) (fun r hr => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    exact hf s hs)

end Linear
