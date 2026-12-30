import A64Safe.NeedEnd

set_option autoImplicit false
set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false

namespace A64Safe.Need

open A64 A64Run A64Safe

def Part.wide (p : Part) : Option Tm → Part
  | none => p
  | some t => { p with rd := t, wr := t, off := .lit 0, back := .lit 0 }

def wideAll : List Part → List (Option Tm) → List Part
  | [], _ => []
  | p :: t, [] => p :: t
  | p :: t, s :: u => p.wide s :: wideAll t u

def Contract.wide (c : Contract) (sg : List (Option Tm)) : Contract := { c with parts := wideAll c.parts sg }

def Fits (x : Ctx) : List Part → List (Option Tm) → Prop
  | p :: t, some s :: u => (p.back.val x = 0 ∧ p.off.val x + p.rd.val x ≤ s.val x ∧ p.off.val x + p.wr.val x ≤ s.val x) ∧ Fits x t u
  | _ :: t, none :: u => Fits x t u
  | _, _ => True

theorem wideAll_length (l : List Part) (sg : List (Option Tm)) : (wideAll l sg).length = l.length := by
  induction l generalizing sg with
  | nil => rfl
  | cons p t ih =>
    cases sg with
    | nil => rfl
    | cons s u =>
      show (wideAll t u).length + 1 = t.length + 1
      rw [ih]

theorem wide_start (c : Ctx) (p : Part) (t : Tm) (b : BitVec 64) : (p.wide (some t)).start c b = b := rfl

structure In1 (x : Ctx) (p q : Part) (b : BitVec 64) : Prop where
  low : (q.start x b).toNat ≤ (p.start x b).toNat
  rd : (p.start x b).toNat + p.rd.val x ≤ (q.start x b).toNat + q.rd.val x
  wr : (p.start x b).toNat + p.wr.val x ≤ (q.start x b).toNat + q.wr.val x
  len : p.rd.val x ≤ q.rd.val x
  len' : p.wr.val x ≤ q.wr.val x

theorem in_same (x : Ctx) (p : Part) (b : BitVec 64) : In1 x p p b :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem in_wide {x : Ctx} {p : Part} {t : Tm} {b : BitVec 64}
    (hf : p.back.val x = 0 ∧ p.off.val x + p.rd.val x ≤ t.val x ∧ p.off.val x + p.wr.val x ≤ t.val x) (hr : b.toNat + t.val x < 2 ^ 64) :
    In1 x p (p.wide (some t)) b := by
  obtain ⟨h1, h2, h3⟩ := hf
  have hs : (p.start x b).toNat = b.toNat + p.off.val x := by
    rw [start_val, h1]
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have e1 : ((p.wide (some t)).start x b) = b := rfl
  have e2 : (p.wide (some t)).rd.val x = t.val x := rfl
  have e3 : (p.wide (some t)).wr.val x = t.val x := rfl
  constructor <;> (try rw [e1]) <;> (try rw [e2]) <;> (try rw [e3]) <;> omega

theorem in_all {x : Ctx} {L : List Part} (l : List Part) (sg : List (Option Tm)) (bs : List (BitVec 64)) (zs : List Nat)
    (hf : Fits x l sg) (h : partsHold x L (wideAll l sg) bs zs) (k : Nat) :
    In1 x (nthP l k) (nthP (wideAll l sg) k) (nthB bs k) := by
  induction l generalizing sg bs zs k with
  | nil => exact in_same x _ _
  | cons p t ih =>
    cases sg with
    | nil => exact in_same x _ _
    | cons s u =>
      have hb : ∀ k, nthB bs (k + 1) = nthB bs.tail k := fun k => by cases bs <;> simp [nthB]
      cases s with
      | none =>
        cases k with
        | zero => exact in_same x _ _
        | succ k => rw [hb]; exact ih u bs.tail zs.tail hf h.2 k
      | some s =>
        cases k with
        | zero => exact in_wide hf.1 h.1.2.1.1
        | succ k => rw [hb]; exact ih u bs.tail zs.tail hf.2 h.2 k

theorem covers_in {M : Mem} {a b : BitVec 64} {n m : Nat} (h : Covers [(b, m)] M) (h1 : b.toNat ≤ a.toNat) (h2 : a.toNat + n ≤ b.toNat + m)
    (h3 : b.toNat + m < 2 ^ 64) : Covers [(a, n)] M := by
  intro p hp y hy
  cases List.mem_singleton.mp hp
  refine h _ (List.mem_singleton.mpr rfl) y ?_
  show (y - b).toNat < m
  have : (y - a).toNat < n := hy
  bv_omega

theorem parts_of {x : Ctx} {L W : List Part} (hL : ∀ k, (nthP L k).rd.val x ≤ (nthP W k).rd.val x) (l : List Part) (sg : List (Option Tm))
    (bs : List (BitVec 64)) (zs : List Nat) (hf : Fits x l sg) (h : partsHold x W (wideAll l sg) bs zs) : partsHold x L l bs zs := by
  have hbase : ∀ (b : Base) (v : BitVec 64), b.is x W v → b.is x L v := by
    intro b v h
    cases b with
    | arg i => exact h
    | glob i => exact h
    | «at» p off => exact fun hr => h (Nat.le_trans hr (hL p))
  induction l generalizing sg bs zs with
  | nil => exact True.intro
  | cons p t ih =>
    cases sg with
    | nil =>
      refine ⟨⟨hbase _ _ h.1.1, h.1.2⟩, ?_⟩
      exact ih [] bs.tail zs.tail (by cases t <;> exact True.intro) (by cases t <;> exact h.2)
    | cons s u =>
      cases s with
      | none => exact ⟨⟨hbase _ _ h.1.1, h.1.2⟩, ih u bs.tail zs.tail hf h.2⟩
      | some s =>
        have hi := in_wide hf.1 h.1.2.1.1
        have hr : (nthB bs 0).toNat + s.val x < 2 ^ 64 := h.1.2.1.1
        have e1 : ((p.wide (some s)).start x (nthB bs 0)) = nthB bs 0 := rfl
        have hrd : (p.start x (nthB bs 0)).toNat + p.rd.val x ≤ (nthB bs 0).toNat + s.val x := hi.rd
        have hwr : (p.start x (nthB bs 0)).toNat + p.wr.val x ≤ (nthB bs 0).toNat + s.val x := hi.wr
        have hlow : (nthB bs 0).toNat ≤ (p.start x (nthB bs 0)).toNat := hi.low
        refine ⟨⟨hbase _ _ h.1.1, ⟨by omega, by omega⟩, ?_, ?_⟩, ih u bs.tail zs.tail hf.2 h.2⟩
        · have he := h.1.2.2.1
          unfold Part.ends at he ⊢
          cases hz : p.zero with
          | none => exact True.intro
          | some mw =>
            have hz' : (p.wide (some s)).zero = some mw := hz
            rw [hz'] at he
            exact fun hq => he (Nat.le_trans hq hi.len)
        · exact ⟨covers_in h.1.2.2.2.1 hlow hrd hr, covers_in h.1.2.2.2.1 hlow hwr hr⟩

theorem apart_of {x : Ctx} {L W : List Part} (h : ∀ k, In1 x (nthP L k) (nthP W k) (nthB x.ps k)) (l : List (Nat × Nat))
    (ha : apartHold x W l) : apartHold x L l := by
  induction l with
  | nil => exact True.intro
  | cons p t ih =>
    obtain ⟨i, j⟩ := p
    refine ⟨?_, ih ha.2⟩
    have hi := h i
    have hj := h j
    rcases ha.1 with q | q
    · exact Or.inl (Nat.le_trans hi.wr (Nat.le_trans q hj.low))
    · exact Or.inr (Nat.le_trans hj.rd (Nat.le_trans q hi.low))

theorem real_of {x : Ctx} (l : List Part) (sg : List (Option Tm)) (bs : List (BitVec 64)) (hf : Fits x l sg) (h : realHold x (wideAll l sg) bs) :
    realHold x l bs := by
  induction l generalizing sg bs with
  | nil => exact True.intro
  | cons p t ih =>
    cases sg with
    | nil => exact h
    | cons s u =>
      cases s with
      | none => exact ⟨h.1, ih u bs.tail hf h.2⟩
      | some s =>
        refine ⟨?_, ih u bs.tail hf.2 h.2⟩
        have h1 : (p.wide (some s)).real x (nthB bs 0) := h.1
        have h2 := hf.1.2.1
        have h3 := hf.1.2.2
        have hw : 0 < p.rd.val x ∨ 0 < p.wr.val x → 0 < (p.wide (some s)).rd.val x ∨ 0 < (p.wide (some s)).wr.val x := fun hr => by
          refine Or.inl ?_
          show 0 < s.val x
          omega
        have e : (p.wide (some s)).base = p.base := rfl
        unfold Part.real at h1 ⊢
        rw [e] at h1
        cases hb : p.base with
        | glob g => exact True.intro
        | arg i => rw [hb] at h1; exact fun hr => h1 (hw hr)
        | «at» q off => rw [hb] at h1; exact fun hr => h1 (hw hr)

theorem holds_of_wide {c : Contract} {sg : List (Option Tm)} {x : Ctx} (hf : Fits x c.parts sg) (h : (c.wide sg).HoldsAt x) : c.HoldsAt x := by
  have hi := in_all c.parts sg x.ps x.zs hf h.1
  exact ⟨parts_of (fun k => (hi k).len) c.parts sg x.ps x.zs hf h.1, apart_of hi _ h.2.1, h.2.2.1, real_of c.parts sg x.ps hf h.2.2.2⟩

end A64Safe.Need
