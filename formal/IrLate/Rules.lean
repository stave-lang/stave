import IrElide.Lift
set_option autoImplicit false

namespace Ir.Late

open Elide Checked

def loosen : Arith → Option Total
  | .add => some .addWrap | .sub => some .subWrap | .mul => some .mulWrap | .shl => some .shlWrap | _ => none

structure Span where
  xhi : Option W128 := none
  xlo : Option W128 := none
  yhi : Option W128 := none
  ylo : Option W128 := none
  low : Option W128 := none
  top : Option W128 := none
deriving Repr, DecidableEq

def row (ak ai bk bi : Nat) (w : W128) : SumRow := ⟨ak, ai, bk, bi, w, NONE, 0⟩

def Span.rows (s : Span) : List SumRow :=
  (s.xhi.map (row TM_PARAM 0 TM_ZERO 0)).toList ++ (s.xlo.map (row TM_ZERO 0 TM_PARAM 0)).toList ++
    (s.yhi.map (row TM_PARAM 1 TM_ZERO 0)).toList ++ (s.ylo.map (row TM_ZERO 0 TM_PARAM 1)).toList ++
    (s.low.map (row TM_PARAM 1 TM_PARAM 0)).toList ++ (s.top.map (row TM_PARAM 0 TM_PARAM 1)).toList

def upto (o : Option W128) (z : Int) : Int := match o with | some w => w.toInt | none => z
def from_ (o : Option W128) (z : Int) : Int := match o with | some w => -w.toInt | none => z

def Span.enough (s : Span) (t : IT) : Arith → Bool
  | .add => t.fits (from_ s.xlo t.lo + from_ s.ylo t.lo) && t.fits (upto s.xhi t.hi + upto s.yhi t.hi)
  | .sub => t.fits (from_ s.low (from_ s.xlo t.lo - upto s.yhi t.hi)) && t.fits (upto s.top (upto s.xhi t.hi - from_ s.ylo t.lo))
  | .mul => t.fits (from_ s.xlo t.lo * from_ s.ylo t.lo) && t.fits (from_ s.xlo t.lo * upto s.yhi t.hi) &&
      t.fits (upto s.xhi t.hi * from_ s.ylo t.lo) && t.fits (upto s.xhi t.hi * upto s.yhi t.hi)
  | .shl => s.ylo.isSome && s.yhi.isSome && decide (0 ≤ from_ s.ylo 0) && decide (upto s.yhi 0 < t.bits)
  | _ => false

structure Within (s : Span) (a b : Int) : Prop where
  xhi : ∀ w, s.xhi = some w → a ≤ w.toInt
  xlo : ∀ w, s.xlo = some w → -a ≤ w.toInt
  yhi : ∀ w, s.yhi = some w → b ≤ w.toInt
  ylo : ∀ w, s.ylo = some w → -b ≤ w.toInt
  low : ∀ w, s.low = some w → b - a ≤ w.toInt
  top : ∀ w, s.top = some w → a - b ≤ w.toInt

theorem within_of {s : Span} {a b : Int} (h : Met s.rows [.int a, .int b]) : Within s a b := by
  have key : ∀ r ∈ s.rows, Calls.RowOn [.int a, .int b] r := h
  refine ⟨fun w e => ?_, fun w e => ?_, fun w e => ?_, fun w e => ?_, fun w e => ?_, fun w e => ?_⟩
  · simpa [Calls.RowOn, Calls.termOn, row, TM_PARAM, TM_ZERO, TM_LENPARAM] using key (row TM_PARAM 0 TM_ZERO 0 w) (by simp [Span.rows, e])
  · simpa [Calls.RowOn, Calls.termOn, row, TM_PARAM, TM_ZERO, TM_LENPARAM] using key (row TM_ZERO 0 TM_PARAM 0 w) (by simp [Span.rows, e])
  · simpa [Calls.RowOn, Calls.termOn, row, TM_PARAM, TM_ZERO, TM_LENPARAM] using key (row TM_PARAM 1 TM_ZERO 0 w) (by simp [Span.rows, e])
  · simpa [Calls.RowOn, Calls.termOn, row, TM_PARAM, TM_ZERO, TM_LENPARAM] using key (row TM_ZERO 0 TM_PARAM 1 w) (by simp [Span.rows, e])
  · simpa [Calls.RowOn, Calls.termOn, row, TM_PARAM, TM_ZERO, TM_LENPARAM] using key (row TM_PARAM 1 TM_PARAM 0 w) (by simp [Span.rows, e])
  · simpa [Calls.RowOn, Calls.termOn, row, TM_PARAM, TM_ZERO, TM_LENPARAM] using key (row TM_PARAM 0 TM_PARAM 1 w) (by simp [Span.rows, e])

theorem le_upto {o : Option W128} {a z : Int} (h : ∀ w, o = some w → a ≤ w.toInt) (k : a ≤ z) : a ≤ upto o z := by
  cases o with | none => exact k | some w => exact h w rfl

theorem from_le {o : Option W128} {a z : Int} (h : ∀ w, o = some w → -a ≤ w.toInt) (k : z ≤ a) : from_ o z ≤ a := by
  cases o with | none => exact k | some w => have := h w rfl; show -w.toInt ≤ a; omega

theorem fits_iff {t : IT} {z : Int} : t.fits z = true ↔ t.lo ≤ z ∧ z ≤ t.hi := by simp [IT.fits]

theorem line {l u a c lo hi : Int} (h1 : l ≤ a) (h2 : a ≤ u) (k1 : lo ≤ l * c ∧ l * c ≤ hi) (k2 : lo ≤ u * c ∧ u * c ≤ hi) :
    lo ≤ a * c ∧ a * c ≤ hi := by
  rcases Int.le_total 0 c with h | h
  · have := Int.mul_le_mul_of_nonneg_right h1 h
    have := Int.mul_le_mul_of_nonneg_right h2 h
    omega
  · have := Int.mul_le_mul_of_nonpos_right h1 h
    have := Int.mul_le_mul_of_nonpos_right h2 h
    omega

theorem add_ok {s : Span} {t : IT} {a b : Int} (fa : t.lo ≤ a ∧ a ≤ t.hi) (fb : t.lo ≤ b ∧ b ≤ t.hi) (k : Within s a b)
    (h : s.enough t .add = true) : t.fits (a + b) = true := by
  simp only [Span.enough, Bool.and_eq_true, fits_iff] at h
  have h1 := from_le k.xlo fa.1
  have h2 := from_le k.ylo fb.1
  have h3 := le_upto k.xhi fa.2
  have h4 := le_upto k.yhi fb.2
  exact fits_iff.mpr ⟨Int.le_trans h.1.1 (Int.add_le_add h1 h2), Int.le_trans (Int.add_le_add h3 h4) h.2.2⟩

theorem sub_ok {s : Span} {t : IT} {a b : Int} (fa : t.lo ≤ a ∧ a ≤ t.hi) (fb : t.lo ≤ b ∧ b ≤ t.hi) (k : Within s a b)
    (h : s.enough t .sub = true) : t.fits (a - b) = true := by
  simp only [Span.enough, Bool.and_eq_true, fits_iff] at h
  have h1 := from_le k.xlo fa.1
  have h2 := from_le k.ylo fb.1
  have h3 := le_upto k.xhi fa.2
  have h4 := le_upto k.yhi fb.2
  have h5 : from_ s.low (from_ s.xlo t.lo - upto s.yhi t.hi) ≤ a - b :=
    from_le (fun w e => by rw [Int.neg_sub]; exact k.low w e) (Int.sub_le_sub h1 h4)
  have h6 : a - b ≤ upto s.top (upto s.xhi t.hi - from_ s.ylo t.lo) := le_upto k.top (Int.sub_le_sub h3 h2)
  exact fits_iff.mpr ⟨Int.le_trans h.1.1 h5, Int.le_trans h6 h.2.2⟩

theorem mul_ok {s : Span} {t : IT} {a b : Int} (fa : t.lo ≤ a ∧ a ≤ t.hi) (fb : t.lo ≤ b ∧ b ≤ t.hi) (k : Within s a b)
    (h : s.enough t .mul = true) : t.fits (a * b) = true := by
  simp only [Span.enough, Bool.and_eq_true, fits_iff] at h
  have h1 := from_le k.xlo fa.1
  have h2 := from_le k.ylo fb.1
  have h3 := le_upto k.xhi fa.2
  have h4 := le_upto k.yhi fb.2
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := h
  have m1 := line h1 h3 c1 c3
  have m2 := line h1 h3 c2 c4
  rw [Int.mul_comm a] at m1 m2
  have m := line h2 h4 m1 m2
  rw [Int.mul_comm b] at m
  exact fits_iff.mpr m

theorem shl_ok {s : Span} {g : Bool} {w : IntW} {a b : Int} (k : Within s a b) (h : s.enough ⟨g, w.bits⟩ .shl = true) :
    Arith.run ⟨g, w.bits⟩ .shl a b = .ok (Total.int ⟨g, w.bits⟩ .shlWrap a b) := by
  simp only [Span.enough, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at h
  obtain ⟨⟨⟨⟨l, hl⟩, ⟨u, hu⟩⟩, h1⟩, h2⟩ := h
  have k1 := k.ylo l hl
  have k2 := k.yhi u hu
  rw [hl] at h1
  rw [hu] at h2
  have h1 : 0 ≤ -l.toInt := h1
  have h2 : u.toInt < (w.bits : Int) := h2
  have low : 0 ≤ b := by omega
  have high : b < (w.bits : Int) := Int.lt_of_le_of_lt k2 h2
  have am : (IT.mk g w.bits).amount b = some b.toNat := ite_eq_left ⟨low, high⟩
  have mk : (IT.mk g w.bits).masked b = b.toNat := congrArg Int.toNat (Int.emod_eq_of_lt low high)
  show (match (IT.mk g w.bits).amount b with
    | some k => Res.ok ((IT.mk g w.bits).wrap (a * 2 ^ k))
    | none => Res.trap .overflow) = Res.ok ((IT.mk g w.bits).wrap (a * 2 ^ (IT.mk g w.bits).masked b))
  rw [am, mk]

theorem kept {t : IT} {z : Int} (h : t.fits z = true) : t.keep z = .ok z := by unfold IT.keep; rw [h]; rfl

theorem enough_ok {s : Span} {g : Bool} {w : IntW} {o : Arith} {t : Total} {a b : Int} (hl : loosen o = some t)
    (fa : o ≠ .shl → (IT.mk g w.bits).fits a = true) (fb : o ≠ .shl → (IT.mk g w.bits).fits b = true) (k : Within s a b)
    (h : s.enough ⟨g, w.bits⟩ o = true) : o.run ⟨g, w.bits⟩ a b = .ok (t.int ⟨g, w.bits⟩ a b) := by
  cases o with
  | add =>
    cases hl
    have ok := add_ok (fits_iff.mp (fa nofun)) (fits_iff.mp (fb nofun)) k h
    exact (kept ok).trans (congrArg Res.ok (wrap_fit ok).symm)
  | sub =>
    cases hl
    have ok := sub_ok (fits_iff.mp (fa nofun)) (fits_iff.mp (fb nofun)) k h
    exact (kept ok).trans (congrArg Res.ok (wrap_fit ok).symm)
  | mul =>
    cases hl
    have ok := mul_ok (fits_iff.mp (fa nofun)) (fits_iff.mp (fb nofun)) k h
    exact (kept ok).trans (congrArg Res.ok (wrap_fit ok).symm)
  | shl => cases hl; exact shl_ok k h
  | _ => cases hl

theorem act_loose {B : Elide.Tab} {F : Fixed} {m : Mem} {fill : Raw} {o : Arith} {t : Total} {ty : Option Ty} {tys : List (Option Ty)} {as : List Ir.Val}
    {g : Bool} {w : IntW} (hl : loosen o = some t) (hc : B.calm tys = true) (hk : B.B.types.key (ty.getD 0) = .int g w)
    (h : o.run ⟨g, w.bits⟩ (as.getD 0 (.int 0)).toInt (as.getD 1 (.int 0)).toInt =
      .ok (t.int ⟨g, w.bits⟩ (as.getD 0 (.int 0)).toInt (as.getD 1 (.int 0)).toInt)) :
    act F B.B m fill (.arith o) ty tys as = act F B.B m fill (.total t) ty tys as ∧ ∃ v, act F B.B m fill (.arith o) ty tys as = .val v m := by
  have hp := calm_keys hc
  have e : act F B.B m fill (.arith o) ty tys as = .val (some ((Key.int g w).val (t.int ⟨g, w.bits⟩ (as.getD 0 (.int 0)).toInt
      (as.getD 1 (.int 0)).toInt))) m := by
    rw [act_arith (param_calm rfl (by simp) (by simp) (by rw [hk]; rfl) hp), hk]
    simp only [Key.it, h]
  refine ⟨e.trans ?_, _, e⟩
  rw [act_total (param_calm rfl (by simp) (by simp) (by rw [hk]; rfl) hp)]
  cases o <;> simp only [loosen, reduceCtorEq, Option.some.injEq] at hl <;> subst hl <;> simp only [Total.run, hk, Key.it]

def exactly (z : Int) : Option W128 := if (words z).toInt = z then some (words z) else none

def Span.fill (s : Span) (a b : Option (Int × Int)) : Span :=
  { s with
    xhi := s.xhi.or (a.bind fun a => exactly a.2)
    xlo := s.xlo.or (a.bind fun a => exactly (-a.1))
    yhi := s.yhi.or (b.bind fun b => exactly b.2)
    ylo := s.ylo.or (b.bind fun b => exactly (-b.1)) }

theorem filled {o : Option W128} {c : Option (Int × Int)} {pick : Int × Int → Int} {z : Int} {w : W128} (h : o.or (c.bind fun c => exactly (pick c)) = some w)
    (h1 : ∀ w, o = some w → z ≤ w.toInt) (h2 : ∀ p, c = some p → z ≤ pick p) : z ≤ w.toInt := by
  rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
  · exact h1 w h
  · obtain ⟨p, e, h⟩ := Option.bind_eq_some_iff.mp h
    unfold exactly at h
    split at h
    · rename_i k; cases h; rw [k]; exact h2 p e
    · cases h

theorem Within.fill {s : Span} {a b : Int} (h : Within s a b) {x y : Option (Int × Int)} (hx : ∀ p, x = some p → p.1 ≤ a ∧ a ≤ p.2)
    (hy : ∀ p, y = some p → p.1 ≤ b ∧ b ≤ p.2) : Within (s.fill x y) a b where
  xhi _ e := filled (pick := fun p => p.2) e h.xhi fun p k => (hx p k).2
  xlo _ e := filled (pick := fun p => -p.1) e h.xlo fun p k => Int.neg_le_neg (hx p k).1
  yhi _ e := filled (pick := fun p => p.2) e h.yhi fun p k => (hy p k).2
  ylo _ e := filled (pick := fun p => -p.1) e h.ylo fun p k => Int.neg_le_neg (hy p k).1
  low w e := h.low w e
  top w e := h.top w e

end Ir.Late
