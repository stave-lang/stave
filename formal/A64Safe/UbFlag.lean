import A64Safe.UbState

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Ub

open A64 A64Run

inductive Ord where
  | eq | ne | ult | ule | slt | sle
  deriving DecidableEq, Repr

def Ord.Is {n : Nat} : Ord → BitVec n → BitVec n → Prop
  | .eq, x, y => x = y
  | .ne, x, y => x ≠ y
  | .ult, x, y => x.toNat < y.toNat
  | .ule, x, y => x.toNat ≤ y.toNat
  | .slt, x, y => x.toInt < y.toInt
  | .sle, x, y => x.toInt ≤ y.toInt

def ordOf (c : Cond) (b : Bool) : Option (Ord × Bool) :=
  match c, b with
  | .eq, true | .ne, false => some (.eq, false)
  | .ne, true | .eq, false => some (.ne, false)
  | .hs, true | .lo, false => some (.ule, true)
  | .lo, true | .hs, false => some (.ult, false)
  | .hi, true | .ls, false => some (.ult, true)
  | .ls, true | .hi, false => some (.ule, false)
  | .ge, true | .lt, false => some (.sle, true)
  | .lt, true | .ge, false => some (.slt, false)
  | .gt, true | .le, false => some (.slt, true)
  | .le, true | .gt, false => some (.sle, false)
  | _, _ => none

theorem ule_iff {n : Nat} (x y : BitVec n) : x.ule y = true ↔ x.toNat ≤ y.toNat := by
  unfold BitVec.ule
  exact decide_eq_true_iff

theorem sle_iff {n : Nat} (x y : BitVec n) : x.sle y = true ↔ x.toInt ≤ y.toInt := by
  unfold BitVec.sle
  exact decide_eq_true_iff

theorem ordOf_ok {w : Width} {c : Cond} {b : Bool} {o : Ord} {sw : Bool} (h : ordOf c b = some (o, sw)) {x y : BitVec w.bits}
    (hc : Nzcv.condHolds c (subFlags x y) = b) : if sw then o.Is y x else o.Is x y := by
  have hz : (subFlags x y).z = (x == y) := rfl
  have hcc : (subFlags x y).c = y.ule x := rfl
  have hnv : ((subFlags x y).n == (subFlags x y).v) = y.sle x := sub_nv w x y
  have hnv' : ((subFlags x y).n != (subFlags x y).v) = !(y.sle x) := by rw [← hnv]; rfl
  have n1 : x = y ↔ x.toNat = y.toNat := BitVec.toNat_eq
  have n2 : y = x ↔ x.toNat = y.toNat := ⟨fun h => (n1.mp h.symm), fun h => (n1.mpr h).symm⟩
  have i1 : x.toNat = y.toNat ↔ x.toInt = y.toInt := by rw [← n1]; exact BitVec.toInt_inj.symm
  have z1 : (x == y) = decide (x.toNat = y.toNat) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    exact n1
  have u1 : y.ule x = decide (y.toNat ≤ x.toNat) := rfl
  have s1 : y.sle x = decide (y.toInt ≤ x.toInt) := rfl
  rw [z1] at hz
  rw [u1] at hcc
  rw [s1] at hnv hnv'
  cases c <;> cases b <;> simp only [ordOf, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
    simp only [Nzcv.condHolds, hz, hcc, hnv, hnv'] at hc <;>
    simp only [Ord.Is, ite_true, ite_false, Bool.false_eq_true, n1, n2, ne_eq] <;>
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_false, Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_false_iff, Bool.or_eq_false_iff,
      decide_eq_true_eq, decide_eq_false_iff_not] at hc <;> omega

def half (w : Width) : Int := match w with | .w => 2147483648 | .x => 9223372036854775808

def pos (w : Width) (a : AV) : Bool := small a && decide (a.hi < half w)

def low (a : AV) (c : Int) : AV := if decide (a.root = .num) then { a with lo := max a.lo c } else a

def high (a : AV) (c : Int) : AV := if decide (a.root = .num) then { a with hi := min a.hi c } else a

def between (lo hi : Int) (a : AV) : AV :=
  if small a then ⟨.num, max a.lo lo, min a.hi hi, a.m, a.r⟩ else ⟨.num, lo, hi, 1, 0⟩

def rank : Root → Nat
  | .num => 0
  | .sp => 3
  | .dat k => if k % 4 = 2 then 2 else 1

def pairOf (w : Width) (o : Ord) (a b : AV) : AV × AV :=
  match o with
  | .eq => if rank a.root < rank b.root ∧ ¬ (a.root = .num ∧ a.lo = a.hi) then (b, b)
    else if rank b.root < rank a.root ∧ ¬ (b.root = .num ∧ b.lo = b.hi) then (a, a)
    else if a.root = b.root ∧ a.hi - b.lo < 18446744073709551616 ∧ b.hi - a.lo < 18446744073709551616 then ({ a with lo := max a.lo b.lo, hi := min a.hi b.hi }, { b with lo := max a.lo b.lo, hi := min a.hi b.hi })
    else if small a && small b then ((a.atMost b.hi).atLeast b.lo, (b.atMost a.hi).atLeast a.lo) else (a, b)
  | .ne => if a.root = b.root ∧ b.lo = b.hi then (if a.lo = b.lo then { a with lo := a.lo + 1 } else if a.hi = b.lo then { a with hi := a.hi - 1 } else a, b) else
    (if small a && small b && decide (b.lo = b.hi) then (if a.lo = b.lo then a.atLeast (a.lo + 1) else if a.hi = b.lo then a.atMost (a.hi - 1) else a) else a, b)
  | .ult => (if small b then a.atMost (b.hi - 1) else a, if small a then b.atLeast (a.lo + 1) else b)
  | .ule => (if small b then a.atMost b.hi else a, if small a then b.atLeast a.lo else b)
  | .slt =>
    if signed a && signed b && decide (w = .x) then (high a (b.hi - 1), low b (a.lo + 1))
    else (if pos w a then a.atMost (if pos w b then b.hi - 1 else half w - 2) else a, if pos w a then between (a.lo + 1) (half w - 1) b else b)
  | .sle =>
    if signed a && signed b && decide (w = .x) then (high a b.hi, low b a.lo)
    else (if pos w a && pos w b then a.atMost b.hi else a, if pos w a then between a.lo (half w - 1) b else b)

theorem low_ok {R : Roots} (hR : R .num = 0) {a : AV} (hs : signed a = true) {x : BitVec 64} (ha : a.Has R x) {c : Int} (h : c ≤ x.toInt) : (low a c).Has R x := by
  have h1 := signed_ok hR hs ha
  unfold signed at hs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
  unfold low
  rw [decide_eq_true hs.1.1, ite_eq_left rfl]
  have hj := BitVec.toInt_eq_toNat_cond x
  refine ⟨x.toInt, by simp only []; omega, h1.2.1, h1.2.2, ?_⟩
  show _ ∣ R a.root + _ - _
  rw [hs.1.1, hR]
  split at hj <;> omega

theorem high_ok {R : Roots} (hR : R .num = 0) {a : AV} (hs : signed a = true) {x : BitVec 64} (ha : a.Has R x) {c : Int} (h : x.toInt ≤ c) : (high a c).Has R x := by
  have h1 := signed_ok hR hs ha
  unfold signed at hs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
  unfold high
  rw [decide_eq_true hs.1.1, ite_eq_left rfl]
  have hj := BitVec.toInt_eq_toNat_cond x
  refine ⟨x.toInt, h1.1, by simp only []; omega, h1.2.2, ?_⟩
  show _ ∣ R a.root + _ - _
  rw [hs.1.1, hR]
  split at hj <;> omega

theorem between_ok {R : Roots} (hR : R .num = 0) {a : AV} {x : BitVec 64} (ha : a.Has R x) {lo hi : Int} (h1 : lo ≤ x.toNat) (h2 : (x.toNat : Int) ≤ hi) :
    (between lo hi a).Has R x := by
  unfold between
  split
  · next hs =>
    have h := small_ok hR hs ha
    exact ⟨x.toNat, by simp only []; omega, by simp only []; omega, h.2.2, by show _ ∣ R .num + _ - _; rw [hR]; exact ⟨0, by omega⟩⟩
  · exact has_range hR h1 h2

theorem int32 (x : BitVec 32) : (x.toInt = x.toNat ∧ (x.toNat : Int) < 2147483648) ∨ (x.toInt < 0 ∧ (2147483648 : Int) ≤ x.toNat) := by
  rw [BitVec.toInt_eq_toNat_cond]
  have := x.isLt
  split <;> omega

theorem int64 (x : BitVec 64) : (x.toInt = x.toNat ∧ (x.toNat : Int) < 9223372036854775808) ∨ (x.toInt < 0 ∧ (9223372036854775808 : Int) ≤ x.toNat) := by
  rw [BitVec.toInt_eq_toNat_cond]
  have := x.isLt
  split <;> omega

theorem zx_int {w : Width} {x : BitVec w.bits} : (x.toInt = (zx w x).toNat ∧ ((zx w x).toNat : Int) < half w) ∨ (x.toInt < 0 ∧ half w ≤ (zx w x).toNat) := by
  rw [zx_toNat]
  cases w
  · exact int32 x
  · exact int64 x

theorem pos_ok {w : Width} {R : Roots} (hR : R .num = 0) {a : AV} (hp : pos w a = true) {x : BitVec w.bits} (ha : a.Has R (zx w x)) :
    a.lo ≤ x.toInt ∧ x.toInt ≤ a.hi ∧ x.toInt = (zx w x).toNat := by
  unfold pos at hp
  rw [Bool.and_eq_true, decide_eq_true_eq] at hp
  have h := small_ok hR hp.1 ha
  rcases zx_int (x := x) with h1 | h1 <;> omega

theorem pairOf_ok {w : Width} {R : Roots} (hR : R .num = 0) {o : Ord} {a b : AV} {x y : BitVec w.bits} (ha : a.Has R (zx w x)) (hb : b.Has R (zx w y))
    (h : o.Is x y) : (pairOf w o a b).1.Has R (zx w x) ∧ (pairOf w o a b).2.Has R (zx w y) := by
  have ex := zx_toNat w x
  have ey := zx_toNat w y
  have ix := zx_int (x := x)
  have iy := zx_int (x := y)
  cases o with
  | eq =>
    have h : x = y := h
    subst h
    unfold pairOf
    simp only []
    split
    · exact ⟨hb, hb⟩
    split
    · exact ⟨ha, ha⟩
    split
    · next hs =>
      obtain ⟨h0, h1, h2⟩ := hs
      obtain ⟨o, l1, u1, m1, v1⟩ := ha
      obtain ⟨p, l2, u2, m2, v2⟩ := hb
      rw [h0] at v1
      have e : o = p := by omega
      subst e
      exact ⟨⟨o, by simp only []; omega, by simp only []; omega, m1, by simp only [h0]; exact v1⟩, ⟨o, by simp only []; omega, by simp only []; omega, m2, v2⟩⟩
    split
    · next hs =>
      rw [Bool.and_eq_true] at hs
      have h1 := small_ok hR hs.1 ha
      have h2 := small_ok hR hs.2 hb
      exact ⟨atLeast_ok hR (atMost_ok hR ha (by omega)) (by omega), atLeast_ok hR (atMost_ok hR hb (by omega)) (by omega)⟩
    · exact ⟨ha, hb⟩
  | ne =>
    have h : x ≠ y := h
    have hn : (zx w x).toNat ≠ (zx w y).toNat := fun e => h (zx_inj w x y (BitVec.eq_of_toNat_eq e))
    unfold pairOf
    simp only []
    split
    · next hs =>
      refine ⟨?_, hb⟩
      obtain ⟨h0, h1⟩ := hs
      obtain ⟨o, l1, u1, m1, v1⟩ := ha
      obtain ⟨p, l2, u2, m2, v2⟩ := hb
      rw [h0] at v1
      have b1 := (zx w x).isLt
      have b2 := (zx w y).isLt
      have e : o ≠ b.lo := by
        intro q
        apply hn
        omega
      split
      · exact ⟨o, by simp only []; omega, u1, m1, by simp only [h0]; exact v1⟩
      · split
        · exact ⟨o, l1, by simp only []; omega, m1, by simp only [h0]; exact v1⟩
        · exact ⟨o, l1, u1, m1, by rw [h0]; exact v1⟩
    refine ⟨?_, hb⟩
    split
    · next hs =>
      rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
      have h1 := small_ok hR hs.1.1 ha
      have h2 := small_ok hR hs.1.2 hb
      split
      · exact atLeast_ok hR ha (by omega)
      · split
        · exact atMost_ok hR ha (by omega)
        · exact ha
    · exact ha
  | ult =>
    have h : x.toNat < y.toNat := h
    unfold pairOf
    constructor <;> simp only [] <;> split
    · next hs => have := small_ok hR hs hb; exact atMost_ok hR ha (by omega)
    · exact ha
    · next hs => have := small_ok hR hs ha; exact atLeast_ok hR hb (by omega)
    · exact hb
  | ule =>
    have h : x.toNat ≤ y.toNat := h
    unfold pairOf
    constructor <;> simp only [] <;> split
    · next hs => have := small_ok hR hs hb; exact atMost_ok hR ha (by omega)
    · exact ha
    · next hs => have := small_ok hR hs ha; exact atLeast_ok hR hb (by omega)
    · exact hb
  | slt =>
    have h : x.toInt < y.toInt := h
    unfold pairOf
    simp only []
    split
    · next hs =>
      rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
      obtain ⟨⟨h1, h2⟩, rfl⟩ := hs
      have h3 := signed_ok hR h1 ha
      have h4 := signed_ok hR h2 hb
      exact ⟨high_ok hR h1 ha (by show BitVec.toInt x ≤ _; have : BitVec.toInt y ≤ b.hi := h4.2.1; omega), low_ok hR h2 hb (by show _ ≤ BitVec.toInt y; have : a.lo ≤ BitVec.toInt x := h3.1; omega)⟩
    · constructor <;> simp only [] <;> split
      · next hs =>
        have h1 := pos_ok hR hs ha
        split
        · next hs' => have h2 := pos_ok hR hs' hb; exact atMost_ok hR ha (by omega)
        · exact atMost_ok hR ha (by omega)
      · exact ha
      · next hs =>
        have h1 := pos_ok hR hs ha
        unfold pos at hs
        rw [Bool.and_eq_true] at hs
        have h2 := small_ok hR hs.1 ha
        exact between_ok hR hb (by omega) (by omega)
      · exact hb
  | sle =>
    have h : x.toInt ≤ y.toInt := h
    unfold pairOf
    simp only []
    split
    · next hs =>
      rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
      obtain ⟨⟨h1, h2⟩, rfl⟩ := hs
      have h3 := signed_ok hR h1 ha
      have h4 := signed_ok hR h2 hb
      exact ⟨high_ok hR h1 ha (by show BitVec.toInt x ≤ _; have : BitVec.toInt y ≤ b.hi := h4.2.1; omega), low_ok hR h2 hb (by show _ ≤ BitVec.toInt y; have : a.lo ≤ BitVec.toInt x := h3.1; omega)⟩
    · constructor <;> simp only [] <;> split
      · next hs =>
        rw [Bool.and_eq_true] at hs
        have h1 := pos_ok hR hs.1 ha
        have h2 := pos_ok hR hs.2 hb
        exact atMost_ok hR ha (by omega)
      · exact ha
      · next hs =>
        have h1 := pos_ok hR hs ha
        unfold pos at hs
        rw [Bool.and_eq_true] at hs
        have h2 := small_ok hR hs.1 ha
        exact between_ok hR hb (by omega) (by omega)
      · exact hb

def fits (w : Width) (a : AV) : Bool := match w with | .x => true | .w => small a && decide (a.hi < 4294967296)

def St.putReg (A : St) (w : Width) (r : Option Nat) (v : AV) : St :=
  match r with
  | none => A
  | some r => if fits w (at_ A.x r) then { A with x := upd A.x r v } else A

def St.putAt (A : St) (w : Width) (o : Option Int) (v : AV) : St :=
  match o with
  | none => A
  | some o => { A with cells := A.cells.map fun c => if c.off = o ∧ c.mw = mwOf w then { c with v := v } else c }

theorem fits_ok {w : Width} {R : Roots} (hR : R .num = 0) {a : AV} (h : fits w a = true) {x : BitVec 64} (ha : a.Has R x) : x = zx w (of64 w x) := by
  cases w with
  | x => rfl
  | w =>
    unfold fits at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have := small_ok hR h.1 ha
    apply BitVec.eq_of_toNat_eq
    show x.toNat = ((x.setWidth 32).setWidth 64).toNat
    simp only [BitVec.toNat_setWidth]
    omega

theorem place_map {P : BitVec 64 → Prop} {R : Roots} {s : State} {cells : List Cell} {mw : MemWidth} {o : Option Int} (f : Cell → Cell)
    (hf : ∀ c, (f c).off = c.off ∧ (f c).mw = c.mw) : OnPlace P R s cells mw o → OnPlace P R s (cells.map f) mw o := by
  intro h
  unfold OnPlace at h ⊢
  split
  · trivial
  · intro c hc h1 h2 v hv
    rw [List.mem_map] at hc
    obtain ⟨c', hc', rfl⟩ := hc
    refine h c' hc' (by rw [← h1]; exact (hf c').1.symm) (by rw [← h2]; exact (hf c').2.symm) v ?_
    unfold cellVal at hv ⊢
    rw [(hf c').1, (hf c').2] at hv
    exact hv

theorem holds_map {R : Roots} {s : State} {cells : List Cell} {c : Cmp} {x y : BitVec c.w.bits} {n : Nzcv} (f : Cell → Cell)
    (hf : ∀ c, (f c).off = c.off ∧ (f c).mw = c.mw) (h : c.Holds R s cells n x y) : c.Holds R s (cells.map f) n x y :=
  ⟨h.fl, h.a, h.b, h.ra, h.rb, place_map f hf h.ca, place_map f hf h.cb, h.rz⟩

theorem flags_map {R : Roots} {s : State} {cells : List Cell} {fl : Option Cmp} {n : Nzcv} {cc : Option (Cmp × Cond × BitVec 4)} (f : Cell → Cell)
    (hf : ∀ c, (f c).off = c.off ∧ (f c).mw = c.mw) (h : FlagsOk R s cells fl n cc) : FlagsOk R s (cells.map f) fl n cc := by
  cases cc with
  | none =>
    intro c hc
    obtain ⟨x, y, k⟩ := h c hc
    exact ⟨x, y, holds_map f hf k⟩
  | some p =>
    obtain ⟨n0, n1, ⟨x, y, k⟩, h2, h3⟩ := h
    refine ⟨n0, n1, ⟨x, y, holds_map f hf k⟩, fun c hc => ?_, h3⟩
    obtain ⟨x, y, k⟩ := h2 c hc
    exact ⟨x, y, holds_map f hf k⟩

theorem putReg_good {D : Nat} {R : Roots} (hR : R .num = 0) {A : St} {s : State} (h : Good D R A s) {w : Width} {r : Option Nat} {v : AV} {x : BitVec w.bits}
    (hv : v.Has R (zx w x)) (hx : ∀ k, r = some k → of64 w (gpr s k) = x) : Good D R (A.putReg w r v) s := by
  unfold St.putReg
  split
  · exact h
  · next r =>
    split
    · next hf =>
      refine ⟨fun k hk => ?_, h.sp, h.cell, h.cp, h.fl⟩
      show (at_ (upd A.x r v) k).Has R _
      rw [at_upd]
      split
      · next e =>
        obtain ⟨rfl, _⟩ := e
        have := fits_ok hR hf (h.x k hk)
        rw [hx k rfl] at this
        rw [this]
        exact hv
      · exact h.x k hk
    · exact h

theorem putAt_good {D : Nat} {R : Roots} {A : St} {s : State} (h : Good D R A s) {w : Width} {o : Option Int} {v : AV} {x : BitVec w.bits}
    (hv : v.Has R (zx w x)) (hx : OnPlace (fun v => of64 w v = x) R s A.cells (mwOf w) o) : Good D R (A.putAt w o v) s := by
  unfold St.putAt
  split
  · exact h
  · next o =>
    have hf (c : Cell) : (if c.off = o ∧ c.mw = mwOf w then { c with v := v } else c : Cell).off = c.off ∧
        (if c.off = o ∧ c.mw = mwOf w then { c with v := v } else c : Cell).mw = c.mw := by split <;> exact ⟨rfl, rfl⟩
    refine ⟨h.x, h.sp, fun c hc => ?_, fun p hp => ?_, flags_map _ hf h.fl⟩
    · rw [List.mem_map] at hc
      obtain ⟨c', hc', rfl⟩ := hc
      obtain ⟨h1, h2, z, h3, h4⟩ := h.cell c' hc'
      split
      · next e =>
        refine ⟨h1, h2, z, h3, ?_⟩
        have h5 := hx c' hc' e.1 e.2 z h3
        have h6 := readMem_mask h3
        rw [e.2] at h6
        have h7 : z = zx w (of64 w z) := by
          rw [h6]
          cases w
          · show (z.setWidth 32).setWidth 64 = (((z.setWidth 32).setWidth 64).setWidth 32).setWidth 64
            congr 1
            exact (of64_zx .w (z.setWidth 32)).symm
          · rfl
        rw [h7, h5]
        exact hv
      · exact ⟨h1, h2, z, h3, h4⟩
    · obtain ⟨h1, h2⟩ := h.cp p hp
      refine ⟨h1, fun c hc ho v' hv' => ?_⟩
      rw [List.mem_map] at hc
      obtain ⟨c', hc', rfl⟩ := hc
      have e := hf c'
      rw [e.2]
      refine h2 c' hc' (by rw [← ho]; exact e.1.symm) v' ?_
      unfold cellVal at hv' ⊢
      rw [e.1, e.2] at hv'
      exact hv'

def St.learnSub (A : St) (c : Cmp) (k : Cond) (b : Bool) : St :=
  match ordOf k b with
  | none => A
  | some (o, sw) =>
    let p := if sw then (pairOf c.w o c.b c.a) else (pairOf c.w o c.a c.b)
    let a := if sw then p.2 else p.1
    let e := if sw then p.1 else p.2
    let A := (((A.putReg c.w c.ra a).putAt c.w c.ca a).putReg c.w c.rb e).putAt c.w c.cb e
    match o, c.rz with
    | .ne, some r => if small (at_ A.x r) then { A with x := upd A.x r ((at_ A.x r).atLeast 1) } else A
    | .eq, some r => { A with x := upd A.x r (lit 0) }
    | _, _ => A

def tested (a b : AV) : AV :=
  if small a && decide (b.root = .num) && decide (b.lo = b.hi) && decide (0 ≤ b.lo) && lowMask b.lo.toNat then
    let n := 2 ^ Nat.log2 (b.lo.toNat + 1)
    if n % a.m = 0 then { a with m := n, r := 0 } else a
  else a

def St.learnLog (A : St) (c : Cmp) (k : Cond) (b : Bool) : St :=
  if (k = .eq ∧ b = true) ∨ (k = .ne ∧ b = false) then
    let a := tested c.a c.b
    (A.putReg c.w c.ra a).putAt c.w c.ca a
  else A

def noPair (c : Cmp) (k : Cond) (b : Bool) : Bool :=
  match ordOf k b with
  | none => false
  | some (o, sw) =>
    let p := if sw then pairOf c.w o c.b c.a else pairOf c.w o c.a c.b
    decide (p.1.hi < p.1.lo) || decide (p.2.hi < p.2.lo)

def noLog (c : Cmp) (k : Cond) (b : Bool) : Bool :=
  small c.a && decide (c.a.lo = c.a.hi) && decide (c.b = ones c.w) && (if decide (c.a.lo = 0) then (k = .eq ∧ b = false) ∨ (k = .ne ∧ b = true) else (k = .eq ∧ b = true) ∨ (k = .ne ∧ b = false))

def nothing : AV := ⟨.num, 1, 0, 1, 0⟩

def St.learn1 (A : St) (c : Cmp) (k : Cond) (b : Bool) : St :=
  if c.log then (if noLog c k b then { A with x := upd A.x 0 nothing } else A.learnLog c k b) else if noPair c k b then { A with x := upd A.x 0 nothing } else A.learnSub c k b

def St.learn (A : St) (k : Cond) (b : Bool) : St :=
  match A.cc, A.fl with
  | none, some c => A.learn1 c k b
  | some (c0, k0, imm), some c => if Nzcv.condHolds k (Nzcv.ofBitVec imm) = b then A else (A.learn1 c0 k0 true).learn1 c k b
  | _, _ => A

theorem place_cells {P : BitVec 64 → Prop} {R : Roots} {s : State} {A : St} {w w' : Width} {o o' : Option Int} {v : AV}
    (h : OnPlace P R s A.cells (mwOf w) o) : OnPlace P R s (A.putAt w' o' v).cells (mwOf w) o := by
  unfold St.putAt
  split
  · exact h
  · refine place_map _ (fun c => ?_) h
    split <;> exact ⟨rfl, rfl⟩

theorem putReg_cells (A : St) (w : Width) (r : Option Nat) (v : AV) : (A.putReg w r v).cells = A.cells := by
  unfold St.putReg
  split
  · rfl
  · split <;> rfl

theorem zx_sub_zero {w : Width} {x y : BitVec w.bits} : zx w (x - y) = 0#64 ↔ x = y := by
  constructor
  · intro h
    have h1 : zx w (x - y) = zx w 0#w.bits := by rw [h]; cases w <;> rfl
    have h2 := zx_inj w _ _ h1
    have h3 := congrArg BitVec.toNat h2
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.zero_mod] at h3
    have := x.isLt
    have := y.isLt
    apply BitVec.eq_of_toNat_eq
    generalize 2 ^ w.bits = P at *
    by_cases hle : y.toNat ≤ x.toNat
    · rw [show P - y.toNat + x.toNat = (x.toNat - y.toNat) + P by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h3
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h3
      omega
  · intro h
    subst h
    rw [BitVec.sub_self]
    cases w <;> rfl

theorem good_reg {D : Nat} {R : Roots} {A : St} {s : State} (h : Good D R A s) {r : Nat} {v : AV} (hv : r < 31 → v.Has R (gpr s r)) :
    Good D R { A with x := upd A.x r v } s := by
  refine ⟨fun k hk => ?_, h.sp, h.cell, h.cp, h.fl⟩
  show (at_ (upd A.x r v) k).Has R _
  rw [at_upd]
  split
  · next e => obtain ⟨rfl, _⟩ := e; exact hv hk
  · exact h.x k hk

theorem learnSub_good {D : Nat} {R : Roots} (hR : R .num = 0) {A : St} {s : State} (h : Good D R A s) {c : Cmp} {n : Nzcv} {x y : BitVec c.w.bits}
    (hc : c.Holds R s A.cells n x y) (hl : c.log = false) {k : Cond} {b : Bool} (hk : Nzcv.condHolds k n = b) : Good D R (A.learnSub c k b) s := by
  unfold St.learnSub
  split
  · exact h
  · next o sw ho =>
    have hf := hc.fl
    rw [hl] at hf
    simp only [Bool.false_eq_true, ite_false] at hf
    rw [hf] at hk
    have hrel := ordOf_ok ho hk
    have hp : (if sw then (if sw then (pairOf c.w o c.b c.a) else (pairOf c.w o c.a c.b)).2 else (if sw then (pairOf c.w o c.b c.a) else (pairOf c.w o c.a c.b)).1).Has R (zx c.w x) ∧
        (if sw then (if sw then (pairOf c.w o c.b c.a) else (pairOf c.w o c.a c.b)).1 else (if sw then (pairOf c.w o c.b c.a) else (pairOf c.w o c.a c.b)).2).Has R (zx c.w y) := by
      cases sw
      · simp only [Bool.false_eq_true, ite_false] at hrel ⊢
        exact pairOf_ok hR hc.a hc.b hrel
      · simp only [ite_true] at hrel ⊢
        exact (pairOf_ok hR hc.b hc.a hrel).symm
    simp only []
    generalize (if sw then (if sw then (pairOf c.w o c.b c.a) else (pairOf c.w o c.a c.b)).2 else (if sw then (pairOf c.w o c.b c.a) else (pairOf c.w o c.a c.b)).1) = a at hp ⊢
    generalize (if sw then (if sw then (pairOf c.w o c.b c.a) else (pairOf c.w o c.a c.b)).1 else (if sw then (pairOf c.w o c.b c.a) else (pairOf c.w o c.a c.b)).2) = e at hp ⊢
    have g1 := putReg_good hR h hp.1 hc.ra
    have g2 := putAt_good g1 hp.1 (o := c.ca) (by rw [putReg_cells]; exact hc.ca)
    have g3 := putReg_good hR g2 hp.2 hc.rb
    have g4 := putAt_good g3 hp.2 (o := c.cb) (by rw [putReg_cells]; exact place_cells (by rw [putReg_cells]; exact hc.cb))
    generalize ((((A.putReg c.w c.ra a).putAt c.w c.ca a).putReg c.w c.rb e).putAt c.w c.cb e) = B at g4 ⊢
    split
    · next r hr =>
      have hne : x ≠ y := by cases sw; exact hrel; exact fun q => hrel q.symm
      have hz := (hc.rz r hr).2
      split
      · next hs =>
        apply good_reg g4
        intro h31
        refine atLeast_ok hR (g4.x r h31) ?_
        have : gpr s r ≠ 0#64 := by rw [hz]; exact fun q => hne (zx_sub_zero.mp q)
        have : (gpr s r).toNat ≠ 0 := fun q => this (BitVec.eq_of_toNat_eq q)
        omega
      · exact g4
    · next r hr =>
      have heq : x = y := by cases sw; exact hrel; exact (show y = x from hrel).symm
      have hz := (hc.rz r hr).2
      apply good_reg g4
      intro _
      rw [hz, zx_sub_zero.mpr heq]
      exact has_lit hR 0 _ ⟨0, rfl⟩
    · exact g4

theorem tested_ok {R : Roots} (hR : R .num = 0) {a b : AV} {x y : BitVec 64} (ha : a.Has R x) (hb : b.Has R y) (h : x &&& y = 0#64) : (tested a b).Has R x := by
  unfold tested
  split
  · next hs =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hs
    simp only []
    split
    · have k := small_ok hR h1 ha
      have hm := lowMask_ok h5
      obtain ⟨o, l, u, m, d⟩ := hb
      rw [h2, hR] at d
      have e : o = b.lo := by omega
      have hy : y.toNat = 2 ^ Nat.log2 (b.lo.toNat + 1) - 1 := by
        have h6 : 2 ^ Nat.log2 (b.lo.toNat + 1) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hm.2
        have := y.isLt
        have := hm.1
        omega
      have h7 := congrArg BitVec.toNat h
      rw [BitVec.toNat_and, hy, Nat.and_two_pow_sub_one_eq_mod] at h7
      unfold small at h1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      refine ⟨x.toNat, k.1, k.2.1, ?_, ?_⟩
      · show ((2 ^ Nat.log2 (b.lo.toNat + 1) : Nat) : Int) ∣ _ - 0
        rw [Int.sub_zero]
        exact Int.ofNat_dvd.mpr (Nat.dvd_of_mod_eq_zero h7)
      · show _ ∣ R a.root + _ - _
        rw [h1.1.1, hR]
        exact ⟨0, by omega⟩
    · exact ha
  · exact ha

theorem zx_and (w : Width) (x y : BitVec w.bits) : zx w x &&& zx w y = zx w (x &&& y) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, zx_toNat, zx_toNat, zx_toNat, BitVec.toNat_and]

theorem learnLog_good {D : Nat} {R : Roots} (hR : R .num = 0) {A : St} {s : State} (h : Good D R A s) {c : Cmp} {n : Nzcv} {x y : BitVec c.w.bits}
    (hc : c.Holds R s A.cells n x y) (hl : c.log = true) {k : Cond} {b : Bool} (hk : Nzcv.condHolds k n = b) : Good D R (A.learnLog c k b) s := by
  unfold St.learnLog
  split
  · next hq =>
    have hf := hc.fl
    rw [hl] at hf
    simp only [ite_true] at hf
    have hz : (x &&& y) = 0#c.w.bits := by
      have e : n.z = (x &&& y == 0#c.w.bits) := by rw [hf]; rfl
      rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have : n.z = true := hk
        rw [this] at e
        exact beq_iff_eq.mp e.symm
      · have : (!n.z) = false := hk
        have : n.z = true := by simpa using this
        rw [this] at e
        exact beq_iff_eq.mp e.symm
    have ht := tested_ok hR hc.a hc.b (by rw [zx_and, hz]; cases c.w <;> rfl)
    exact putAt_good (putReg_good hR h ht hc.ra) ht (by rw [putReg_cells]; exact hc.ca)
  · exact h

theorem has_order {R : Roots} {a : AV} {v : BitVec 64} (h : a.Has R v) : a.lo ≤ a.hi := by
  obtain ⟨o, h1, h2, _⟩ := h
  omega

theorem noPair_ok {R : Roots} (hR : R .num = 0) {s : State} {cells : List Cell} {c : Cmp} {n : Nzcv} {x y : BitVec c.w.bits}
    (hc : c.Holds R s cells n x y) (hl : c.log = false) {k : Cond} {b : Bool} (hk : Nzcv.condHolds k n = b) : noPair c k b = false := by
  unfold noPair
  split
  · rfl
  · next o sw ho =>
    have hf := hc.fl
    rw [hl] at hf
    simp only [Bool.false_eq_true, ite_false] at hf
    rw [hf] at hk
    have hrel := ordOf_ok ho hk
    cases sw
    · simp only [Bool.false_eq_true, ite_false] at hrel ⊢
      have h := pairOf_ok hR hc.a hc.b hrel
      have h1 := has_order h.1
      have h2 := has_order h.2
      rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
      omega
    · simp only [ite_true] at hrel ⊢
      have h := pairOf_ok hR hc.b hc.a hrel
      have h1 := has_order h.1
      have h2 := has_order h.2
      rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
      omega

theorem noLog_ok {R : Roots} (hR : R .num = 0) {s : State} {cells : List Cell} {c : Cmp} {n : Nzcv} {x y : BitVec c.w.bits}
    (hc : c.Holds R s cells n x y) (hl : c.log = true) {k : Cond} {b : Bool} (hk : Nzcv.condHolds k n = b) : noLog c k b = false := by
  cases hq : noLog c k b with
  | false => rfl
  | true =>
    exfalso
    unfold noLog at hq
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hq
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hq
    have hx := small_ok hR h1 hc.a
    have hy : y = BitVec.allOnes c.w.bits := by
      have := hc.b
      rw [h3] at this
      exact ones_only hR this
    have hf := hc.fl
    rw [hl] at hf
    simp only [ite_true] at hf
    have e : n.z = (x == 0#c.w.bits) := by rw [hf, hy, BitVec.and_allOnes]; rfl
    have z0 : (zx c.w x).toNat = x.toNat := zx_toNat _ _
    split at h4
    · next h0 =>
      have h0 := of_decide_eq_true h0
      have : x = 0#c.w.bits := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.zero_mod]; omega)
      rw [this, beq_self_eq_true] at e
      rcases of_decide_eq_true h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have : n.z = false := hk
        rw [e] at this; cases this
      · have : (!n.z) = true := hk
        rw [e] at this; cases this
    · next h0 =>
      have h0 : ¬ c.a.lo = 0 := fun q => h0 (decide_eq_true q)
      have : (x == 0#c.w.bits) = false := by
        rw [beq_eq_false_iff_ne]
        intro q
        rw [q] at z0
        rw [BitVec.toNat_ofNat, Nat.zero_mod] at z0
        rw [q] at hx
        omega
      rw [this] at e
      rcases of_decide_eq_true h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have : n.z = true := hk
        rw [e] at this; cases this
      · have : (!n.z) = false := hk
        rw [e] at this; cases this

theorem learn1_good {D : Nat} {R : Roots} (hR : R .num = 0) {A : St} {s : State} (h : Good D R A s) {c : Cmp} {n : Nzcv} {x y : BitVec c.w.bits}
    (hc : c.Holds R s A.cells n x y) {k : Cond} {b : Bool} (hk : Nzcv.condHolds k n = b) : Good D R (A.learn1 c k b) s := by
  unfold St.learn1
  split
  · next hl =>
    rw [noLog_ok hR hc hl hk]
    exact learnLog_good hR h hc hl hk
  · next hl =>
    rw [noPair_ok hR hc (by simpa using hl) hk]
    exact learnSub_good hR h hc (by simpa using hl) hk

def SameCells (l l' : List Cell) : Prop := ∀ c', c' ∈ l' → ∃ c, c ∈ l ∧ c.off = c'.off ∧ c.mw = c'.mw

theorem same_putAt (A : St) (w : Width) (o : Option Int) (v : AV) : SameCells A.cells (A.putAt w o v).cells := by
  intro c' hc
  unfold St.putAt at hc
  split at hc
  · exact ⟨c', hc, rfl, rfl⟩
  · obtain ⟨c, h1, rfl⟩ := List.mem_map.mp hc
    refine ⟨c, h1, ?_⟩
    split <;> exact ⟨rfl, rfl⟩

theorem SameCells.trans {a b c : List Cell} (h : SameCells a b) (h' : SameCells b c) : SameCells a c := by
  intro x hx
  obtain ⟨y, h1, h2, h3⟩ := h' x hx
  obtain ⟨z, h4, h5, h6⟩ := h y h1
  exact ⟨z, h4, by rw [h5, h2], by rw [h6, h3]⟩

theorem SameCells.of_eq {a b : List Cell} (h : b = a) : SameCells a b := by
  subst h
  exact fun c hc => ⟨c, hc, rfl, rfl⟩

theorem same_learn1 (A : St) (c : Cmp) (k : Cond) (b : Bool) : SameCells A.cells (A.learn1 c k b).cells := by
  unfold St.learn1
  split
  · split
    · exact .of_eq rfl
    unfold St.learnLog
    split
    · refine SameCells.trans ?_ (same_putAt _ _ _ _)
      exact .of_eq (putReg_cells _ _ _ _)
    · exact .of_eq rfl
  · split
    · exact .of_eq rfl
    unfold St.learnSub
    split
    · exact .of_eq rfl
    · next o sw ho =>
      simp only []
      have g (a e : AV) : SameCells A.cells ((((A.putReg c.w c.ra a).putAt c.w c.ca a).putReg c.w c.rb e).putAt c.w c.cb e).cells := by
        refine SameCells.trans ?_ (same_putAt _ _ _ _)
        rw [putReg_cells]
        refine SameCells.trans ?_ (same_putAt _ _ _ _)
        exact .of_eq (putReg_cells _ _ _ _)
      generalize (if sw then (if sw then (pairOf c.w o c.b c.a) else (pairOf c.w o c.a c.b)).2 else (if sw then (pairOf c.w o c.b c.a) else (pairOf c.w o c.a c.b)).1) = a
      generalize (if sw then (if sw then (pairOf c.w o c.b c.a) else (pairOf c.w o c.a c.b)).1 else (if sw then (pairOf c.w o c.b c.a) else (pairOf c.w o c.a c.b)).2) = e
      refine SameCells.trans (g a e) (.of_eq ?_)
      repeat (first | rfl | split)

theorem place_same {P : BitVec 64 → Prop} {R : Roots} {s : State} {l l' : List Cell} (hs : SameCells l l') {mw : MemWidth} {o : Option Int}
    (h : OnPlace P R s l mw o) : OnPlace P R s l' mw o := by
  unfold OnPlace at h ⊢
  split
  · trivial
  · intro c hc h1 h2 v hv
    obtain ⟨c', a1, a2, a3⟩ := hs c hc
    refine h c' a1 (by rw [a2]; exact h1) (by rw [a3]; exact h2) v ?_
    unfold cellVal at hv ⊢
    rw [a2, a3]
    exact hv

theorem holds_cells {R : Roots} {s : State} {l l' : List Cell} (hs : SameCells l l') {c : Cmp} {n : Nzcv} {x y : BitVec c.w.bits}
    (h : c.Holds R s l n x y) : c.Holds R s l' n x y :=
  ⟨h.fl, h.a, h.b, h.ra, h.rb, place_same hs h.ca, place_same hs h.cb, h.rz⟩

theorem learn_good {D : Nat} {R : Roots} (hR : R .num = 0) {A : St} {s : State} (h : Good D R A s) {k : Cond} {b : Bool}
    (hk : Nzcv.condHolds k s.nzcv = b) : Good D R (A.learn k b) s := by
  unfold St.learn
  split
  · next c h1 h2 =>
    have hf := h.fl
    rw [h1, h2] at hf
    obtain ⟨x, y, hh⟩ := hf c rfl
    exact learn1_good hR h hh hk
  · next c0 k0 imm c h1 h2 =>
    split
    · exact h
    · next hne =>
      have hf := h.fl
      rw [h1, h2] at hf
      obtain ⟨n0, n1, ⟨x0, y0, hh0⟩, hall, hn⟩ := hf
      obtain ⟨x, y, hh⟩ := hall c rfl
      have hc : Nzcv.condHolds k0 n0 = true := by
        cases hq : Nzcv.condHolds k0 n0 with
        | true => rfl
        | false =>
          rw [hq] at hn
          simp only [Bool.false_eq_true, ite_false] at hn
          rw [hn] at hk
          exact absurd hk hne
      rw [hc] at hn
      simp only [ite_true] at hn
      rw [hn] at hk
      have g := learn1_good hR h hh0 hc
      exact learn1_good hR g (holds_cells (same_learn1 _ _ _ _) hh) hk
  · exact h

end A64Safe.Ub
