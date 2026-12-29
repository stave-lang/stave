import A64Stave.FloatMark
import A64Stave.FloatFop
import A64Stave.Live

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Stave

open A64 (Width)
open A64Run (E Cnd Rhs Prog Env Blocks Calls Callee Sig fbase envOf argVals argX argW fopT Eqs Least Ends iter body noMem Meets)
open Ir (Module FnId World)
open Ir.Code (Spec)

def NearO (q : Cls) (w : Width) : Option (BitVec w.bits) → Option (BitVec w.bits) → Prop
  | none, none => True
  | some r, some s => NearR q w r s
  | _, _ => False

def NearE (m : Nat) (ρ σ : Env) : Prop := ∀ i, NearV (openAt m i) (ρ i) (σ i)

def NearDen (g : Sig) (l : List Bool) (d d' : List A64Run.Val → Option (BitVec g.ret.bits)) : Prop :=
  ∀ as bs, as.map A64Run.Val.wd = g.args → NearAll l as bs → NearO (resCls g) g.ret (d as) (d' bs)

theorem NearV.weak {b : Bool} {x y : A64Run.Val} (h : NearV false x y) : NearV b x y := by
  have h : x = y := by cases x <;> cases y <;> exact h
  subst h
  exact NearV.refl b x

theorem NearV.eq {x y : A64Run.Val} (h : NearV false x y) : x = y := by
  cases x <;> cases y <;> exact h

theorem NearV.wd {b : Bool} {x y : A64Run.Val} (h : NearV b x y) : x.wd = y.wd := by
  cases b
  · rw [NearV.eq h]
  · cases x <;> cases y <;> first | rfl | (cases (show _ = _ from h))

theorem NearV.x64 {b : Bool} {x y : A64Run.Val} (h : NearV b x y) : Near64 x.at64 y.at64 := by
  cases b
  · rw [NearV.eq h]; exact .refl _
  · cases x <;> cases y <;> first | exact h | (cases (show _ = _ from h) <;> exact .refl _)

theorem openSet_at (m n i : Nat) (b : Bool) : openAt (openSet m n b) i = (openAt m i || (b && Nat.beq i n)) := by
  cases b with
  | false => simp [openSet]
  | true =>
    show Nat.testBit (m ||| 1 <<< n) i = _
    rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
    congr 1
    rw [Bool.true_and, Bool.eq_iff_iff, decide_eq_true_iff, Nat.beq_eq]
    exact eq_comm

theorem NearE.set {m n : Nat} {ρ σ : Env} (h : NearE m ρ σ) {b : Bool} {x y : A64Run.Val} (hv : NearV b x y) (hn : openAt m n = false ∨ True) :
    NearE (openSet m n b) (ρ.set n x) (σ.set n y) := by
  intro i
  rw [openSet_at]
  by_cases hi : i = n
  · subst hi
    rw [set_eq, set_eq, show Nat.beq i i = true from Nat.beq_refl i, Bool.and_true]
    cases b with
    | true => rw [Bool.or_true]; exact hv
    | false => exact hv.weak
  · rw [set_ne hi, set_ne hi, show Nat.beq i n = false from beq_ne hi, Bool.and_false, Bool.or_false]
    exact h i

def LowF (on : Bool) (f : Nat → Nat) (σ : Env) : Prop := on = true → ∀ i, Low (f i) (σ i).at64.toNat

theorem LowF.put {on : Bool} {f : Nat → Nat} {σ : Env} (h : LowF on f σ) {n k : Nat} {x : A64Run.Val} (hx : Low k x.at64.toNat) :
    LowF on (zPut on f n k) (σ.set n x) := by
  intro ho i
  subst ho
  show Low (bif Nat.beq i n then k else f i) _
  by_cases hi : i = n
  · subst hi
    rw [set_eq, show Nat.beq i i = true from Nat.beq_refl i]
    exact hx
  · rw [set_ne hi, show Nat.beq i n = false from beq_ne hi]
    exact h rfl i

theorem zAt_ok {as : List A64Run.Val} {zs : List Nat} (h : ZsOk as zs) (i : Nat) : Low (zAt zs i) (envOf as i).at64.toNat := by
  unfold zAt
  by_cases hi : i < as.length
  · exact (h i hi).of_le (least_le _ _).1
  · have h1 : envOf as i = .x 0#64 := by
      unfold envOf
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
      rfl
    rw [h1]
    exact ⟨(least_le _ _).2, Nat.zero_mod _⟩

def NearM (wd : Bool) (m m' : A64Run.Mem) : Prop :=
  match wd with
  | true => ∀ a : BitVec 64, a.toNat % 8 = 0 → NearO .dbl .x (A64Run.ld64 m a) (A64Run.ld64 m' a)
  | false => m = m'

theorem NearM.refl (wd : Bool) (m : A64Run.Mem) : NearM wd m m := by
  cases wd with
  | false => rfl
  | true =>
    intro a _
    cases A64Run.ld64 m a with
    | none => trivial
    | some v => exact Near64.refl v

theorem ld64_congr {m m' : A64Run.Mem} {a : BitVec 64} (h : ∀ i, i < 8 → m' (a + BitVec.ofNat 64 i) = m (a + BitVec.ofNat 64 i)) :
    A64Run.ld64 m' a = A64Run.ld64 m a := by
  have h0 : A64Run.ld32 m' a = A64Run.ld32 m a := ld32_congr fun i hi => h i (by omega)
  have h1 : A64Run.ld32 m' (a + 4#64) = A64Run.ld32 m (a + 4#64) := ld32_congr fun i hi => by
    have := h (4 + i) (by omega)
    rwa [← A64Run.add_off a 4 i] at this
  unfold A64Run.ld32 at h0 h1
  unfold A64Run.ld64 A64.State.readU64
  rw [h0, h1]

theorem ld64_put {m : A64Run.Mem} {o v a : BitVec 64} (ho : o.toNat % 8 = 0) (ha : a.toNat % 8 = 0) :
    A64Run.ld64 (A64Run.wr m o 8 v) a = if a = o then some v else A64Run.ld64 m a := by
  split
  · rename_i e
    subst e
    refine A64Run.read64 _ _ _ fun i hi => ?_
    show A64Run.wr m a 8 v _ = _
    unfold A64Run.wr
    rw [A64Run.sub_self_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ite_eq_left hi]
  · rename_i e
    have e : a.toNat ≠ o.toNat := fun h => e (BitVec.eq_of_toNat_eq h)
    refine ld64_congr fun i hi => ?_
    unfold A64Run.wr
    rw [ite_eq_right]
    have := a.isLt
    have := o.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

theorem stW_x (s : Nat) (m : A64Run.Mem) (o v : BitVec 64) : A64Run.stW s m o .x v = if o.toNat + 8 ≤ s then some (A64Run.wr m o 8 v) else none := by
  cases h : A64Run.stW s m o .x v with
  | some m' =>
    obtain ⟨h1, rfl⟩ := A64Run.st_wr .x s m m' o v h
    exact (ite_eq_left h1).symm
  | none =>
    split
    · rename_i h1
      rw [show A64Run.stW s m o .x v = some _ from ite_eq_left h1] at h
      cases h
    · rfl

theorem st_near {s : Nat} {m m' : A64Run.Mem} {o v v' : BitVec 64} (ho : o.toNat % 8 = 0) (hm : NearM true m m') (hv : Near64 v v') :
    (A64Run.stW s m o .x v = none ∧ A64Run.stW s m' o .x v' = none) ∨
      ∃ a b, A64Run.stW s m o .x v = some a ∧ A64Run.stW s m' o .x v' = some b ∧ NearM true a b := by
  rw [stW_x, stW_x]
  split
  · refine .inr ⟨_, _, rfl, rfl, fun a ha => ?_⟩
    rw [ld64_put ho ha, ld64_put ho ha]
    split
    · exact hv
    · exact hm a ha
  · exact .inl ⟨rfl, rfl⟩

theorem farE_ok {f : Nat → Nat} {w : Width} {o : E} (h : farE f w o = true) {σ : Env} (hf : ∀ i, Low (f i) (σ i).at64.toNat) :
    w = .x ∧ (o.ev σ .x).toNat % 8 = 0 := by
  cases w with
  | w => cases h
  | x => exact ⟨rfl, ((zG_ok hf o .x).of_le (Nat.le_of_ble_eq_true h)).2⟩

section
variable {m : Nat} {ρ σ : Env} (h : NearE m ρ σ)
include h

theorem closed_ok (e : E) : closed m e = true → ∀ w, e.ev ρ w = e.ev σ w := by
  induction e with
  | lit n => exact fun _ _ => rfl
  | var k i =>
    intro hc w
    unfold closed at hc
    rw [Bool.not_eq_true'] at hc
    have h1 := h i
    rw [hc] at h1
    have h2 := NearV.eq h1
    cases k <;> simp only [E.ev, h2]
  | bin o a b iha ihb =>
    intro hc w
    unfold closed at hc
    rw [Bool.and_eq_true] at hc
    simp only [E.ev, iha hc.1, ihb hc.2]
  | shi o a k ih => intro hc w; simp only [E.ev, ih hc]
  | not a ih => intro hc w; simp only [E.ev, ih hc]
  | low a ih => intro hc w; simp only [E.ev, ih hc]
  | sx a ih => intro hc w; simp only [E.ev, ih hc]
  | mulh s a b iha ihb =>
    intro hc w
    unfold closed at hc
    rw [Bool.and_eq_true] at hc
    cases s <;> simp only [E.ev, iha hc.1, ihb hc.2]
  | bit op a ih => intro hc w; simp only [E.ev, ih hc]

theorem closedC_ok (c : Cnd) : closedC m c = true → c.ev ρ = c.ev σ := by
  induction c with
  | tt => exact fun _ => rfl
  | ff => exact fun _ => rfl
  | cmp o w a b => intro hc; unfold closedC at hc; rw [Bool.and_eq_true] at hc; simp only [Cnd.ev, closed_ok h a hc.1, closed_ok h b hc.2]
  | bit w a k => intro hc; simp only [Cnd.ev, closed_ok h a hc]
  | carry w a b => intro hc; unfold closedC at hc; rw [Bool.and_eq_true] at hc; simp only [Cnd.ev, closed_ok h a hc.1, closed_ok h b hc.2]
  | addOv w a b => intro hc; unfold closedC at hc; rw [Bool.and_eq_true] at hc; simp only [Cnd.ev, closed_ok h a hc.1, closed_ok h b hc.2]
  | subOv w a b => intro hc; unfold closedC at hc; rw [Bool.and_eq_true] at hc; simp only [Cnd.ev, closed_ok h a hc.1, closed_ok h b hc.2]
  | not c ih => intro hc; simp only [Cnd.ev, ih hc]
  | and a b iha ihb => intro hc; unfold closedC at hc; rw [Bool.and_eq_true] at hc; simp only [Cnd.ev, iha hc.1, ihb hc.2]
  | or a b iha ihb => intro hc; unfold closedC at hc; rw [Bool.and_eq_true] at hc; simp only [Cnd.ev, iha hc.1, ihb hc.2]

theorem closed_mark {e : E} {b : Bool} {w : Width} (hc : (bif closed m e then some false else none) = some b) :
    NearV b (.mk w (e.ev ρ w)) (.mk w (e.ev σ w)) := by
  obtain ⟨h1, h2⟩ := bif_some hc
  cases h2
  rw [closed_ok h e h1]
  exact NearV.refl _ _

theorem markX_ok (e : E) : ∀ b, markX m e = some b → NearV b (.x (e.ev ρ .x)) (.x (e.ev σ .x)) := by
  induction e with
  | var k i =>
    intro b hb
    cases k with
    | w => exact closed_mark h (w := .x) hb
    | x =>
      cases hb
      have h1 := h i
      cases ho : openAt m i with
      | true =>
        rw [ho] at h1
        exact NearV.x64 h1
      | false =>
        rw [ho] at h1
        show A64Run.Val.x (ρ i).at64 = .x (σ i).at64
        rw [NearV.eq h1]
  | bin o a c iha _ =>
    intro b hb
    unfold markX at hb
    cases hs : signE o c <;> rw [hs] at hb
    · obtain ⟨h1, h2⟩ := bif_some hb
      exact closed_mark h (e := .bin o a c) (w := .x) (by unfold closed; rw [h1]; exact h2)
    · have h1 := iha b hb
      unfold signE at hs
      split at hs
      · rename_i n
        split at hs
        · cases Nat.eq_of_beq_eq_true hs
          cases b with
          | true => exact near_neg h1
          | false => exact congrArg (fun v => A64Run.Val.x (v ^^^ 0x8000000000000000#64)) (A64Run.Val.x.inj h1)
        · cases Nat.eq_of_beq_eq_true hs
          cases b with
          | true => exact near_abs h1
          | false => exact congrArg (fun v => A64Run.Val.x (v &&& 0x7fffffffffffffff#64)) (A64Run.Val.x.inj h1)
        · cases hs
      · cases hs
  | _ => exact fun b hb => closed_mark h (w := .x) hb

theorem markE_ok {w : Width} {e : E} {b : Bool} (hb : markE m w e = some b) : NearV b (.mk w (e.ev ρ w)) (.mk w (e.ev σ w)) := by
  cases w with
  | x => exact markX_ok h e b hb
  | w => exact closed_mark h (w := .w) hb

omit h in
theorem NearV.or {b c : Bool} {x y : A64Run.Val} (hv : NearV b x y) : NearV (b || c) x y ∧ NearV (c || b) x y := by
  cases b with
  | true => cases c <;> exact ⟨hv, hv⟩
  | false => exact ⟨hv.weak, hv.weak⟩

theorem markR_ok {w : Width} {r : Rhs} {b : Bool} (hb : markR m w r = some b) : NearV b (.mk w (r.ev ρ w)) (.mk w (r.ev σ w)) := by
  cases r with
  | val e => exact markE_ok h hb
  | sel c x y =>
    unfold markR at hb
    obtain ⟨h1, h2⟩ := bif_some hb
    split at h2
    · rename_i p q h3 h4
      cases h2
      simp only [Rhs.ev, closedC_ok h c h1]
      cases c.ev σ
      · exact (NearV.or (markE_ok h h4)).2
      · exact (NearV.or (markE_ok h h3)).1
    · cases h2

theorem argsMark_ok {may : Nat → Bool} : ∀ {as : List (Width × E)} {j : Nat}, argsMark m may j as = true → ∀ i,
    NearV (may (j + i)) (envOf (argVals ρ as) i) (envOf (argVals σ as) i)
  | [], _, _, i => NearV.refl _ _
  | (w, e) :: as, j, hc, i => by
    unfold argsMark at hc
    rw [Bool.and_eq_true] at hc
    cases i with
    | zero =>
      have h1 := hc.1
      split at h1
      · rename_i b hb
        have h2 := markE_ok h hb
        show NearV (may j) (.mk w (e.ev ρ w)) (.mk w (e.ev σ w))
        cases b with
        | false => exact h2.weak
        | true =>
          rw [Bool.not_true, Bool.false_or] at h1
          rw [h1]
          exact h2
      · cases h1
    | succ i =>
      have h1 := argsMark_ok (as := as) hc.2 i
      rw [show j + (i + 1) = j + 1 + i by omega]
      exact h1

end

theorem nearAll_of : ∀ {l : List Bool} {as bs : List A64Run.Val}, as.length = bs.length → (∀ i, NearV (l.getD i false) (envOf as i) (envOf bs i)) → NearAll l as bs
  | _, [], [], _, _ => trivial
  | l, a :: as, b :: bs, hl, h => by
    refine ⟨?_, nearAll_of (l := l.tail) (Nat.succ.inj hl) fun i => ?_⟩
    · have := h 0
      cases l <;> exact this
    · have := h (i + 1)
      cases l with
      | nil => exact this
      | cons x l => rw [List.getD_cons_succ] at this; exact this
  | _, [], _ :: _, hl, _ => by cases hl
  | _, _ :: _, [], hl, _ => by cases hl

theorem nearAll_env : ∀ {l : List Bool} {as bs : List A64Run.Val}, NearAll l as bs → as.length = bs.length ∧ ∀ i, NearV (l.getD i false) (envOf as i) (envOf bs i)
  | _, [], [], _ => ⟨rfl, fun _ => NearV.refl _ _⟩
  | l, a :: as, b :: bs, h => by
    obtain ⟨h1, h2⟩ := nearAll_env (l := l.tail) h.2
    refine ⟨congrArg (· + 1) h1, fun i => ?_⟩
    cases i with
    | zero => have := h.1; cases l <;> exact this
    | succ i =>
      have := h2 i
      cases l with
      | nil => exact this
      | cons x l => rw [List.getD_cons_succ]; exact this
  | _, [], _ :: _, h => False.elim h
  | _, _ :: _, [], h => False.elim h

theorem nearAll_wd {l : List Bool} : ∀ {as bs : List A64Run.Val}, NearAll l as bs → bs.map A64Run.Val.wd = as.map A64Run.Val.wd := by
  intro as
  induction as generalizing l with
  | nil => intro bs h; cases bs with
    | nil => rfl
    | cons b bs => exact False.elim h
  | cons a as ih => intro bs h; cases bs with
    | nil => exact False.elim h
    | cons b bs => rw [List.map_cons, List.map_cons, ih h.2, h.1.wd]

theorem bitsAt_at : ∀ (bs : List Bool) (j i : Nat), openAt (bitsAt j bs) i = (Nat.ble j i && bs.getD (i - j) false)
  | [], j, i => by
    show Nat.testBit 0 i = _
    rw [Nat.zero_testBit]
    simp
  | b :: bs, j, i => by
    unfold bitsAt
    rw [openSet_at, bitsAt_at bs (j + 1) i, Bool.eq_iff_iff]
    by_cases h1 : i = j
    · subst h1
      simp [Nat.ble_eq, show ¬ i + 1 ≤ i by omega]
    · have h2 : Nat.beq i j = false := beq_ne h1
      rw [h2, Bool.and_false, Bool.or_false]
      by_cases h3 : j ≤ i
      · obtain ⟨k, rfl⟩ : ∃ k, i = j + 1 + k := ⟨i - (j + 1), by omega⟩
        rw [show j + 1 + k - (j + 1) = k by omega, show j + 1 + k - j = k + 1 by omega, List.getD_cons_succ]
        simp [Nat.ble_eq, show j + 1 ≤ j + 1 + k by omega, show j ≤ j + 1 + k by omega]
      · simp [Nat.ble_eq, h3, show ¬ j + 1 ≤ i by omega]

theorem widthsE_ok {ρ : Env} : ∀ {as : List (Width × E)} {ws : List Width}, widthsE as ws = true → (argVals ρ as).map A64Run.Val.wd = ws
  | [], [], _ => rfl
  | a :: as, w :: ws, h => by
    unfold widthsE at h
    rw [Bool.and_eq_true] at h
    show (A64Run.Val.mk a.1 (a.2.ev ρ a.1)).wd :: (argVals ρ as).map A64Run.Val.wd = _
    rw [widthsE_ok h.2, ← wid_inj h.1]
    cases a.1 <;> rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

structure Twin (W : World) (B : Ir.Types) (u : A64Run.Fn) (ls : List (List Bool)) (C C' : Calls) : Prop where
  flt : FloatsOk B W.toFixed
  arm : ∀ w g as, fbase ≤ g → C.t w g as = fopT w g as
  ir : ∀ w g as, fbase ≤ g → C'.t w g as = irFop W.toFixed w g as
  calls : ∀ (g : Nat) (c : Callee), u.callees[g]? = some c → NearDen c.sig (ls.getD g []) (denOf c C g) (denOf c C' g)

theorem NearO.some_left {q : Cls} {w : Width} {r : BitVec w.bits} {o : Option (BitVec w.bits)} (h : NearO q w (some r) o) : ∃ s, o = some s ∧ NearR q w r s := by
  cases o with
  | none => exact False.elim h
  | some s => exact ⟨s, rfl, h⟩

theorem NearO.none_left {q : Cls} {w : Width} {o : Option (BitVec w.bits)} (h : NearO q w none o) : o = none := by
  cases o with
  | none => rfl
  | some s => exact False.elim h

theorem nearR_v {q : Cls} {w : Width} {r s : BitVec w.bits} (h : NearR q w r s) : NearV (isOpen q) (.mk w r) (.mk w s) := by
  cases q <;> cases w
  · exact congrArg _ h
  · exact congrArg _ h
  · exact congrArg A64Run.Val.w h
  · exact h

theorem nearV_r {b : Bool} {q : Cls} {w : Width} {r s : BitVec w.bits} (h : NearV b (.mk w r) (.mk w s)) (hb : (!b || isOpen q) = true) : NearR q w r s := by
  cases b with
  | false =>
    have h1 : r = s := by
      have h2 := NearV.eq h
      cases w
      · exact A64Run.Val.w.inj h2
      · exact A64Run.Val.x.inj h2
    subst h1
    cases q <;> cases w <;> first | rfl | exact Near64.refl _
  | true =>
    cases q with
    | bits => cases hb
    | dbl =>
      cases w
      · exact A64Run.Val.w.inj h
      · exact h

theorem marksOk_at {cs : List Callee} {ls : List (List Bool)} {hs : List Nat} {all : List (List Width)} {rw : Width} {rc : Cls} {wd : Area8} : ∀ {ms : List Nat} {wss : List (List Width)} {ps : List Prog} {j : Nat},
    marksOk cs ls hs all rw rc wd j ms wss ps = true → ∀ (h m : Nat), ms[h]? = some m →
      ∃ (ws : List Width) (p : Prog), wss[h]? = some ws ∧ ps[h]? = some p ∧ mark cs ls hs all rw rc wd p m (zAt (wd.zs.getD (j + h) [])) ws.length = true
  | [], _, _, _, _, _, _, hm => by cases hm
  | m :: ms, ws :: wss, p :: ps, j, hc, h, q, hm => by
    unfold marksOk at hc
    rw [Bool.and_eq_true] at hc
    cases h with
    | zero => cases hm; exact ⟨ws, p, rfl, rfl, hc.1⟩
    | succ h =>
      rw [show j + (h + 1) = j + 1 + h by omega]
      exact marksOk_at hc.2 h q hm
  | _ :: _, [], _, _, hc, _, _, _ => by cases hc
  | _ :: _, _ :: _, [], _, hc, _, _, _ => by cases hc

section
variable {W : World} {B : Ir.Types} {u : A64Run.Fn} {ls : List (List Bool)} {C C' : Calls} (hT : Twin W B u ls C C')
include hT

theorem fop_near {m : Nat} {ρ σ : Env} (h : NearE m ρ σ) {w : Width} {g : Nat} {as : List (Width × E)} (hg : Nat.ble fbase g = true)
    (ha : argsMark m (fun _ => mayF w (g - fbase)) 0 as = true) :
    NearV (opens w (g - fbase)) (.mk w (C.t w g (argVals ρ as))) (.mk w (C'.t w g (argVals σ as))) := by
  have hle := Nat.le_of_ble_eq_true hg
  rw [hT.arm w g _ hle, hT.ir w g _ hle]
  have h1 : ∀ i, NearV (mayF w (g - fbase)) (envOf (argVals ρ as) i) (envOf (argVals σ as) i) := fun i => argsMark_ok h ha i
  have h2 : ∀ i, Near64 (argX (argVals ρ as) i) (argX (argVals σ as) i) := fun i => (h1 i).x64
  unfold fopT irFop
  cases w with
  | w => exact congrArg A64Run.Val.w (fopW_exact hT.flt _ h2)
  | x =>
    dsimp only
    generalize g - fbase = k at h1 ⊢
    by_cases hk : k < 6
    · rw [show opens .x k = true from decide_eq_true hk]
      exact fopX_open hT.flt hk h2
    · rw [show opens .x k = false from decide_eq_false hk]
      refine congrArg A64Run.Val.x (fopX_exact hT.flt (by omega) h2 fun h10 => ?_)
      have hm : mayF .x k = false := by
        unfold mayF
        rw [Bool.or_eq_false_iff]
        refine ⟨?_, ?_⟩
        · cases hb : Nat.blt k 6 with
          | false => rfl
          | true => exact absurd (Nat.blt_eq.mp hb) hk
        · cases hb : Nat.ble 10 k with
          | false => rfl
          | true => exact absurd (Nat.le_of_ble_eq_true hb) (by omega)
      have h3 := h1 0
      rw [hm] at h3
      have h4 := NearV.eq h3
      exact ⟨congrArg A64Run.Val.at64 h4, congrArg A64Run.Val.at32 h4⟩

theorem call_near {m : Nat} {ρ σ : Env} (h : NearE m ρ σ) {tot : Bool} {w : Width} {g : Nat} {as : List (Width × E)} {b : Bool}
    (hc : markCall u.callees ls m tot w g as = some b) :
    ∃ q : Cls, isOpen q = b ∧ NearO q w (if tot then some (C.t w g (argVals ρ as)) else C.p w g (argVals ρ as))
      (if tot then some (C'.t w g (argVals σ as)) else C'.p w g (argVals σ as)) := by
  unfold markCall at hc
  split at hc
  · rename_i c hg
    obtain ⟨h1, h2⟩ := bif_some hc
    cases h2
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    obtain ⟨c1, c2, c3, c4⟩ := h1
    subst c1
    cases wid_inj c2
    refine ⟨_, rfl, ?_⟩
    have h3 := argsMark_ok h c4
    have hlen : (argVals ρ as).length = (argVals σ as).length := by unfold argVals; rw [List.length_map, List.length_map]
    have h4 := hT.calls g c hg (argVals ρ as) (argVals σ as) (widthsE_ok c3) (nearAll_of hlen fun i => by have := h3 i; rwa [Nat.zero_add] at this)
    unfold denOf A64Run.calleeDen at h4
    cases ht : c.total <;> rw [ht] at h4 <;> exact h4
  · cases hc

theorem run_near {hs : List Nat} {wss : List (List Width)} {rw : Width} {rc : Cls} {wd : Area8} {F F' : Blocks rw}
    (hF : ∀ h q ws as bs mm mm', hs[h]? = some q → wss[h]? = some ws → as.map A64Run.Val.wd = ws → as.length = bs.length → NearE q (envOf as) (envOf bs) →
      LowF wd.on (zAt (wd.zs.getD h [])) (envOf bs) → NearM wd.on mm mm' → NearO rc rw (F h as mm) (F' h bs mm')) (p : Prog) :
    ∀ (m : Nat) (f : Nat → Nat) (n : Nat) (ρ σ : Env) (mm mm' : A64Run.Mem), mark u.callees ls hs wss rw rc wd p m f n = true → NearE m ρ σ → LowF wd.on f σ →
      NearM wd.on mm mm' → NearO rc rw (p.run C F n ρ mm) (p.run C' F' n σ mm') := by
  induction p with
  | ret e =>
    intro m f n ρ σ mm mm' hc h _ _
    unfold mark at hc
    split at hc
    · rename_i b hb
      exact nearV_r (markE_ok h hb) hc
    · cases hc
  | bind w r k ih =>
    intro m f n ρ σ mm mm' hc h hz hm
    unfold mark at hc
    split at hc
    · rename_i b hb
      exact ih _ _ _ _ _ _ _ hc (h.set (markR_ok h hb) (.inr trivial)) (fun ho => (hz.put (by rw [at64_mk]; exact zGR_ok (hz ho) r w)) ho) hm
    · cases hc
  | ite c a b iha ihb =>
    intro m f n ρ σ mm mm' hc h hz hm
    unfold mark at hc
    simp only [Bool.and_eq_true] at hc
    simp only [Prog.run, closedC_ok h c hc.1]
    cases c.ev σ
    · exact ihb _ _ _ _ _ _ _ hc.2.2 h hz hm
    · exact iha _ _ _ _ _ _ _ hc.2.1 h hz hm
  | jump j as =>
    intro m f n ρ σ mm mm' hc h hz hm
    unfold mark at hc
    split at hc
    · rename_i q ws hq hw
      simp only [Bool.and_eq_true] at hc
      simp only [Prog.run, A64Run.onTop_eq]
      refine hF j q ws _ _ mm mm' hq hw (widthsE_ok hc.1) (by unfold argVals; rw [List.length_map, List.length_map]) (fun i => ?_) (fun ho i => ?_) hm
      · have := argsMark_ok h hc.2.1 i
        rwa [Nat.zero_add] at this
      · have h1 := hc.2.2
        rw [ho] at h1
        exact zAt_ok (zsOk_ok (hz ho) h1) i
    · cases hc
  | callT w g as k ih =>
    intro m f n ρ σ mm mm' hc h hz hm
    unfold mark at hc
    simp only [Prog.run, A64Run.onTop_eq]
    cases hg : Nat.ble fbase g <;> rw [hg] at hc
    · dsimp only [Bool.cond_false] at hc
      split at hc
      · rename_i b hb
        obtain ⟨q, rfl, h2⟩ := call_near hT h hb
        exact ih _ _ _ _ _ _ _ hc (h.set (nearR_v h2) (.inr trivial)) (hz.put (low0 _)) hm
      · cases hc
    · rw [Bool.cond_true, Bool.and_eq_true] at hc
      exact ih _ _ _ _ _ _ _ hc.2 (h.set (fop_near hT h hg hc.1) (.inr trivial)) (hz.put (low0 _)) hm
  | callP w g as k ih =>
    intro m f n ρ σ mm mm' hc h hz hm
    unfold mark at hc
    simp only [Prog.run, A64Run.onTop_eq]
    split at hc
    · rename_i b hb
      obtain ⟨q, rfl, h2⟩ := call_near hT h hb
      have h2 : NearO q w (C.p w g (argVals ρ as)) (C'.p w g (argVals σ as)) := h2
      cases h3 : C.p w g (argVals ρ as) with
      | none =>
        rw [h3] at h2
        rw [h2.none_left]
        trivial
      | some r =>
        rw [h3] at h2
        obtain ⟨s, h4, h5⟩ := h2.some_left
        rw [h4]
        exact ih _ _ _ _ _ _ _ hc (h.set (nearR_v h5) (.inr trivial)) (hz.put (low0 _)) hm
    · cases hc
  | load w o k ih =>
    intro m f n ρ σ mm mm' hc h hz hm
    unfold mark at hc
    rw [Bool.and_eq_true] at hc
    obtain ⟨hc, h1⟩ := hc
    simp only [Prog.run, closed_ok h o hc]
    cases hw : wd.on <;> rw [hw] at h1 hm
    · cases (show mm = mm' from hm)
      cases A64Run.ldW mm (o.ev σ .x) w with
      | none => trivial
      | some v =>
        refine ih _ _ _ _ _ _ _ h1 (h.set (b := false) (NearV.refl _ _) (.inr trivial)) (fun ho => ?_) (by rw [hw]; exact NearM.refl _ _)
        rw [hw] at ho
        cases ho
    · rw [Bool.cond_true, Bool.and_eq_true] at h1
      obtain ⟨rfl, h2⟩ := farE_ok h1.1 (hz hw)
      have h3 : NearO .dbl .x (A64Run.ldW mm (o.ev σ .x) .x) (A64Run.ldW mm' (o.ev σ .x) .x) := hm _ h2
      cases h4 : A64Run.ldW mm (o.ev σ .x) .x with
      | none =>
        rw [h4] at h3
        rw [h3.none_left]
        trivial
      | some r =>
        rw [h4] at h3
        obtain ⟨s, h5, h6⟩ := h3.some_left
        rw [h5]
        refine ih _ _ _ _ _ _ _ h1.2 (h.set (nearR_v h6) (.inr trivial)) ?_ (by rw [hw]; exact hm)
        have h7 := hz.put (n := n) (k := 0) (x := .mk .x s) (low0 _)
        unfold zPut at h7
        rw [hw] at h7 ⊢
        exact h7
  | store w s o v k ih =>
    intro m f n ρ σ mm mm' hc h hz hm
    unfold mark at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨hc, h1, h2⟩ := hc
    simp only [Prog.run, closed_ok h o hc]
    cases hw : wd.on <;> rw [hw] at h1 hm
    · cases (show mm = mm' from hm)
      rw [closed_ok h v h1]
      cases A64Run.stW s mm (o.ev σ .x) w (v.ev σ w) with
      | none => trivial
      | some m' => exact ih _ _ _ _ _ _ _ h2 h hz (by rw [hw]; exact NearM.refl _ _)
    · rw [Bool.cond_true, Bool.and_eq_true] at h1
      obtain ⟨rfl, h3⟩ := farE_ok h1.1 (hz hw)
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 h1.2
      rcases st_near (s := s) h3 hm (markE_ok h hb).x64 with ⟨h4, h5⟩ | ⟨a, b, h4, h5, h6⟩
      · rw [show A64Run.stW s mm (o.ev σ .x) .x (v.ev ρ .x) = none from h4, show A64Run.stW s mm' (o.ev σ .x) .x (v.ev σ .x) = none from h5]
        trivial
      · rw [show A64Run.stW s mm (o.ev σ .x) .x (v.ev ρ .x) = some a from h4, show A64Run.stW s mm' (o.ev σ .x) .x (v.ev σ .x) = some b from h5]
        exact ih _ _ _ _ _ _ _ h2 h hz (by rw [hw]; exact h6)
  | loadN _ _ _ _ => exact fun _ _ _ _ _ _ _ hc => by cases hc
  | storeN _ _ _ _ _ _ => exact fun _ _ _ _ _ _ _ hc => by cases hc

theorem iter_near {ps : List Prog} {hs : List Nat} {wd : Area8}
    (hm : marksOk u.callees ls hs (u.heads.map (·.params)) u.sig.ret (resCls u.sig) wd 0 hs (u.heads.map (·.params)) ps = true) (k : Nat) :
    ∀ h q ws as bs mm mm', hs[h]? = some q → (u.heads.map (·.params))[h]? = some ws → as.map A64Run.Val.wd = ws → as.length = bs.length →
      NearE q (envOf as) (envOf bs) → LowF wd.on (zAt (wd.zs.getD h [])) (envOf bs) → NearM wd.on mm mm' →
      NearO (resCls u.sig) u.sig.ret (iter u ps C k h as mm) (iter u ps C' k h bs mm') := by
  induction k with
  | zero => exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  | succ k ih =>
    intro h q ws as bs mm mm' hq hw hwd hl hn hz hmm
    obtain ⟨ws', p, h1, h2, h3⟩ := marksOk_at hm h q hq
    cases hw.symm.trans h1
    have hb : body ps h = p := by
      unfold body
      rw [List.getD_eq_getElem?_getD, h2]
      rfl
    show NearO _ _ ((body ps h).run C _ as.length (envOf as) mm) ((body ps h).run C' _ bs.length (envOf bs) mm')
    rw [hb, ← hl]
    refine run_near hT ih p q _ as.length _ _ mm mm' ?_ hn hz hmm
    rw [← hwd, List.length_map, Nat.zero_add] at h3
    exact h3

end

theorem iter_more {u : A64Run.Fn} {ps : List Prog} {C : Calls} (k : Nat) : ∀ h as m r, iter u ps C k h as m = some r → iter u ps C (k + 1) h as m = some r := by
  induction k with
  | zero => intro h as m r hr; cases hr
  | succ k ih => exact fun h as m r hr => run_mono (Below.refl C) ih _ _ _ _ r hr

theorem iter_add {u : A64Run.Fn} {ps : List Prog} {C : Calls} (j : Nat) {k h : Nat} {as : List A64Run.Val} {m : A64Run.Mem} {r : BitVec u.sig.ret.bits}
    (hr : iter u ps C k h as m = some r) : iter u ps C (k + j) h as m = some r := by
  induction j with
  | zero => exact hr
  | succ j ih => exact iter_more _ _ _ _ _ ih

theorem ends_one {u : A64Run.Fn} {ps : List Prog} {C : Calls} {h : Nat} {as : List A64Run.Val} {m : A64Run.Mem} {r s : BitVec u.sig.ret.bits}
    (h1 : Ends u ps C h as m r) (h2 : Ends u ps C h as m s) : r = s := by
  obtain ⟨j, hj⟩ := h1
  obtain ⟨k, hk⟩ := h2
  have h3 := iter_add k hj
  have h4 := iter_add j hk
  rw [Nat.add_comm] at h4
  exact Option.some.inj (h3.symm.trans h4)

open Classical in
noncomputable def lim (u : A64Run.Fn) (ps : List Prog) (C : Calls) (as : List A64Run.Val) : Option (BitVec u.sig.ret.bits) :=
  if h : ∃ r, Ends u ps C 0 as noMem r then some h.choose else none

theorem lim_iff {u : A64Run.Fn} {ps : List Prog} {C : Calls} {as : List A64Run.Val} {r : BitVec u.sig.ret.bits} :
    lim u ps C as = some r ↔ Ends u ps C 0 as noMem r := by
  unfold lim
  constructor
  · intro h
    split at h
    · rename_i hx
      cases h
      exact hx.choose_spec
    · cases h
  · intro h
    rw [dite_eq_left ⟨r, h⟩]
    exact congrArg some (ends_one (Exists.choose_spec (⟨r, h⟩ : ∃ r, Ends u ps C 0 as noMem r)) h)

def MeetsF (W : World) (M : Module) (f : FnId) (g : Sig) (l : List Bool) (den : List A64Run.Val → Option (BitVec g.ret.bits)) : Prop :=
  ∃ d, MeetsK true W M f g d ∧ NearDen g l den d

def CalleesF (W : World) (M : Module) (gs : List FnId) (ls : List (List Bool)) (u : A64Run.Fn) (C : Calls) : Prop :=
  ∀ (g : Nat) (c : Callee) (q : FnId), u.callees[g]? = some c → gs[g]? = some q → MeetsF W M q c.sig (ls.getD g []) (denOf c C g)

section
variable {W : World} {M : Module} {f : FnId} {u : A64Run.Fn} {ps : List Prog} {C : Calls} {cert : Cert} {mk : Marks}

noncomputable def twin (F : Ir.Fixed) (D : Nat → (w : Width) → List A64Run.Val → Option (BitVec w.bits)) : Calls where
  t := fun w g as => if fbase ≤ g then irFop F w g as else (D g w as).getD 0
  p := fun w g as => D g w as

theorem pick_den (hg : CalleesF W M cert.gs mk.callees u C) (hlen : cert.gs.length = u.callees.length) (g : Nat) :
    ∃ D : (w : Width) → List A64Run.Val → Option (BitVec w.bits), ∀ c, u.callees[g]? = some c →
      (∀ q, cert.gs[g]? = some q → MeetsK true W M q c.sig (D c.sig.ret)) ∧ NearDen c.sig (mk.callees.getD g []) (denOf c C g) (D c.sig.ret) := by
  cases hc : u.callees[g]? with
  | none => exact ⟨fun _ _ => none, fun c h => by cases h⟩
  | some c =>
    have hlt : g < cert.gs.length := by rw [hlen]; exact (List.getElem?_eq_some_iff.1 hc).1
    obtain ⟨d, h1, h2⟩ := hg g c _ hc (List.getElem?_eq_getElem hlt)
    refine ⟨fun w as => if h : c.sig.ret = w then h ▸ d as else none, fun c' h => ?_⟩
    cases h
    have e : (fun as => if h : c.sig.ret = c.sig.ret then h ▸ d as else none) = d := by
      funext as
      exact dite_eq_left rfl
    refine ⟨fun q hq => ?_, ?_⟩
    · cases (List.getElem?_eq_getElem hlt).symm.trans hq
      show MeetsK true W M _ c.sig (fun as => if h : c.sig.ret = c.sig.ret then h ▸ d as else none)
      rw [e]
      exact h1
    · show NearDen c.sig _ _ (fun as => if h : c.sig.ret = c.sig.ret then h ▸ d as else none)
      rw [e]
      exact h2

theorem meetsF_of {F : Blocks u.sig.ret} (hO : FloatsOk M.tab.types W.toFixed) (hfo : A64Run.FloatOk C) (hu : u.check ps = true)
    (hc : checkF M f u ps cert mk = true) (he : Eqs u ps C F) (hl : Least u ps C F) (hg : CalleesF W M cert.gs mk.callees u C) :
    MeetsF W M f u.sig mk.loose fun as => F 0 as noMem := by
  unfold checkF markOk at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hc, h1, h2, h3, h3z, h4⟩ := hc
  have hlen := Nat.eq_of_beq_eq_true h1
  have hsmall := Nat.le_of_ble_eq_true h2
  have h3 := Nat.eq_of_beq_eq_true h3
  have hex : ∃ D : Nat → (w : Width) → List A64Run.Val → Option (BitVec w.bits), ∀ g c, u.callees[g]? = some c →
      (∀ q, cert.gs[g]? = some q → MeetsK true W M q c.sig (D g c.sig.ret)) ∧ NearDen c.sig (mk.callees.getD g []) (denOf c C g) (D g c.sig.ret) :=
    ⟨fun g => Classical.choose (pick_den hg hlen g), fun g => Classical.choose_spec (pick_den hg hlen g)⟩
  obtain ⟨D, hD⟩ := hex
  have same : ∀ g c, u.callees[g]? = some c → ∀ as, as.map A64Run.Val.wd = c.sig.args → denOf c (twin W.toFixed D) g as = D g c.sig.ret as := by
    intro g c hgc as hw
    have hlt : ¬ fbase ≤ g := by have := (List.getElem?_eq_some_iff.1 hgc).1; omega
    unfold denOf A64Run.calleeDen
    cases ht : c.total with
    | false => rfl
    | true =>
      show some (if fbase ≤ g then _ else _) = _
      rw [ite_eq_right hlt]
      have h5 := (hD g c hgc).2 as as hw (NearAll.refl _ _)
      unfold denOf A64Run.calleeDen at h5
      rw [ht] at h5
      obtain ⟨s, h6, _⟩ := NearO.some_left h5
      rw [h6]
      rfl
  have hT : Twin W M.tab.types u mk.callees C (twin W.toFixed D) := by
    refine ⟨hO, fun w g as h => ?_, fun w g as h => ite_eq_left h, fun g c hgc as bs hw hn => ?_⟩
    · obtain ⟨k, rfl⟩ : ∃ k, g = k + fbase := ⟨g - fbase, by omega⟩
      exact hfo w k as
    · rw [same g c hgc bs ((nearAll_wd hn).trans hw)]
      exact (hD g c hgc).2 as bs hw hn
  have hK : CalleesK true W M cert.gs u (twin W.toFixed D) := by
    intro g c q hgc hq as m hw
    have h5 := (hD g c hgc).1 q hq as m hw
    rw [same g c hgc as hw]
    exact h5
  refine ⟨lim u ps (twin W.toFixed D), meetsK_of (fun _ => ⟨hO, fun w g as h => ite_eq_left h⟩) hc hK fun as _ r => lim_iff, ?_⟩
  intro as bs hw hn
  have h0 := check_sig hc
  obtain ⟨n1, n2⟩ := nearAll_env hn
  have hw0 : (u.heads.map (·.params))[0]? = some u.sig.args := by
    rw [List.getElem?_map, List.getElem?_eq_getElem h0.1]
    have := h0.2
    unfold A64Run.paramsAt at this
    rw [List.getElem?_eq_getElem h0.1] at this
    exact congrArg some this
  have hq : ∃ q, mk.heads[0]? = some q ∧ q = bitsAt 0 mk.loose := by
    generalize mk.heads = hs at h3 h4
    cases hs with
    | nil =>
      have hp := (parts hc).len
      cases hh : u.heads with
      | nil => rw [hh] at h0; exact absurd h0.1 (Nat.lt_irrefl 0)
      | cons a t => rw [hh] at h4; cases h4
    | cons a t => exact ⟨a, rfl, h3⟩
  obtain ⟨q, hq1, rfl⟩ := hq
  have hz0 : mk.wide.zs.getD 0 [] = [] := by
    generalize mk.wide.zs = l at h3z
    cases l with
    | nil => rfl
    | cons a l => exact List.isEmpty_iff.1 h3z
  have step (k : Nat) := iter_near hT h4 k 0 _ _ as bs noMem noMem hq1 hw0 hw n1 (fun i => by
    rw [bitsAt_at]
    exact n2 i) (fun _ i => by rw [hz0]; exact zAt_ok (as := bs) (zs := []) (fun i _ => low0 _) i) (NearM.refl _ _)
  have hiff := ends_iff hu hc he hl as hw
  dsimp only
  cases hd : F 0 as noMem with
  | some r =>
    obtain ⟨k, hk⟩ := (hiff r).1 hd
    have h5 := step k
    rw [hk] at h5
    obtain ⟨s, h6, h7⟩ := h5.some_left
    rw [lim_iff.2 ⟨k, h6⟩]
    exact h7
  | none =>
    cases hb : lim u ps (twin W.toFixed D) bs with
    | none => trivial
    | some s =>
      obtain ⟨k, hk⟩ := lim_iff.1 hb
      have h5 := step k
      rw [hk] at h5
      cases ha : iter u ps C k 0 as noMem with
      | none => rw [ha] at h5; exact h5.elim
      | some r => exact absurd (((hiff r).2 ⟨k, ha⟩).symm.trans hd) nofun

theorem checkF_of (h1 : checkK true M f u ps cert = true)
    (h2 : markOk u ps cert.gs.length mk.callees mk.loose mk.heads mk.wide = true) : checkF M f u ps cert mk = true := by
  unfold checkF
  rw [h1, h2]
  rfl

theorem checkF_ir (hc : checkF M f u ps cert mk = true) : checkK true M f u ps cert = true := by
  unfold checkF at hc
  rw [Bool.and_eq_true] at hc
  exact hc.1

theorem irMeetsF_of {g : Sig} {l : List Bool} {den : List A64Run.Val → Option (BitVec g.ret.bits)} (h : MeetsF W M f g l den) : IrMeetsF W M f g l den := by
  obtain ⟨d, h1, h2⟩ := h
  intro as bs hw hn
  have h3 := h2 as bs hw hn
  have hwb := (nearAll_wd hn).trans hw
  refine ⟨fun r hr m => ?_, fun hx hd m => ?_⟩
  · rw [hr] at h3
    obtain ⟨s, h4, h5⟩ := h3.some_left
    refine ((h1 bs m hwb).1 s h4).mono ?_
    rintro _ _ ⟨rfl, rfl⟩
    exact ⟨⟨s, rfl, h5⟩, rfl⟩
  · rw [hd] at h3
    exact (h1 bs m hwb).2 hx h3.none_left

theorem sameF_of {F : Blocks u.sig.ret} {img : A64Run.Mem} {entry : BitVec 64} (hO : FloatsOk M.tab.types W.toFixed) (hfo : A64Run.FloatOk C)
    (hu : u.check ps = true) (hc : checkF M f u ps cert mk = true) (he : Eqs u ps C F) (hl : Least u ps C F) (hg : CalleesF W M cert.gs mk.callees u C)
    (hm : Meets img entry u.sig fun as => F 0 as noMem) : SameF W M f u.sig mk.loose img entry fun as => F 0 as noMem := by
  have hk : checkK true M f u ps cert = true := by
    unfold checkF at hc
    rw [Bool.and_eq_true] at hc
    exact hc.1
  exact ⟨typed_of (parts hk).typed, hm, irMeetsF_of (meetsF_of hO hfo hu hc he hl hg)⟩

theorem MeetsF.congr {g : Sig} {l : List Bool} {d d' : List A64Run.Val → Option (BitVec g.ret.bits)} (h : MeetsF W M f g l d)
    (he : A64Run.AllArgs g.args fun as => d as = d' as) : MeetsF W M f g l d' := by
  obtain ⟨e, h1, h2⟩ := h
  exact ⟨e, h1, fun as bs hw hn => (he.use hw) ▸ h2 as bs hw hn⟩

theorem calleesF_nil {gs : List FnId} {ls : List (List Bool)} (h : u.callees = []) : CalleesF W M gs ls u C := by
  intro g c q hc
  rw [h] at hc
  cases hc

def AllF (W : World) (M : Module) (C : Calls) : List Callee → List FnId → List (List Bool) → Nat → Prop
  | c :: cs, q :: qs, l :: ls, j => MeetsF W M q c.sig l (denOf c C j) ∧ AllF W M C cs qs ls (j + 1)
  | [], _, [], _ => True
  | _, [], _, _ => True
  | _, _, _, _ => False

theorem calleesF_of {gs : List FnId} {ls : List (List Bool)} (h : AllF W M C u.callees gs ls 0) : CalleesF W M gs ls u C := by
  have key (as : List Callee) (qs : List FnId) (ls : List (List Bool)) (j : Nat) (h : AllF W M C as qs ls j) (g : Nat) (c : Callee) (q : FnId)
      (hc : as[g]? = some c) (hq : qs[g]? = some q) : MeetsF W M q c.sig (ls.getD g []) (denOf c C (j + g)) := by
    induction as generalizing qs ls j g with
    | nil => cases hc
    | cons a t ih =>
      cases qs with
      | nil => cases hq
      | cons b qs =>
        cases ls with
        | nil => exact False.elim h
        | cons l ls =>
          cases g with
          | zero => cases hc; cases hq; exact h.1
          | succ g => rw [show j + (g + 1) = j + 1 + g by omega]; exact ih qs ls (j + 1) h.2 g hc hq
  intro g c q hc hq
  have := key u.callees gs ls 0 h g c q hc hq
  rwa [Nat.zero_add] at this

theorem NearR.refl (q : Cls) {w : Width} (r : BitVec w.bits) : NearR q w r r := by
  cases q <;> cases w <;> first | exact Near64.refl _ | rfl

theorem isOpen_false {q : Cls} (h : isOpen q = false) : q = .bits := by cases q <;> first | rfl | cases h

theorem nearAll_nil : ∀ {as bs : List A64Run.Val}, NearAll [] as bs → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by rw [NearV.eq h.1, nearAll_nil h.2]
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h

theorem meetsF_int {g : Sig} {d : List A64Run.Val → Option (BitVec g.ret.bits)} (hg : hasDbl g = false) (h : IrMeets W M f g d) : MeetsF W M f g [] d := by
  unfold hasDbl at hg
  rw [Bool.or_eq_false_iff] at hg
  have h1 : argK true g = argK false g := by
    show sigCls g = g.args.map fun _ => .bits
    have h2 : ∀ q ∈ sigCls g, q = .bits := fun q hq => isOpen_false (by
      cases hb : isOpen q with
      | false => rfl
      | true => exact absurd (List.any_eq_true.2 ⟨q, hq, hb⟩) (by rw [hg.2]; nofun))
    refine List.ext_getElem (by rw [List.length_map]; exact argK_len true g) fun i h3 h4 => ?_
    rw [List.getElem_map]
    exact h2 _ (List.getElem_mem h3)
  have h2 : resK true g = resK false g := by
    show resCls g = .bits
    unfold resCls
    rw [hg.1]
    exact ite_eq_right fun h => nomatch h.1
  refine ⟨d, ?_, fun as bs _ hn => ?_⟩
  · have h3 := meetsK_false.2 h
    unfold MeetsK at h3 ⊢
    rw [h1, h2]
    exact h3
  · cases nearAll_nil hn
    cases d as with
    | none => trivial
    | some r => exact NearR.refl _ r

def GivesB (W : World) (M : Module) (f : FnId) (g : Sig) (as : List A64Run.Val) (r : BitVec g.ret.bits) : Prop :=
  ∀ m, Spec W M f (encF g as) m fun v n => v = some (U r) ∧ n = m

theorem givesB_of {g : Sig} (hb : resCls g = .bits) {as : List A64Run.Val} {r : BitVec g.ret.bits} (h : GivesF W M f g as r) : GivesB W M f g as r := by
  intro m
  refine (h m).mono ?_
  rintro _ _ ⟨⟨q, rfl, h2⟩, rfl⟩
  rw [hb] at h2 ⊢
  have h2 : r = q := h2
  subst h2
  exact ⟨rfl, rfl⟩

def GivesC (W : World) (M : Module) (f : FnId) (g : Sig) (as : List A64Run.Val) (r : BitVec g.ret.bits) : Prop :=
  match resCls g with
  | .dbl => GivesF W M f g as r
  | .bits => GivesB W M f g as r

theorem gives_of {g : Sig} {as : List A64Run.Val} {r : BitVec g.ret.bits} (h : GivesF W M f g as r) : GivesC W M f g as r := by
  unfold GivesC
  split
  · exact h
  · rename_i hb; exact givesB_of hb h

theorem joined_F {l : List Bool} {img : A64Run.Mem} {entry : BitVec 64} {den : List A64Run.Val → Option (BitVec u.sig.ret.bits)} {s : A64.State}
    (h : SameF W M f u.sig l img entry den) (as : List A64Run.Val) (hp : A64Run.Pre img entry u.sig.depth s)
    (hw : as.map A64Run.Val.wd = u.sig.args) (ha : A64Run.ArgList s 0 as u.sig.locs) :
    (∀ r, den as = some r → A64Run.Returns u.sig.depth u.sig.keep u.sig.ret s r u.sig.fret ∧ GivesC W M f u.sig as r) ∧
    (u.sig.exact = true → den as = none → A64Run.Forever s ∧ ∀ m, Endless W M f (encF u.sig as) m) := by
  have k := joinedF_of h as hp hw (A64Run.args_of ha)
  exact ⟨fun r hr => ⟨(k.1 r hr).1, gives_of (k.1 r hr).2⟩, k.2⟩

theorem bytes_ir_F {l : List Bool} {img : A64Run.Mem} {entry : BitVec 64} {den : List A64Run.Val → Option (BitVec u.sig.ret.bits)} {s : A64.State}
    (h : SameF W M f u.sig l img entry den) (as : List A64Run.Val) (hp : A64Run.Pre img entry u.sig.depth s)
    (hw : as.map A64Run.Val.wd = u.sig.args) (ha : A64Run.ArgList s 0 as u.sig.locs) (hx : u.sig.exact = true) :
    (∃ r, A64Run.Returns u.sig.depth u.sig.keep u.sig.ret s r u.sig.fret ∧ GivesC W M f u.sig as r) ∨
    (A64Run.Forever s ∧ ∀ m, Endless W M f (encF u.sig as) m) := by
  have k := joined_F h as hp hw ha
  cases hd : den as with
  | some r => exact .inl ⟨r, k.1 r hd⟩
  | none => exact .inr (k.2 hx hd)

end

end A64Stave

#print axioms A64Stave.meetsF_of
#print axioms A64Stave.sameF_of
#print axioms A64Stave.joined_F
#print axioms A64Stave.bytes_ir_F
