import A64Stave.Frame
import A64Stave.FloatTerm
import A64Stave.Check

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Stave

open A64 (Width)
open A64Run (E Cnd Rhs Prog Env)
open Ir (Val IT Inst Term Opnd Tables Module Block Vid Bid FnId World Act)
open Ir.Code (Names Must Back Spec Callee wpInsts wpTerm wpAct At exactOp keyAt)

theorem K.of_eq {q : Ir.Key} {k : K} (h : K.of q = some k) : q = k.key := by
  unfold K.of at h
  split at h <;> cases h <;> rfl

theorem kOf_eq {B : Tables} {t : Option Ir.Ty} {k : K} (h : kOf B t = some k) : B.types.key (t.getD 0) = k.key := by
  unfold kOf at h
  cases t with
  | none => cases h
  | some t => exact K.of_eq h

def Halves (V : VE) (a b f : T) : Prop :=
  ∃ x : BitVec 64, a.den V = U (x.setWidth 32) ∧ b.den V = U ((x >>> 32).setWidth 32) ∧ f.den V = F64 x

theorem halfL_ok {V : VE} {a b f : T} (h : halfL a b = some f) : Halves V a b f := by
  unfold halfL at h
  split at h
  · rename_i n m
    obtain ⟨h1, h2⟩ := bif_some h
    cases h2
    rw [Bool.and_eq_true] at h1
    have h3 := Nat.blt_eq.mp h1.1
    have h4 := Nat.blt_eq.mp h1.2
    refine ⟨BitVec.ofNat 64 (m * 0x100000000 + n), ?_, ?_, F64_ofNat (by omega)⟩
    · show Val.int (n : Int) = Val.int _
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      congr 2
      omega
    · show Val.int (m : Int) = Val.int _
      rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      congr 2
      omega
  · exact halfF_ok _ _ h

theorem halfO_ok {V : VE} {a b : Option T} {f : T} (h : halfO a b = some f) : ∃ s t, a = some s ∧ b = some t ∧ Halves V s t f := by
  unfold halfO at h
  split at h
  · rename_i s t
    exact ⟨s, t, rfl, rfl, halfL_ok h⟩
  · cases h

theorem halfR_ok {V : VE} {f : T} {x : BitVec 64} (h : f.den V = F64 x) : (loR f).den V = U (x.setWidth 32) ∧ (hiR f).den V = U ((x >>> 32).setWidth 32) := by
  have low {t : T} {v : BitVec 64} (h : t.den V = U v) : (T.cast .u32 t).den V = U (v.setWidth 32) := by
    refine (show T.den V (T.cast .u32 t) = _ from castU_int (D := .nil) (V := V) defs_nil (k := .w) h).trans ?_
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat]
    rfl
  have h1 : (T.raw f).den V = U x := by show U (unF (f.den V)) = _; rw [h, unF_F64]
  exact ⟨low h1, low (shrN_ok (D := .nil) (V := V) defs_nil (w := .x) h1 (k := 32) (by decide))⟩

theorem at_two (a b : Option T) (Z : Cells) (j : Nat) : Cells.at (a :: b :: Z) (j + 2) = Cells.at Z j := rfl

theorem cells_two {V : VE} {size : Nat} {m m' : A64Run.Mem} {Z Z' : Cells} (hl : size = 4 * Z.length) (hc : CellsOk V m Z) {n : Nat} {x y : BitVec 32}
    (hw : ∀ k, 4 * k + 4 ≤ size → A64Run.ld32 m' (ad k) = if k = n then some x else if k = n + 1 then some y else A64Run.ld32 m (ad k))
    (hz : ∀ k t, Cells.at Z' k = some t → k < Z.length ∧ (k = n → t.den V = U x) ∧ (k = n + 1 → t.den V = U y) ∧
      (k ≠ n → k ≠ n + 1 → ∃ u, Cells.at Z k = some u ∧ t.den V = u.den V)) : CellsOk V m' Z' := by
  intro k t hk
  obtain ⟨h1, h2, h2', h3⟩ := hz k t hk
  have h4 := hw k (by omega)
  by_cases e : k = n
  · refine ⟨x, h2 e, fun x' hx => ?_⟩
    rw [h4, ite_eq_left e] at hx
    exact (Option.some.inj hx).symm
  · by_cases e' : k = n + 1
    · refine ⟨y, h2' e', fun x' hx => ?_⟩
      rw [h4, ite_eq_right e, ite_eq_left e'] at hx
      exact (Option.some.inj hx).symm
    · obtain ⟨u, h5, h6⟩ := h3 e e'
      obtain ⟨y, h7, h8⟩ := hc k u h5
      refine ⟨y, h6.trans h7, fun x' hx => h8 x' ?_⟩
      rw [h4, ite_eq_right e, ite_eq_right e'] at hx
      exact hx

section
variable {V : VE} {D : Defs} (hD : DefsOk V D) {i : T} {n : Nat}
include hD

theorem pickD_ok (hi : i.den V = .int (n : Int)) : ∀ (Z : Cells) {k : Nat} {t : T}, pickD D i k Z = some t → k ≤ n → 2 * n < 2 * k + Z.length →
    ∃ a b f, Cells.at Z (2 * (n - k)) = some a ∧ Cells.at Z (2 * (n - k) + 1) = some b ∧ Halves V a b f ∧ t.den V = f.den V
  | [], _, _, h, _, _ => by cases h
  | [_], _, _, h, _, _ => by cases h
  | a :: b :: Z, k, t, h, h1, h2 => by
    unfold pickD at h
    obtain ⟨f, h3, h4⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨s, s', rfl, rfl, h5⟩ := halfO_ok (V := V) h3
    simp only [List.length_cons] at h2
    split at h4
    · have : n = k := by simp only [List.length_nil] at h2; omega
      subst this
      cases h4
      rw [Nat.sub_self]
      exact ⟨s, s', f, rfl, rfl, h5, foldA_ok hD f⟩
    · obtain ⟨r, h6, rfl⟩ := Option.map_eq_some_iff.1 h4
      have hs := sel_ok hD (isIdx_ok hD hi k) (a := foldA D f) (b := r) (foldA_ok hD f) rfl
      by_cases hk : k = n
      · subst hk
        rw [Nat.sub_self]
        refine ⟨s, s', f, rfl, rfl, h5, hs.trans ?_⟩
        rw [decide_eq_true rfl]
        rfl
      · obtain ⟨a, b, g, h7, h8, h9, h10⟩ := pickD_ok hi _ h6 (by omega) (by simp only [List.length_cons] at *; omega)
        refine ⟨a, b, g, ?_, ?_, h9, hs.trans ?_⟩
        · rw [show 2 * (n - k) = 2 * (n - (k + 1)) + 2 by omega, at_two]
          exact h7
        · rw [show 2 * (n - k) + 1 = 2 * (n - (k + 1)) + 1 + 2 by omega, at_two]
          exact h8
        · rw [decide_eq_false hk]
          exact h10

omit hD in
theorem setD_length {x : T} : ∀ (Z : Cells) (k : Nat), (setD D i x k Z).length = Z.length
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: _ :: Z, k => congrArg (· + 2) (setD_length Z (k + 1))

theorem setD_ok {x : T} {v : BitVec 64} (hi : i.den V = .int (n : Int)) (hx : x.den V = F64 v) : ∀ (Z : Cells) {k q : Nat} {t : T}, Cells.at (setD D i x k Z) q = some t →
    q < Z.length ∧ (2 * k + q = 2 * n → t.den V = U (v.setWidth 32)) ∧ (2 * k + q = 2 * n + 1 → t.den V = U ((v >>> 32).setWidth 32)) ∧
      (2 * k + q ≠ 2 * n → 2 * k + q ≠ 2 * n + 1 → ∃ u, Cells.at Z q = some u ∧ t.den V = u.den V)
  | [], _, _, _, h => by cases h
  | [_], _, 0, _, h => by cases h
  | [_], _, _ + 1, _, h => by cases h
  | a :: b :: Z, k, q + 2, t, h => by
    have h1 : Cells.at (setD D i x (k + 1) Z) q = some t := h
    obtain ⟨h2, h3, h4, h5⟩ := setD_ok hi hx Z h1
    exact ⟨by simp only [List.length_cons]; omega, fun e => h3 (by omega), fun e => h4 (by omega), fun e e' => h5 (by omega) (by omega)⟩
  | a :: b :: Z, k, 0, t, h => by
    obtain ⟨g, h1, rfl⟩ := Option.map_eq_some_iff.1 (show Option.map loR _ = some t from h)
    obtain ⟨f, h2, rfl⟩ := Option.map_eq_some_iff.1 h1
    obtain ⟨s, s', rfl, rfl, y, h4, h5, h6⟩ := halfO_ok (V := V) h2
    have h7 := sel_ok hD (isIdx_ok hD hi k) hx ((foldA_ok hD f).trans h6)
    refine ⟨by simp only [List.length_cons]; omega, fun e => ?_, fun e => absurd e (by omega), fun e _ => ⟨s, rfl, ?_⟩⟩
    · rw [decide_eq_true (show k = n by omega)] at h7
      exact (halfR_ok h7).1
    · rw [decide_eq_false (show k ≠ n by omega)] at h7
      exact (halfR_ok h7).1.trans h4.symm
  | a :: b :: Z, k, 1, t, h => by
    obtain ⟨g, h1, rfl⟩ := Option.map_eq_some_iff.1 (show Option.map hiR _ = some t from h)
    obtain ⟨f, h2, rfl⟩ := Option.map_eq_some_iff.1 h1
    obtain ⟨s, s', rfl, rfl, y, h4, h5, h6⟩ := halfO_ok (V := V) h2
    have h7 := sel_ok hD (isIdx_ok hD hi k) hx ((foldA_ok hD f).trans h6)
    refine ⟨by simp only [List.length_cons]; omega, fun e => absurd e (by omega), fun e => ?_, fun _ e => ⟨s', rfl, ?_⟩⟩
    · rw [decide_eq_true (show k = n by omega)] at h7
      exact (halfR_ok h7).2
    · rw [decide_eq_false (show k ≠ n by omega)] at h7
      exact (halfR_ok h7).2.trans h5.symm

variable {ρ : Env} {S : MEnv} {size : Nat}

theorem spotD_ok (hS : MEnvOk V ρ S) {off : E} {sp : Spot} (hs : size ≤ 2 ^ 32) (h : spotD S D size off = some sp) :
    ∃ n, (off.ev ρ .x).toNat = 4 * (2 * n) ∧ (sp = .at (2 * n) ∨ ∃ i, sp = .dyn i ∧ i.den V = .int (n : Int)) := by
  unfold spotD at h
  split at h
  · rename_i o
    obtain ⟨h0, h⟩ := bif_some h
    cases h
    rw [Bool.and_eq_true] at h0
    have h1 := Nat.eq_of_beq_eq_true h0.1
    have h2 := Nat.le_of_ble_eq_true h0.2
    refine ⟨o / 8, ?_, .inl (congrArg _ (by omega))⟩
    show (BitVec.ofNat 64 o).toNat = _
    rw [BitVec.toNat_ofNat]
    omega
  · obtain ⟨h0, h⟩ := bif_some h
    obtain ⟨t, h1, rfl⟩ := Option.map_eq_some_iff.1 h
    have h2 := ((zE_ok hS off .x).of_le (Nat.le_of_ble_eq_true h0)).2
    have h4 := shrN_ok hD (w := .x) (xE_ok hD hS off .x t h1) (k := 3) (by decide)
    refine ⟨(off.ev ρ .x).toNat / 8, by omega, .inr ⟨_, rfl, h4.trans ?_⟩⟩
    rw [U, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem ldD_ok (hS : MEnvOk V ρ S) (hs : size ≤ 2 ^ 32) {m : A64Run.Mem} (hm : MemOk size m) {Z : Cells} (hl : size = 4 * Z.length) (hc : CellsOk V m Z)
    {w : Width} {off : E} {t : T} (h : ldD S D Z size w off = some t) {v : BitVec w.bits} (hv : A64Run.ldW m (off.ev ρ .x) w = some v) :
    t.den V = U v := by
  cases w with
  | w => cases h
  | x =>
    have join {n : Nat} {a b f : T} (h1 : (off.ev ρ .x).toNat = 4 * (2 * n)) (hn : 4 * (2 * n) < 2 ^ 32) (h2 : Cells.at Z (2 * n) = some a) (h3 : Cells.at Z (2 * n + 1) = some b)
        (h4 : Halves V a b f) : f.den V = F64 v := by
      obtain ⟨x, y, h5, h6, rfl⟩ := ld_x hv h1 hn
      obtain ⟨z, h7, h8, h9⟩ := h4
      obtain ⟨p, h10, h11⟩ := hc _ a h2
      obtain ⟨q, h12, h13⟩ := hc _ b h3
      have e1 : x = z.setWidth 32 := (h11 x h5).trans (U_inj64 (h10.symm.trans h7))
      have e2 : y = (z >>> 32).setWidth 32 := (h13 y h6).trans (U_inj64 (h12.symm.trans h8))
      rw [h9, e1, e2, A64Run.glue64]
    have raw {f : T} (h : f.den V = F64 v) : (T.raw f).den V = U v := by
      show U (unF (f.den V)) = _
      rw [h]
      exact congrArg U (unF_F64 v)
    unfold ldD at h
    dsimp only at h
    split at h
    · rename_i k hsp
      obtain ⟨f, h2, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨n, h1, h3 | ⟨i, h3, _⟩⟩ := spotD_ok hD hS hs hsp <;> cases h3
      obtain ⟨a, b, h4, h5, h6⟩ := halfO_ok (V := V) h2
      have := at_lt h4
      exact raw (join h1 (by omega) h4 h5 h6)
    · rename_i i hsp
      obtain ⟨f, h2, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨n, h1, h3 | ⟨i, h3, hi⟩⟩ := spotD_ok hD hS hs hsp <;> cases h3
      have hn := ld64_lt (o := off.ev ρ .x) hv hm h1
      obtain ⟨a, b, g, h4, h5, h6, h7⟩ := pickD_ok hD hi Z h2 (Nat.zero_le _) (by omega)
      rw [Nat.sub_zero] at h4 h5
      exact raw (h7.trans (join h1 (by omega) h4 h5 h6))
    · cases h

theorem stD_ok {Y : Ir.Types} (hO : FloatsOk Y V.F) (hS : MEnvOk V ρ S) (hs : size ≤ 2 ^ 32) {m m' : A64Run.Mem} (hm : MemOk size m) {Z Z' : Cells} (hl : size = 4 * Z.length)
    (hc : CellsOk V m Z) {w : Width} {off e : E} (h : stD S D Z size w off e = some Z')
    (hv : A64Run.stW size m (off.ev ρ .x) w (e.ev ρ w) = some m') : MemOk size m' ∧ size = 4 * Z'.length ∧ CellsOk V m' Z' := by
  refine ⟨st_mem hv hs hm, ?_⟩
  cases w with
  | w => cases h
  | x =>
    unfold stD at h
    dsimp only at h
    split at h
    · rename_i k t hsp ht
      cases h
      obtain ⟨n, h1, h3 | ⟨i, h3, _⟩⟩ := spotD_ok hD hS hs hsp <;> cases h3
      obtain ⟨h4, h5⟩ := halfR_ok (argF_ok hD hO (xE_ok hD hS e .x t ht))
      refine ⟨by rw [put_length, put_length]; exact hl, cells_two hl hc (fun q hq => st_x hv hs h1 hq) fun q u hq => ?_⟩
      have h6 := at_lt hq
      rw [put_length, put_length] at h6
      refine ⟨h6, fun e => ?_, fun e => ?_, fun e e' => ?_⟩ <;> rcases at_put hq with ⟨h7, h8⟩ | ⟨h7, h8⟩
      · omega
      · rcases at_put h8 with ⟨_, h9⟩ | ⟨h9, _⟩
        · rw [h9]; exact h4
        · exact absurd e h9
      · rw [h8]; exact h5
      · exact absurd e h7
      · exact absurd h7 e'
      · rcases at_put h8 with ⟨h9, _⟩ | ⟨_, h9⟩
        · exact absurd h9 e
        · exact ⟨u, h9, rfl⟩
    · rename_i i t hsp ht
      cases h
      obtain ⟨n, h1, h3 | ⟨i, h3, hi⟩⟩ := spotD_ok hD hS hs hsp <;> cases h3
      refine ⟨by rw [setD_length]; exact hl, cells_two hl hc (fun q hq => st_x hv hs h1 hq) fun q u hq => ?_⟩
      obtain ⟨h4, h5, h6, h7⟩ := setD_ok hD hi (argF_ok hD hO (xE_ok hD hS e .x t ht)) Z hq
      simp only [Nat.mul_zero, Nat.zero_add] at h5 h6 h7
      exact ⟨h4, h5, h6, h7⟩
    · cases h

end

def IOk (V : VE) (e : Names) (I : IEnv) : Prop := ∀ v t, IEnv.get I v = some t → e.val v = t.den V

section
variable {F : Ir.Fixed} {B : Tables} {V : VE} {e : Names} {I : IEnv} {D : Defs} (hD : DefsOk V D) (hI : IOk V e I)
include hD hI

theorem opndT_ok {o : Opnd} {t : T} (h : opndT B D I o = some t) : e.opnd F B o = t.den V := by
  unfold opndT at h
  split at h
  · obtain ⟨u, h1, rfl⟩ := Option.map_eq_some_iff.1 h
    exact (hI _ _ h1).trans (foldC_ok hD u).symm
  · rw [Option.map_eq_some_iff] at h
    obtain ⟨k, h1, rfl⟩ := h
    show (B.types.key _).val _ = _
    rw [K.of_eq h1]
    exact (lit_den _ _).symm
  · cases h; rfl
  · cases h

theorem opndsT_ok : ∀ {os : List Opnd} {ts : List T}, opndsT B D I os = some ts → os.map (e.opnd F B) = ts.map (T.den V)
  | [], ts, h => by cases h; rfl
  | o :: os, ts, h => by
    simp only [opndsT, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨t, h1, ts, h2, rfl⟩ := h
    rw [List.map_cons, List.map_cons, opndT_ok hD hI h1, opndsT_ok h2]

omit hD hI in
theorem IOk.put (hI : IOk V e I) {v : Val} {r : Vid} (o : Option T) (h : ∀ t, o = some t → v = t.den V) : IOk V ((r, v) :: e) (I.put r o) := by
  intro i u hu
  unfold Names.val
  by_cases hr : r = i
  · subst hr
    rw [IEnv.get_self] at hu
    rw [ite_eq_left rfl]
    exact h u hu
  · rw [IEnv.get_ne _ _ hr] at hu
    rw [ite_eq_right hr]
    exact hI i u hu

omit hD in
theorem IOk.set {v : Val} {t : T} {r : Vid} (h : v = t.den V) : IOk V ((r, v) :: e) (I.put r (some t)) :=
  hI.put _ fun _ e => by cases e; exact h

omit hD hI in
theorem IOk.bind : ∀ {ps : List (Vid × Ir.Ty)} {ts : List T} {e : Names} {I : IEnv}, IOk V e I →
    IOk V (Names.bind ps (ts.map (T.den V)) e) (bindT ps ts I)
  | [], _, _, _, h => h
  | _ :: _, [], _, _, h => h
  | p :: ps, t :: ts, e, I, h => IOk.bind (ps := ps) (ts := ts) (e := (p.1, t.den V) :: e) (I := I.put p.1 (some t)) (IOk.set h rfl)

end

section

theorem IOk.bindO {F : Ir.Fixed} {B : Tables} {V : VE} {e₀ : Names} {J : IEnv} (hJ : IOk V e₀ J) :
    ∀ {ps : List (Vid × Ir.Ty)} {os : List Opnd} {e : Names} {I : IEnv}, IOk V e I →
      IOk V (Names.bind ps (os.map (e₀.opnd F B)) e) (bindO B J ps os I)
  | [], _, _, _, h => h
  | _ :: _, [], _, _, h => h
  | _ :: ps, _ :: os, _, _, h => IOk.bindO hJ (ps := ps) (os := os) (h.put _ fun _ ho => opndT_ok defs_nil hJ ho)

end

section
variable {V : VE}

theorem ranged_un {w : Width} {a : T} (h : ranged (un w) a = true) : ∃ y : BitVec w.bits, a.den V = U y := by
  unfold ranged at h
  split at h
  · rename_i k z
    rw [Bool.and_eq_true] at h
    cases K.id_inj h.1
    refine ⟨BitVec.ofInt w.bits z, ?_⟩
    have h2 := h.2
    show Val.int z = _
    rw [U, ← wrapU]
    rw [un_key] at h2
    unfold IT.fits IT.lo IT.hi at h2
    unfold IT.wrap IT.rep
    cases w <;> simp only [Width.bits, Bool.false_eq_true, false_and, ite_false, Bool.and_eq_true, decide_eq_true_eq] at * <;> congr 1 <;> omega
  · rename_i w' i
    cases w <;> cases w' <;> first | exact ⟨_, rfl⟩ | exact absurd h (by decide)
  · rename_i k a
    cases K.id_inj h
    refine ⟨BitVec.ofInt w.bits (a.den V).toInt, ?_⟩
    show (un w).key.val ((un w).key.it.wrap (a.den V).toInt) = _
    rw [un_val, un_key, wrapU]
    rfl
  · cases h

theorem ranged_sg {w : Width} {a : T} (h : ranged (sg w) a = true) : ∃ y : BitVec w.bits, a.den V = I y := by
  unfold ranged at h
  split at h
  · rename_i k z
    rw [Bool.and_eq_true] at h
    cases K.id_inj h.1
    refine ⟨BitVec.ofInt w.bits z, ?_⟩
    have h2 := h.2
    show Val.int z = _
    rw [I, ← wrapS]
    rw [sg_key] at h2
    unfold IT.fits IT.lo IT.hi at h2
    unfold IT.wrap IT.rep
    cases w <;> simp only [Width.bits, true_and, ite_true, Bool.and_eq_true, decide_eq_true_eq] at * <;> congr 1 <;> split <;> omega
  · rename_i w' i
    cases w <;> cases w' <;> exact absurd h (by decide)
  · rename_i k a
    cases K.id_inj h
    refine ⟨BitVec.ofInt w.bits (a.den V).toInt, ?_⟩
    show (sg w).key.val ((sg w).key.it.wrap (a.den V).toInt) = _
    rw [sg_val, sg_key, wrapS]
    rfl
  · cases h

theorem K.val_int (k : K) (z : Int) (h : z = 0 ∨ z = 1) : (k.key.val z).toInt = z := by
  rcases h with rfl | rfl <;> cases k <;> rfl

theorem K.val_same (k : K) (z : Int) (h : z = 0 ∨ z = 1) (a : Int) : (Val.int a).same (k.key.val z) = (a == z) := by
  rcases h with rfl | rfl <;> cases k <;> rfl

theorem isEq0_ok {w : Width} {b z : T} {y : BitVec w.bits} (hb : b.den V = U y) (h : isEq0 b z = true) : z.den V = .bool (y == 0#w.bits) := by
  unfold isEq0 at h
  split at h
  · rename_i x k
    cases T.beq_eq h
    show Val.bool ((b.den V).same (k.key.val 0)) = _
    rw [hb, U, K.val_same k 0 (.inl rfl)]
    congr 1
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.zero_mod]
    omega
  · cases h

theorem isTrue_sel {c a b : T} {p : Bool} (hc : c.den V = .bool p) : (T.sel c a b).den V = if p then a.den V else b.den V := by
  show (if (c.den V).isTrue then a.den V else b.den V) = _
  rw [hc]
  rfl

theorem safeU_ok {w : Width} {b : T} (h : safeU w b = true) : ∃ y : BitVec w.bits, y ≠ 0#w.bits ∧ (b.den V).toInt = (y.toNat : Int) := by
  unfold safeU at h
  split at h
  · rename_i k j
    obtain ⟨y, hy⟩ := ranged_un (V := V) h
    refine ⟨y, ?_, by rw [hy]; rfl⟩
    rintro rfl
    have : (T.lit k (.ofNat (j + 1))).den V = U (0#w.bits) := hy
    cases k <;> simp [T.den, K.key, Ir.Key.val, U] at this <;> omega
  · rename_i z k x
    rw [Bool.and_eq_true] at h
    obtain ⟨y, hy⟩ := ranged_un (V := V) h.1
    have hz := isEq0_ok hy h.2
    rw [isTrue_sel hz]
    by_cases h0 : y = 0#w.bits
    · refine ⟨1#w.bits, by cases w <;> decide, ?_⟩
      rw [beq_iff_eq.mpr h0, ite_eq_left rfl]
      show (k.key.val 1).toInt = _
      rw [K.val_int k 1 (.inr rfl)]
      cases w <;> rfl
    · refine ⟨y, h0, ?_⟩
      rw [beq_eq_false_iff_ne.mpr h0, ite_eq_right Bool.false_ne_true, hy]
      rfl
  · cases h

theorem safeS_ok {w : Width} {b : T} (h : safeS w b = true) :
    ∃ y : BitVec w.bits, y ≠ 0#w.bits ∧ y ≠ BitVec.allOnes w.bits ∧ (b.den V).toInt = y.toInt := by
  unfold safeS at h
  split at h
  · rename_i z n k k' x
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    cases K.id_inj h1
    cases T.beq_eq h4
    obtain ⟨y, hy⟩ := ranged_un (V := V) h2
    have hz := isEq0_ok hy h3
    have hn : (T.tot .eq .bool x (lit (un w) (Int.ofNat (2 ^ w.bits - 1)))).den V = .bool (y == BitVec.allOnes w.bits) :=
      (foldEq_ok _).symm.trans (isM_ok defs_nil hy)
    have ho : (T.tot .or .bool z (T.tot .eq .bool x (lit (un w) (Int.ofNat (2 ^ w.bits - 1))))).den V =
        .bool (y == 0#w.bits || y == BitVec.allOnes w.bits) := by
      show O.run .or K.bool.key (z.den V) ((T.tot .eq .bool x (lit (un w) (Int.ofNat (2 ^ w.bits - 1)))).den V) = _
      rw [hz, hn]
      cases y == 0#w.bits <;> cases y == BitVec.allOnes w.bits <;> rfl
    rw [isTrue_sel ho]
    by_cases h0 : y = 0#w.bits ∨ y = BitVec.allOnes w.bits
    · refine ⟨1#w.bits, by cases w <;> decide, by cases w <;> decide, ?_⟩
      have : (y == 0#w.bits || y == BitVec.allOnes w.bits) = true := by simpa using h0
      rw [this, ite_eq_left rfl]
      show (k.key.val 1).toInt = _
      rw [K.val_int k 1 (.inr rfl)]
      cases w <;> rfl
    · refine ⟨y, fun e => h0 (.inl e), fun e => h0 (.inr e), ?_⟩
      have : (y == 0#w.bits || y == BitVec.allOnes w.bits) = false := by simpa using h0
      have hs : (T.cast (sg w) x).den V = I y := signed_ok defs_nil hy
      rw [this, ite_eq_right Bool.false_ne_true, hs]
      rfl
  · rename_i k j
    obtain ⟨y, hy⟩ := ranged_sg (V := V) h
    have h1 : (Val.int (Int.ofNat (j + 1))) = I y := by
      rw [← hy]
      have h2 := h
      unfold ranged at h2
      rw [Bool.and_eq_true] at h2
      cases K.id_inj h2.1
      rfl
    have h2 : (j : Int) + 1 = y.toInt := Val.int.inj h1
    refine ⟨y, ?_, ?_, by rw [hy]; rfl⟩
    · rintro rfl
      rw [BitVec.toInt_zero] at h2
      omega
    · rintro rfl
      have : (BitVec.allOnes w.bits).toInt = -1 := by cases w <;> decide
      omega
  · rename_i k j
    obtain ⟨y, hy⟩ := ranged_sg (V := V) h
    have h1 : (Val.int (Int.negSucc (j + 1))) = I y := by
      rw [← hy]
      have h2 := h
      unfold ranged at h2
      rw [Bool.and_eq_true] at h2
      cases K.id_inj h2.1
      rfl
    have h2 : Int.negSucc (j + 1) = y.toInt := Val.int.inj h1
    rw [Int.negSucc_eq] at h2
    refine ⟨y, ?_, ?_, by rw [hy]; rfl⟩
    · rintro rfl
      rw [BitVec.toInt_zero] at h2
      omega
    · rintro rfl
      have : (BitVec.allOnes w.bits).toInt = -1 := by cases w <;> decide
      omega
  · cases h

theorem safe_ok {k : K} {a b : T} (h : safe k a b = true) : ∃ z, Ir.Arith.run k.key.it .div (a.den V).toInt (b.den V).toInt = .ok z := by
  have u (w : Width) (h : (ranged (un w) a && safeU w b) = true) : ∃ z, Ir.Arith.run (un w).key.it .div (a.den V).toInt (b.den V).toInt = .ok z := by
    rw [Bool.and_eq_true] at h
    obtain ⟨x, hx⟩ := ranged_un (V := V) h.1
    obtain ⟨y, h0, hy⟩ := safeU_ok (V := V) h.2
    rw [hx, hy, un_key]
    exact ⟨_, runU x y h0⟩
  have s (w : Width) (h : (ranged (sg w) a && safeS w b) = true) : ∃ z, Ir.Arith.run (sg w).key.it .div (a.den V).toInt (b.den V).toInt = .ok z := by
    rw [Bool.and_eq_true] at h
    obtain ⟨x, hx⟩ := ranged_sg (V := V) h.1
    obtain ⟨y, h0, h1, hy⟩ := safeS_ok (V := V) h.2
    rw [hx, hy, sg_key]
    exact ⟨_, runS x y h0 h1⟩
  cases k
  · exact u .w h
  · exact u .x h
  · exact s .w h
  · exact s .x h
  · cases h

end

theorem O.of_eq {o : Ir.Total} {p : O} (h : O.of o = some p) : o = p.tot := by
  unfold O.of at h
  split at h <;> cases h <;> rfl

theorem O.run_eq (T : Ir.Types) (t u : Ir.Ty) (o : O) (a b : Val) : Ir.Total.run T t u o.tot a b = o.run (T.key t) a b := by
  cases o <;> rfl

theorem cast_eq {T : Ir.Types} {t : Ir.Ty} {k : K} (h : T.key t = k.key) (v : Val) :
    Ir.Cast.run T t .exact v = k.key.val (k.key.it.wrap v.toInt) ∧ Ir.Cast.run T t .wrap v = k.key.val (k.key.it.wrap v.toInt) := by
  unfold Ir.Cast.run
  rw [h]
  cases k <;> exact ⟨rfl, rfl⟩

theorem key_zero (k : Ir.Key) : (k.val 0).toInt = 0 := by
  cases k <;> rfl

theorem act_get0 {F : Ir.Fixed} {B : Tables} {m : Ir.Mem} {fill : Ir.Raw} {ty : Option Ir.Ty} {tys : List (Option Ir.Ty)} {x v : Val} {xs : List Val}
    (h : v.toInt = 0) : Ir.act F B m fill .get ty tys [.agg (x :: xs), v] = .val (some x) m := by
  show (match (x :: xs)[v.toInt.toNat]? with | some v => Act.val (some v) m | none => .trap .bounds) = _
  rw [h]
  rfl

theorem isI64_eq {k : Ir.Key} (h : isI64 k = true) : k = kI := by
  unfold isI64 at h
  split at h
  · rfl
  · cases h

theorem isU64_eq {k : Ir.Key} (h : isU64 k = true) : k = .int false .w64 := by
  unfold isU64 at h
  split at h
  · rfl
  · cases h

theorem plain_int {k : Ir.Key} (h : isI64 k.plain = true) : k.val 0 = .int 0 := by
  cases k <;> first | rfl | exact absurd h (by decide) | (cases h)

structure FI.Fits (op : Ir.Op) (k : Ir.Key) (ks : List Ir.Key) (i : FI) : Prop where
  op : op = i.op
  keys : k :: ks = i.keys
  len : ks.length = i.arity

theorem FI.of_ok {op : Ir.Op} {k : Ir.Key} {ks : List Ir.Key} {i : FI} (h : FI.of op k ks = some i) : FI.Fits op k ks i := by
  unfold FI.of at h
  split at h
  · obtain ⟨q, e⟩ := bif_some h
    clear h
    rw [Bool.and_eq_true] at q
    cases e; cases isF64_eq q.1; cases isF64_eq q.2; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨q, e⟩ := bif_some h
    clear h
    simp only [Bool.and_eq_true] at q
    cases e; cases isF64_eq q.1; cases isF64_eq q.2.1; cases isF64_eq q.2.2; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨q, e⟩ := bif_some h
    clear h
    simp only [Bool.and_eq_true] at q
    cases e; cases isF64_eq q.1; cases isF64_eq q.2.1; cases isF64_eq q.2.2; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨q, e⟩ := bif_some h
    clear h
    simp only [Bool.and_eq_true] at q
    cases e; cases isF64_eq q.1; cases isF64_eq q.2.1; cases isF64_eq q.2.2; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨q, e⟩ := bif_some h
    clear h
    simp only [Bool.and_eq_true] at q
    cases e; cases isF64_eq q.1; cases isF64_eq q.2.1; cases isF64_eq q.2.2; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨q, e⟩ := bif_some h
    clear h
    rw [Bool.and_eq_true] at q
    cases e; cases isF64_eq q.1; cases isF64_eq q.2; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨q, e⟩ := bif_some h
    clear h
    simp only [Bool.and_eq_true] at q
    cases e; cases isF64_eq q.1; cases isF64_eq q.2.1; cases isF64_eq q.2.2.1; cases isF64_eq q.2.2.2; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨q, e⟩ := bif_some h
    clear h
    rw [Bool.and_eq_true] at q
    cases isF64_eq q.1; cases isF64_eq q.2
    split at e <;> cases e <;> exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨q, e⟩ := bif_some h
    clear h
    rw [Bool.and_eq_true] at q
    cases e; cases isF64_eq q.1; cases isI64_eq q.2; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨q, e⟩ := bif_some h
    clear h
    rw [Bool.and_eq_true] at q
    cases e; cases isF64_eq q.1; cases isI64_eq q.2; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨q, e⟩ := bif_some h
    clear h
    cases isF64_eq q
    split at e <;> cases e <;> exact ⟨rfl, rfl, rfl⟩
  · cases h

theorem load_read {B : Ir.Types} {t : Ir.Ty} {i : FI} (h : B.key t = i.out) (r : Ir.Raw) : B.load t r = readK i.out r := by
  show Ir.Types.decode B (B.keys.size + 1) t r 0 = _
  unfold Ir.Types.decode
  rw [h]
  cases i <;> try rfl
  rename_i s w
  cases w <;> rfl

theorem act_lanes {F : Ir.Fixed} {B : Tables} {m : Ir.Mem} {fill : Ir.Raw} {op : Ir.Op} {ty : Option Ir.Ty} {tys : List (Option Ir.Ty)} {as : List Val}
    (h : exactOp B op ty tys = false) (ht : op.mayTrap = false) : Ir.act F B m fill op ty tys as =
      .val (some (B.types.load (ty.getD 0) (F.pure op (B.types.key (ty.getD 0) :: (Ir.Code.keys B tys).map Ir.Key.plain) as))) m := by
  have hp : B.types.param op (ty.getD 0) (Ir.Code.keys B tys) = true := by
    unfold exactOp at h
    rw [Bool.not_eq_false'] at h
    exact h
  refine (ite_eq_left hp).trans ?_
  unfold Ir.Fixed.lanes
  dsimp only
  rw [ht]
  rfl

theorem load_vec {B : Ir.Types} {t u n : Nat} (h : B.key t = .vec u n) (hs : (B.lay t).size = 16) (r : Ir.Raw) : B.load t r = .bits (r.at 0 16) := by
  show Ir.Types.decode B (B.keys.size + 1) t r 0 = _
  unfold Ir.Types.decode
  rw [h]
  dsimp only
  rw [hs]

theorem vec2_ok {B : Tables} {t u : Nat} (h : vec2 B t = some u) : B.types.key t = .vec u 2 ∧ (B.types.lay t).size = 16 := by
  unfold vec2 at h
  split at h
  · rename_i u' n hk
    obtain ⟨q, e⟩ := bif_some h
    clear h
    rw [Bool.and_eq_true] at q
    cases e
    cases Nat.eq_of_beq_eq_true q.1
    exact ⟨hk, Nat.eq_of_beq_eq_true q.2⟩
  · cases h

theorem valV_ok {B : Tables} {V : VE} {e : Names} {I : IEnv} {D : Defs} (hD : DefsOk V D) (hI : IOk V e I) (hO : FloatsOk B.types V.F) {i : Inst} {t : T}
    (hx : exactOp B i.op i.ty i.tys = false) (h : valV B D I i = some t) (m : Ir.Mem) (fill : Ir.Raw) :
    i.op ≠ .slot ∧ Ir.act V.F B m fill i.op i.ty i.tys (i.args.map (e.opnd V.F B)) = .val (some (t.den V)) m := by
  obtain ⟨res, op, ty, args, tys, site⟩ := i
  unfold valV at h
  split at h
  · rename_i s a h1 h2 h3
    dsimp only at h1 h2 h3 hx h ⊢
    subst h1 h2 h3
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨p, h4, u, h5, h6⟩ := h
    obtain ⟨k1, k2⟩ := vec2_ok h5
    refine ⟨nofun, ?_⟩
    rw [act_lanes hx rfl, load_vec k1 k2, List.map_cons, List.map_nil, opndT_ok hD hI h4, k1]
    cases hf : isF64 (B.types.key s) <;> rw [hf] at h6
    · obtain ⟨h7, h8⟩ := bif_some h6
      cases h8
      show Ir.Act.val (some (.bits ((V.F.pure _ [_, (B.types.key s).plain] _).at 0 16))) m = _
      rw [isU64_eq h7]
      rfl
    · cases h6
      show Ir.Act.val (some (.bits ((V.F.pure _ [_, (B.types.key s).plain] _).at 0 16))) m = _
      rw [isF64_eq hf]
      rfl
  · rename_i s a h1 h2 h3
    dsimp only at h1 h2 h3 hx h ⊢
    subst h1 h2 h3
    split at h
    · rename_i t0 k p u t' h4 h5 h6
      obtain ⟨h7, h8⟩ := bif_some h
      cases h8
      cases Nat.eq_of_beq_eq_true h7
      obtain ⟨k1, k2⟩ := vec2_ok h5
      obtain ⟨k3, k4⟩ := vec2_ok h6
      refine ⟨nofun, ?_⟩
      rw [act_lanes hx rfl, load_vec k1 k2, List.map_cons, List.map_nil, opndT_ok hD hI h4, k1]
      show Ir.Act.val (some (.bits ((V.F.pure _ [_, (B.types.key s).plain] _).at 0 16))) m = _
      rw [k3]
      rfl
    · cases h
  · rename_i s j a j' h1 h2 h3
    dsimp only at h1 h2 h3 hx h ⊢
    subst h1 h2 h3
    split at h
    · rename_i t0 u p u' h4 h5
      obtain ⟨h7, h8⟩ := bif_some h
      cases h8
      simp only [Bool.and_eq_true] at h7
      obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := h7
      cases Nat.eq_of_beq_eq_true c1
      obtain ⟨k1, _⟩ := vec2_ok h5
      obtain ⟨x, hx'⟩ := isF_ok (V := V) c2
      refine ⟨nofun, ?_⟩
      have hl : ∀ r, B.types.load (ty.getD 0) r = U (dOut r) := fun r => (load_read (i := .sat false .x) (isU64_eq c3) r).trans (read_ux r)
      rw [act_lanes hx rfl, hl, List.map_cons, List.map_cons, List.map_nil, opndT_ok hD hI h4]
      show Ir.Act.val (some (U (dOut (V.F.pure _ [B.types.key (ty.getD 0), (B.types.key s).plain, (B.types.key j).plain] [_, (B.types.key j').val 0])))) m = _
      rw [isU64_eq c3, k1, isI64_eq c6, plain_int c7]
      show Ir.Act.val (some (U (dOut (V.F.pure _ _ [.bits ((V.F.pure _ _ [.bits ((V.F.pure _ _ [p.den V]).at 0 16)]).at 0 16), _])))) m = .val (some ((rawT p).den V)) m
      rw [rawT_ok _ c2, show (T.raw p).den V = U (unF (p.den V)) from rfl, hx', unF_F64]
      exact congrArg (fun v => Ir.Act.val (some (U v)) m) (hO.bitsTo t0 u (isF64_eq c5) (isU64_eq c4) x)
    · rename_i t0 u p u' h4 h5
      obtain ⟨h7, h8⟩ := bif_some h
      cases h8
      simp only [Bool.and_eq_true] at h7
      obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := h7
      cases Nat.eq_of_beq_eq_true c1
      obtain ⟨k1, _⟩ := vec2_ok h5
      obtain ⟨x, hx'⟩ := ranged_un (V := V) (w := .x) c2
      refine ⟨nofun, ?_⟩
      have hl : ∀ r, B.types.load (ty.getD 0) r = F64 (dOut r) := fun r => (load_read (i := .add) (isF64_eq c3) r).trans (bits_F64 r)
      rw [act_lanes hx rfl, hl, List.map_cons, List.map_cons, List.map_nil, opndT_ok hD hI h4]
      show Ir.Act.val (some (F64 (dOut (V.F.pure _ [B.types.key (ty.getD 0), (B.types.key s).plain, (B.types.key j).plain] [_, (B.types.key j').val 0])))) m = _
      rw [isF64_eq c3, k1, isI64_eq c6, plain_int c7]
      show Ir.Act.val (some (F64 (dOut (V.F.pure _ _ [.bits ((V.F.pure _ _ [.bits ((V.F.pure _ _ [p.den V]).at 0 16)]).at 0 16), _])))) m =
        .val (some ((argF D p).den V)) m
      rw [hx', argF_ok hD hO hx']
      exact congrArg (fun v => Ir.Act.val (some (F64 v)) m) (hO.bitsOf u t0 (isF64_eq c4) (isU64_eq c5) x)
    · cases h
  · cases h

theorem valF_ok {fl : Bool} {B : Tables} {V : VE} {e : Names} {I : IEnv} {D : Defs} (hI : IOk V e I) (hD : DefsOk V D)
    (hO : fl = true → FloatsOk B.types V.F) {i : Inst} {t : T} (hx : exactOp B i.op i.ty i.tys = false) (h : valF fl B D I i = .ok t)
    (m : Ir.Mem) (fill : Ir.Raw) :
    i.op ≠ .slot ∧ Ir.act V.F B m fill i.op i.ty i.tys (i.args.map (e.opnd V.F B)) = .val (some (t.den V)) m := by
  unfold valF at h
  split at h
  · rename_i f hf
    obtain ⟨h1, h2, h3⟩ := FI.of_ok hf
    split at h
    · rename_i ts ht
      cases hl : Nat.beq ts.length f.arity <;> rw [hl] at h <;> cases h
      have hl := Nat.eq_of_beq_eq_true hl
      have ho : B.types.key (i.ty.getD 0) = f.out := by
        unfold FI.out
        rw [← h2]
        rfl
      have hm : i.op.mayTrap = false := by rw [h1]; cases f <;> rfl
      refine ⟨by rw [h1]; cases f <;> nofun, ?_⟩
      have hi (t : T) : (inf fl t).den V = t.den V := by
        cases fl with
        | false => rfl
        | true => exact infT_ok (hO rfl) t
      rw [act_lanes hx hm, load_read ho, hi, fold_ok hD, h2, opndsT_ok hD hI ht]
      show Ir.Act.val (some (readK f.out (V.F.pure i.op f.keys (ts.map (T.den V))))) m =
        .val (some (readK f.out (V.F.pure f.op f.keys (List.take f.arity [_, _, _])))) m
      rw [h1]
      congr 4
      have ha : f.arity = 1 ∨ f.arity = 2 ∨ f.arity = 3 := by cases f <;> simp [FI.arity]
      rcases ha with ha | ha | ha <;> rw [ha] at hl ⊢
      · match ts, hl with
        | [a], _ => rfl
      · match ts, hl with
        | [a, b], _ => rfl
      · match ts, hl with
        | [a, b, c], _ => rfl
    · cases h
  · split at h
    · rename_i u hu
      cases h
      obtain ⟨h1, h2⟩ := bif_some hu
      have h3 := valV_ok hD hI (hO h1) hx h2 m fill
      rw [fold_ok hD]
      exact h3
    · cases h

theorem valT_ok {fl : Bool} {F : Ir.Fixed} {B : Tables} {V : VE} {e : Names} {I : IEnv} {D : Defs} (hF : V.F = F) (hI : IOk V e I) (hD : DefsOk V D)
    (hO : fl = true → FloatsOk B.types V.F) {i : Inst} {t : T} (h : valT fl B D I i = .ok t) (m : Ir.Mem) (fill : Ir.Raw) :
    i.op ≠ .slot ∧ Ir.act F B m fill i.op i.ty i.tys (i.args.map (e.opnd F B)) = .val (some (t.den V)) m := by
  subst hF
  obtain ⟨res, op, ty, args, tys, site⟩ := i
  unfold valT at h
  cases he : exactOp B op ty tys with
  | false => rw [he] at h; exact valF_ok hI hD hO he h m fill
  | true =>
    rw [he] at h
    dsimp only [Bool.cond_true] at h
    split at h
    · split at h
      · split at h
        · rename_i a b _ _ _ k p q h1 h2 h3 _ l hw
          cases h
          refine ⟨nofun, ?_⟩
          simp only [List.map_cons, List.map_nil]
          rw [Ir.Code.act_total he]
          simp only [List.getD_cons_zero, List.getD_cons_succ]
          rw [opndT_ok hD hI h2, opndT_ok hD hI h3]
          have hk := kOf_eq h1
          unfold wideK at hw
          split at hw
          · rename_i x y hx
            split at hw
            · rename_i a' l' h4 h5
              cases hb : Nat.beq a'.id k.id <;> rw [hb] at hw <;> cases hw
              cases K.id_inj hb
              unfold Ir.Total.run
              dsimp only
              rw [hx]
              dsimp only [List.getD_cons_zero, List.getD_cons_succ]
              rw [hk, K.of_eq h4, K.of_eq h5]
              rfl
            · cases hw
          · cases hw
        · cases h
      · cases h
    · split at h
      · rename_i a _ _ _ k p h1 h2
        cases h
        refine ⟨nofun, ?_⟩
        simp only [List.map_cons, List.map_nil]
        rw [Ir.Code.act_total he]
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        rw [opndT_ok hD hI h2, bin_den hD]
        show Act.val (some (Ir.Total.run B.types (ty.getD 0) _ O.not.tot _ _)) m = _
        rw [O.run_eq, kOf_eq h1]
        rfl
      · cases h
    · split at h
      · rename_i o a b _ _ _ _ _ o' k p q h0 h1 h2 h3
        cases h
        refine ⟨nofun, ?_⟩
        simp only [List.map_cons, List.map_nil]
        rw [Ir.Code.act_total he]
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        rw [opndT_ok hD hI h2, opndT_ok hD hI h3, bin_den hD, O.of_eq h0, O.run_eq, kOf_eq h1]
      · cases h
    · split at h
      · rename_i a _ _ k p h1 h2
        cases h
        refine ⟨nofun, ?_⟩
        simp only [List.map_cons, List.map_nil]
        rw [Ir.Code.act_cast he]
        simp only [List.getD_cons_zero]
        rw [opndT_ok hD hI h2, fold_ok hD]
        exact congrArg (fun v => Act.val (some v) m) (cast_eq (kOf_eq h1) _).1
      · cases h
    · split at h
      · rename_i a _ _ k p h1 h2
        cases h
        refine ⟨nofun, ?_⟩
        simp only [List.map_cons, List.map_nil]
        rw [Ir.Code.act_cast he]
        simp only [List.getD_cons_zero]
        rw [opndT_ok hD hI h2, fold_ok hD]
        exact congrArg (fun v => Act.val (some v) m) (cast_eq (kOf_eq h1) _).2
      · cases h
    · split at h
      · rename_i a b _ _ _ k p q h1 h2 h3
        cases hs : safe k p q <;> rw [hs] at h <;> cases h
        refine ⟨nofun, ?_⟩
        simp only [List.map_cons, List.map_nil]
        rw [Ir.Code.act_arith he, fold_ok hD]
        unfold keyAt
        rw [kOf_eq h1]
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        rw [opndT_ok hD hI h2, opndT_ok hD hI h3]
        obtain ⟨z, hz⟩ := safe_ok (V := V) hs
        show _ = Act.val (some (match Ir.Arith.run k.key.it .div (p.den V).toInt (q.den V).toInt with | .ok z => k.key.val z | .trap _ => .int 0)) m
        rw [hz]
        rfl
      · cases h
    · split at h
      · rename_i c a b _ _ _ p q r h1 h2 h3
        cases h
        refine ⟨nofun, ?_⟩
        simp only [List.map_cons, List.map_nil]
        rw [opndT_ok hD hI h1, opndT_ok hD hI h2, opndT_ok hD hI h3, fold_ok hD]
        exact ite_eq_right (Ir.Code.not_param he)
      · cases h
    · split at h
      · rename_i a y _ k l p q h1
        cases h
        refine ⟨nofun, ?_⟩
        simp only [List.map_cons, List.map_nil]
        rw [opndT_ok hD hI h1, fold_ok hD]
        refine act_get0 ?_
        cases y with
        | none => rfl
        | some t => exact key_zero _
      · cases h
    · cases h

end A64Stave
