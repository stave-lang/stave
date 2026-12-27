import A64Stave.Frame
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

def IOk (V : Env) (e : Names) (I : IEnv) : Prop := ∀ v t, IEnv.get I v = some t → e.val v = t.den V

section
variable {F : Ir.Fixed} {B : Tables} {V : Env} {e : Names} {I : IEnv} (hI : IOk V e I)
include hI

theorem opndT_ok {o : Opnd} {t : T} (h : opndT B I o = some t) : e.opnd F B o = t.den V := by
  unfold opndT at h
  split at h
  · exact hI _ _ h
  · rw [Option.map_eq_some_iff] at h
    obtain ⟨k, h1, rfl⟩ := h
    show (B.types.key _).val _ = _
    rw [K.of_eq h1]
    exact (lit_den _ _).symm
  · cases h

theorem opndsT_ok : ∀ {os : List Opnd} {ts : List T}, opndsT B I os = some ts → os.map (e.opnd F B) = ts.map (T.den V)
  | [], ts, h => by cases h; rfl
  | o :: os, ts, h => by
    simp only [opndsT, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨t, h1, ts, h2, rfl⟩ := h
    rw [List.map_cons, List.map_cons, opndT_ok hI h1, opndsT_ok h2]

omit hI in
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

theorem IOk.set {v : Val} {t : T} {r : Vid} (h : v = t.den V) : IOk V ((r, v) :: e) (I.put r (some t)) :=
  hI.put _ fun _ e => by cases e; exact h

omit hI in
theorem IOk.bind : ∀ {ps : List (Vid × Ir.Ty)} {ts : List T} {e : Names} {I : IEnv}, IOk V e I →
    IOk V (Names.bind ps (ts.map (T.den V)) e) (bindT ps ts I)
  | [], _, _, _, h => h
  | _ :: _, [], _, _, h => h
  | p :: ps, t :: ts, e, I, h => IOk.bind (ps := ps) (ts := ts) (e := (p.1, t.den V) :: e) (I := I.put p.1 (some t)) (IOk.set h rfl)

end

section

theorem IOk.bindO {F : Ir.Fixed} {B : Tables} {V : Env} {e₀ : Names} {J : IEnv} (hJ : IOk V e₀ J) :
    ∀ {ps : List (Vid × Ir.Ty)} {os : List Opnd} {e : Names} {I : IEnv}, IOk V e I →
      IOk V (Names.bind ps (os.map (e₀.opnd F B)) e) (bindO B J ps os I)
  | [], _, _, _, h => h
  | _ :: _, [], _, _, h => h
  | _ :: ps, _ :: os, _, _, h => IOk.bindO hJ (ps := ps) (os := os) (h.put _ fun _ ho => opndT_ok hJ ho)

end

section
variable {V : Env}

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

theorem valT_ok {F : Ir.Fixed} {B : Tables} {V : Env} {e : Names} {I : IEnv} {D : Defs} (hI : IOk V e I) (hD : DefsOk V D)
    {i : Inst} {t : T} (h : valT B D I i = .ok t) (m : Ir.Mem) (fill : Ir.Raw) :
    i.op ≠ .slot ∧ Ir.act F B m fill i.op i.ty i.tys (i.args.map (e.opnd F B)) = .val (some (t.den V)) m := by
  obtain ⟨res, op, ty, args, tys, site⟩ := i
  unfold valT at h
  cases he : exactOp B op ty tys with
  | false => rw [he] at h; cases h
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
          rw [opndT_ok hI h2, opndT_ok hI h3]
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
        rw [opndT_ok hI h2, bin_den hD]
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
        rw [opndT_ok hI h2, opndT_ok hI h3, bin_den hD, O.of_eq h0, O.run_eq, kOf_eq h1]
      · cases h
    · split at h
      · rename_i a _ _ k p h1 h2
        cases h
        refine ⟨nofun, ?_⟩
        simp only [List.map_cons, List.map_nil]
        rw [Ir.Code.act_cast he]
        simp only [List.getD_cons_zero]
        rw [opndT_ok hI h2, fold_ok hD]
        exact congrArg (fun v => Act.val (some v) m) (cast_eq (kOf_eq h1) _).1
      · cases h
    · split at h
      · rename_i a _ _ k p h1 h2
        cases h
        refine ⟨nofun, ?_⟩
        simp only [List.map_cons, List.map_nil]
        rw [Ir.Code.act_cast he]
        simp only [List.getD_cons_zero]
        rw [opndT_ok hI h2, fold_ok hD]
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
        rw [opndT_ok hI h2, opndT_ok hI h3]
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
        rw [opndT_ok hI h1, opndT_ok hI h2, opndT_ok hI h3, fold_ok hD]
        exact ite_eq_right (Ir.Code.not_param he)
      · cases h
    · split at h
      · rename_i a y _ k l p q h1
        cases h
        refine ⟨nofun, ?_⟩
        simp only [List.map_cons, List.map_nil]
        rw [opndT_ok hI h1, fold_ok hD]
        refine act_get0 ?_
        cases y with
        | none => rfl
        | some t => exact key_zero _
      · cases h
    · cases h

end A64Stave
