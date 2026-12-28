import Leaf.ArithCore
import Leaf.ArithShift
import Leaf.ArithMem
import Leaf.ArithTotal
import Leaf.ArithCast
import A64Leaf.SymIrExec

set_option autoImplicit false

namespace Leaf

open A64Leaf

namespace ArithStep

theorem bits_of (bw : Ir.IntW) : ArithInt.Bits bw.bits := by
  constructor
  cases bw <;> decide

theorem int_range {s : Bool} {bw : Ir.IntW} {z : Int} (h : (Ir.IT.mk s bw.bits).fits z = true) :
    -9223372036854775808 ≤ z ∧ z < 18446744073709551616 := ArithDiv.range64u (bits_of bw) h

theorem word_range {T : Ir.Types} {ρ : SymEnv} {arg : IrSymArg} {v : Ir.Val}
    (hrel : IrArgRel T ρ arg v) (hint : argIsIntOrLit64 T arg = true) :
    -9223372036854775808 ≤ v.toInt ∧ v.toInt < 18446744073709551616 := by
  cases hrel with
  | lit hlo hhi =>
    simp only [Ir.Val.toInt]
    simp only [Int.reducePow] at hlo hhi
    omega
  | typed hv =>
    rename_i ty e
    unfold argIsIntOrLit64 at hint
    unfold ValRep at hv
    cases hk : T.key ty <;> simp only [hk, Bool.false_eq_true] at hint hv <;> cases v <;> first | exact hv.elim | skip
    · exact int_range hv.1
    · rename_i b; cases b <;> simp [Ir.Val.toInt]
    · simp only [Ir.Val.toInt]
      have h1 := hv.1; have h2 := hv.2.1
      simp only [Int.reducePow] at h2
      omega

theorem arithArgs_sound {T : Ir.Types} {ρ : SymEnv} {x86 : Bool} {o : Ir.Arith} {ty : Option Ir.Ty} {a b : Option IrSymArg}
    {va vb : Ir.Val} {memId : Nat} {out : Out}
    (h : arithArgs x86 T o ty a b = some out)
    (ha : ∀ x, a = some x → IrArgRel T ρ x va ∧ exprMemLe memId x.expr)
    (hb : ∀ x, b = some x → IrArgRel T ρ x vb ∧ exprMemLe memId x.expr) :
    ∃ t s bw, ty = some t ∧ T.key t = .int s bw ∧ a.isSome = true ∧ (o ≠ .neg → b.isSome = true) ∧
      Good ρ ⟨s, bw.bits⟩ (o.run ⟨s, bw.bits⟩ va.toInt vb.toInt) out ∧ OutLe memId out := by
  unfold arithArgs at h
  split at h
  rotate_left
  · cases h
  rename_i t x
  obtain ⟨hra, hla⟩ := ha x rfl
  split at h
  rotate_left
  · cases h
  rename_i s bw hk
  split at h
  rotate_left
  · cases h
  rename_i hma
  obtain ⟨z, rfl, hzf, hze⟩ := valRep_int_unfold hk (argMatchesTy_sound hra hma)
  refine ⟨t, s, bw, rfl, hk, rfl, ?_⟩
  split at h
  · rename_i hneg
    subst hneg
    refine ⟨fun h => absurd rfl h, ?_, ArithMem.arith_le hla hla h⟩
    exact ArithShift.arith_good (y := vb.toInt) (bits_of bw) hze hzf (fun h => absurd rfl h) (fun h => absurd rfl h) h
  · rename_i hneg
    split at h
    rotate_left
    · cases h
    rename_i y
    obtain ⟨hrb, hlb⟩ := hb y rfl
    cases hmb : (if Arith.isShift o then argIsIntOrLit64 T y else argMatchesTy T t y) with
    | false => rw [hmb] at h; simp only [Bool.false_eq_true, ite_false, reduceCtorEq] at h
    | true =>
    rw [hmb] at h
    simp only [ite_true] at h
    refine ⟨fun _ => rfl, ?_, ArithMem.arith_le hla hlb h⟩
    cases hs : Arith.isShift o
    · rw [hs] at hmb
      simp only [Bool.false_eq_true, ite_false] at hmb
      obtain ⟨zb, rfl, hbf, hbe⟩ := valRep_int_unfold hk (argMatchesTy_sound hrb hmb)
      refine ArithShift.arith_good (bits_of bw) hze hzf (fun _ => hbe) (fun _ => ?_) h
      rw [hs]; simp only [Bool.false_eq_true, ite_false]; exact hbf
    · rw [hs] at hmb
      simp only [ite_true] at hmb
      refine ArithShift.arith_good (bits_of bw) hze hzf (fun _ => (val_toInt_word_of_int_or_lit hrb hmb).symm) (fun _ => ?_) h
      rw [hs]; simp only [ite_true]; exact word_range hrb hmb

theorem trapOuts_some {ρ : SymEnv} {writes : List SymWrite} {reads : List SymRead} {site : Option Nat} {k : Ir.TrapKind} :
    ∀ (traps : List (SymCond × Ir.TrapKind)) (p : SymCond), evalSymCond ρ p = true → firstTrap ρ traps = some k →
      ∃ c, evalSymCond ρ c = true ∧
        ({ cond := c, writes := writes, reads := reads, end_ := .trap k site } : IrSymOutcome) ∈ trapOuts writes reads site p traps
  | [], _, _, h => by cases h
  | (c, k') :: r, p, hp, h => by
    unfold firstTrap at h
    split at h
    · rename_i hc
      cases h
      exact ⟨_, by rw [eval_normCond, eval_simpAnd, hp, hc]; rfl, List.mem_cons_self⟩
    · rename_i hc
      have hc' : evalSymCond ρ c = false := by simpa using hc
      obtain ⟨d, hd, hm⟩ := trapOuts_some r (normCond (simpAnd p (simpNot c)))
        (by rw [eval_normCond, eval_simpAnd, eval_simpNot, hp, hc']; rfl) h
      exact ⟨d, hd, List.mem_cons_of_mem _ hm⟩

theorem trapRest_none {ρ : SymEnv} {memId : Nat} :
    ∀ (traps : List (SymCond × Ir.TrapKind)) (p : SymCond), evalSymCond ρ p = true → condMemLe memId p →
      firstTrap ρ traps = none → (∀ q ∈ traps, condMemLe memId q.1) →
      evalSymCond ρ (trapRest p traps) = true ∧ condMemLe memId (trapRest p traps)
  | [], _, hp, hl, _, _ => ⟨hp, hl⟩
  | (c, _) :: r, p, hp, hl, h, hall => by
    unfold firstTrap at h
    split at h
    · cases h
    · rename_i hc
      have hc' : evalSymCond ρ c = false := by simpa using hc
      exact trapRest_none r (normCond (simpAnd p (simpNot c)))
        (by rw [eval_normCond, eval_simpAnd, eval_simpNot, hp, hc']; rfl)
        (normCond_memLe (simpAnd_memLe hl (simpNot_memLe (hall (c, _) List.mem_cons_self))))
        h (fun q hq => hall q (List.mem_cons_of_mem _ hq))

theorem cmpRun_run {T : Ir.Types} {ty t0 : Ir.Ty} {o : Ir.Total} {s : Bool} {ea eb : SymExpr} {c : SymCond} {va vb : Ir.Val}
    (hk : T.key ty = .bool) (hs : va.same vb = decide (va.toInt = vb.toInt)) (h : Arith.cmpOf o s ea eb = some c) :
    o.run T ty t0 va vb = .bool (ArithTotal.cmpRun o va.toInt vb.toInt) := by
  unfold Arith.cmpOf at h
  cases o <;> simp only [reduceCtorEq] at h <;>
    simp only [Ir.Total.run, Ir.Total.int, hk, Ir.Key.val, ArithTotal.cmpRun, hs] <;>
    (congr 1; split <;> simp_all <;> omega)

theorem small_val {T : Ir.Types} {t0 : Ir.Ty} {s : Bool} {v : Ir.Val} {w : BitVec 64} (hs : cmpSign T t0 = some s)
    (hv : ValRep T t0 v w) : w = BitVec.ofInt 64 v.toInt ∧ ArithTotal.rangeOf s v.toInt ∧
      ((∃ z, v = .int z) ∨ (∃ b, v = .bool b)) := by
  unfold cmpSign at hs
  unfold ValRep at hv
  cases hk : T.key t0 <;> simp only [hk, reduceCtorEq] at hs hv <;> cases v <;> first | exact hv.elim | skip
  · rename_i s' bw z
    split at hs
    · cases hs
      refine ⟨hv.2, ?_, Or.inl ⟨_, rfl⟩⟩
      have hr := hv.1
      rw [ArithInt.fits_iff] at hr
      cases s <;> cases bw <;>
        simp only [ArithTotal.rangeOf, Ir.Val.toInt, Ir.IntW.bits, Bool.false_eq_true, ite_false, ite_true, Nat.reduceSub,
          Int.reducePow] at hr ⊢ <;> omega
    · cases hs
  · rename_i b
    cases hs
    refine ⟨?_, ?_, Or.inr ⟨_, rfl⟩⟩
    · rw [hv]; cases b <;> rfl
    · cases b <;> simp [ArithTotal.rangeOf, Ir.Val.toInt]
  · cases hs
    refine ⟨hv.2.2, ?_, Or.inl ⟨_, rfl⟩⟩
    have h0 := hv.1; have h1 := hv.2.1
    simp only [ArithTotal.rangeOf, Ir.Val.toInt, Bool.false_eq_true, ite_false, Int.reducePow] at h1 ⊢
    omega

theorem same_small {va vb : Ir.Val} (ha : (∃ z, va = .int z) ∨ (∃ b, va = .bool b)) (hb : (∃ z, vb = .int z) ∨ (∃ b, vb = .bool b)) :
    va.same vb = decide (va.toInt = vb.toInt) := by
  rcases ha with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> rcases hb with ⟨y, rfl⟩ | ⟨y, rfl⟩ <;>
    (simp only [Ir.Val.same]; rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq])

theorem totalArgs_sound {T : Ir.Types} {ρ : SymEnv} {x86 : Bool} {o : Ir.Total} {ty : Option Ir.Ty} {tys : List (Option Ir.Ty)}
    {a b : Option IrSymArg} {va vb : Ir.Val} {memId : Nat} {out : Out}
    (h : totalArgs x86 T o ty tys a b = some out)
    (ha : ∀ x, a = some x → IrArgRel T ρ x va ∧ exprMemLe memId x.expr)
    (hb : ∀ x, b = some x → IrArgRel T ρ x vb ∧ exprMemLe memId x.expr) :
    ∃ t, ty = some t ∧ firstTrap ρ out.traps = none ∧ OutLe memId out ∧
      ValRep T t (o.run T t ((tys.getD 0 none).getD 0) va vb) (evalSymExpr ρ out.val) := by
  unfold totalArgs at h
  split at h
  rotate_left
  · rename_i t x
    obtain ⟨hra, hla⟩ := ha x rfl
    refine ⟨t, rfl, ?_⟩
    split at h
    rotate_left
    · rename_i hk
      split at h
      rotate_left
      · cases h
      rename_i hm
      obtain ⟨rfl, hm⟩ := hm
      cases h
      have hv := argMatchesTy_sound hra hm
      unfold ValRep at hv
      rw [hk] at hv
      cases va <;> try exact hv.elim
      rename_i b
      dsimp only at hv
      refine ⟨rfl, ArithMem.free_le (exprMemLe_bin .xor .x hla (exprMemLe_const _)), ?_⟩
      have hr : Ir.Total.run T t ((tys.getD 0 none).getD 0) .not (.bool b) vb = .bool (!b) := by
        unfold Ir.Total.run
        rw [hk]
        cases b <;> rfl
      rw [hr]
      unfold ValRep
      rw [hk]
      show evalSymExpr ρ (.bin .xor .x x.expr (.const 1#64)) = if (!b) = true then 1#64 else 0#64
      dsimp only [evalSymExpr, evalSymBin]
      rw [hv]
      cases b <;> decide
    · cases h
    rename_i s bw hk
    split at h
    rotate_left
    · cases h
    rename_i hm
    obtain ⟨za, rfl, hzf, hze⟩ := valRep_int_unfold hk (argMatchesTy_sound hra hm)
    rw [Option.map_eq_some_iff] at h
    obtain ⟨e, he, rfl⟩ := h
    obtain ⟨h1, h2⟩ := ArithBits.countOf_eval (s := s) (y := vb.toInt) (bits_of bw) hze hzf he
    refine ⟨rfl, ArithMem.free_le (ArithBits.countOf_le hla he), ?_⟩
    have hrun : o.run T t ((tys.getD 0 none).getD 0) (.int za) vb = .int (o.int ⟨s, bw.bits⟩ za vb.toInt) := by
      cases o <;> simp only [Arith.countOf, reduceCtorEq] at he <;>
        simp only [Ir.Total.run, hk, Ir.Key.val, Ir.Key.it, Ir.Val.toInt]
    rw [hrun]
    unfold ValRep; rw [hk]
    exact ⟨h2, h1⟩
  · cases h
  rename_i t x y
  obtain ⟨hra, hla⟩ := ha x rfl
  obtain ⟨hrb, hlb⟩ := hb y rfl
  refine ⟨t, rfl, ?_⟩
  split at h
  · rename_i s bw hk
    split at h
    rotate_left
    · cases h
    rename_i hm
    simp only [Bool.and_eq_true] at hm
    obtain ⟨za, rfl, hzf, hze⟩ := valRep_int_unfold hk (argMatchesTy_sound hra hm.1)
    obtain ⟨zb, rfl, hbf, hbe⟩ := valRep_int_unfold hk (argMatchesTy_sound hrb hm.2)
    rw [Option.map_eq_some_iff] at h
    obtain ⟨e, he, rfl⟩ := h
    obtain ⟨h1, h2⟩ := ArithTotal.totalOf_eval (bits_of bw) hze hbe hzf hbf he
    refine ⟨rfl, ArithMem.free_le (ArithTotal.totalOf_le hla hlb he), ?_⟩
    have hrun : o.run T t ((tys.getD 0 none).getD 0) (.int za) (.int zb) = .int (o.int ⟨s, bw.bits⟩ za zb) := by
      cases o <;> simp only [Arith.totalOf, reduceCtorEq] at he <;>
        simp only [Ir.Total.run, hk, Ir.Key.val, Ir.Key.it, Ir.Val.toInt]
    rw [hrun]
    unfold ValRep; rw [hk]
    exact ⟨h2, h1⟩
  · rename_i hk
    split at h
    rotate_left
    · cases h
    rename_i t0 ht0
    split at h
    rotate_left
    · cases h
    rename_i s hs
    split at h
    rotate_left
    · cases h
    rename_i hm
    simp only [Bool.and_eq_true] at hm
    obtain ⟨ha1, ha2, ha3⟩ := small_val hs (argMatchesTy_sound hra hm.1.2)
    obtain ⟨hb1, hb2, hb3⟩ := small_val hs (argMatchesTy_sound hrb hm.2)
    rw [Option.map_eq_some_iff] at h
    obtain ⟨c, hc, rfl⟩ := h
    refine ⟨rfl, ArithMem.free_le (exprMemLe_ite (ArithTotal.cmpOf_le hla hlb hc) (exprMemLe_const _) (exprMemLe_const _)), ?_⟩
    rw [cmpRun_run hk (same_small ha3 hb3) hc]
    have hcv := ArithTotal.cmpOf_eval ha1 hb1 ha2 hb2 hc
    unfold ValRep; rw [hk]
    dsimp only
    rw [ArithTotal.eval_ite, hcv]
    rfl
  · cases h

theorem castArgs_sound {T : Ir.Types} {ρ : SymEnv} {ty : Option Ir.Ty} {tys : List (Option Ir.Ty)}
    {a : Option IrSymArg} {va : Ir.Val} {memId : Nat} {out : Out}
    (h : castArgs T ty tys a = some out)
    (ha : ∀ x, a = some x → IrArgRel T ρ x va ∧ exprMemLe memId x.expr) :
    ∃ t, ty = some t ∧ firstTrap ρ out.traps = none ∧ OutLe memId out ∧
      ValRep T t (Ir.Cast.run T t .sat va) (evalSymExpr ρ out.val) := by
  unfold castArgs at h
  split at h
  rotate_left
  · cases h
  rename_i t x t0 _
  obtain ⟨hra, hla⟩ := ha x rfl
  refine ⟨t, rfl, ?_⟩
  split at h
  rotate_left
  · cases h
  rename_i s bw s0 bw0 hk hk0
  split at h
  rotate_left
  · cases h
  rename_i hm
  cases h
  obtain ⟨z, rfl, hzf, hze⟩ := valRep_int_unfold hk0 (argMatchesTy_sound hra hm)
  refine ⟨rfl, ArithMem.free_le (ArithCast.satCast_le hla), ?_⟩
  simp only [Ir.Cast.run, hk, Ir.Key.val, Ir.Key.it, Ir.Val.toInt]
  unfold ValRep; rw [hk]
  exact ⟨ArithTotal.clamp_fits (bits_of bw), ArithCast.satCast_eval (bits_of bw0) (bits_of bw) hze hzf⟩

theorem arithStep_op {x86 : Bool} {T : Ir.Types} {op : Ir.Op} {ty : Option Ir.Ty} {tys : List (Option Ir.Ty)}
    {a b : Option IrSymArg} {out : Out} (h : arithStep x86 T op ty tys a b = some out) :
    (∃ o, op = .arith o ∧ arithArgs x86 T o ty a b = some out) ∨ (∃ o, op = .total o ∧ totalArgs x86 T o ty tys a b = some out) ∨
      (op = .cast .sat ∧ castArgs T ty tys a = some out) := by
  unfold arithStep at h
  split at h
  · exact Or.inl ⟨_, rfl, h⟩
  · exact Or.inr (Or.inl ⟨_, rfl, h⟩)
  · exact Or.inr (Or.inr ⟨rfl, h⟩)
  · cases h

end ArithStep

end Leaf
