import A64Stave.RefineOps

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Stave

open Lean Meta Simp
open Ir.Code

simproc_decl stopOf (List.elem _ _) := closedValue

simproc_decl givesAtOf (givesAt _ _ _) := closedValue
simproc_decl fnOf (Ir.Module.fn? _ _) := closedValue
simproc_decl paramsOf (Ir.Head.params _) := closedValue

theorem fitsU {n : Nat} (x : BitVec n) : (Ir.IT.mk false n).fits (x.toNat : Int) = true := by
  have h := keepU (n := n) (x.toNat : Int)
  have := x.isLt
  rw [ite_eq_left ⟨by omega, by omega⟩] at h
  unfold Ir.IT.keep at h
  split at h
  · assumption
  · cases h

theorem fitsI {n : Nat} (x : BitVec n) : (Ir.IT.mk true n).fits x.toInt = true := by
  have h := keepI (n := n) x.toInt
  have h2 := BitVec.le_toInt x
  have h3 := BitVec.toInt_lt (x := x)
  rw [ite_eq_left ⟨by simpa using h2, by simpa using h3⟩] at h
  unfold Ir.IT.keep at h
  split at h
  · assumption
  · cases h

macro "refine_fits" : tactic =>
  `(tactic| (show Ir.takes _ _ _ = true; simp only [↓paramsOf, Ir.takes, Ir.Types.has, ↓keyOf, ↓depthOf, U, I, Ir.IntW.bits, fitsU, fitsI, Nat.reduceLeDiff, decide_true, Bool.and_true, Bool.and_self]))

theorem or_one_ne {n : Nat} (x : BitVec n) (h : (decide (0 < n)) = true) : (x ||| 1#n = 0#n) = False := by
  refine eq_false fun e => ?_
  have := congrArg (fun v : BitVec n => v.getLsbD 0) e
  simp [of_decide_eq_true h] at this

theorem one_or_ne {n : Nat} (x : BitVec n) (h : (decide (0 < n)) = true) : (1#n ||| x = 0#n) = False := by
  rw [BitVec.or_comm]; exact or_one_ne x h

def known (b : Ir.Bid) : Bool := Nat.beq b b

simproc_decl knownOf (known _) := closedValue

theorem to_step {F : Ir.Fixed} {B : Ir.Tables} {call : Calls} {Q : Post} {bs : List Ir.Block} {stop : List Nat} {J : Ir.Bid → List Ir.Val → Names → Ir.Mem → Prop}
    {n : Nat} {b : Ir.Bid} {as : List Ir.Val} {e : Names} {m : Ir.Mem} (_ : known b = true) : wpTo F B call Q bs stop J (n + 1) b as e m =
    wpOpen F B call (fun b as e m => bif stop.elem b then J b as e m else wpTo F B call Q bs stop J n b as e m) Q e m as (blockAt bs b) := rfl

theorem to_zero {F : Ir.Fixed} {B : Ir.Tables} {call : Calls} {Q : Post} {bs : List Ir.Block} {stop : List Nat} {J : Ir.Bid → List Ir.Val → Names → Ir.Mem → Prop}
    {b : Ir.Bid} {as : List Ir.Val} {e : Names} {m : Ir.Mem} : wpTo F B call Q bs stop J 0 b as e m = J b as e m := rfl

macro "refine_eval" ts:(Lean.Parser.Tactic.simpArgs)? : tactic => do
  let more := match ts with | some ts => ts.raw[1].getSepArgs | none => #[]
  let more : Syntax.TSepArray [`Lean.Parser.Tactic.simpStar, `Lean.Parser.Tactic.simpErase, `Lean.Parser.Tactic.simpLemma] "," := ⟨mkSepArray more (mkAtom ",")⟩
  `(tactic| simp -implicitDefEqProofs (maxSteps := 1000000) only [to_step, to_zero, ↓knownOf, ↓stopOf, Bool.cond_true, Bool.cond_false, open_some, insts_nil, insts_cons, term_br, term_cbr, term_ret, act_val, act_run, act_if,
    Names.bind, Names.opnd, Names.val, Names.set, Names.give,
    ↓keyOf, ↓keyAtOf, ↓exactOf, ↓givesAtOf, ↓blockOf, ↓isUOf, ↓isIOf, ↓isBOf, ↓isWOf, opnd_int, lit32, lit64, litSize, litI32, litI64, valBool,
    act_total, act_cast, act_arith, act_select, act_call,
    u_add, u_sub, u_mul, u_and, u_or, u_xor, u_not, u_shl, u_shr, i_add, i_sub, i_mul, i_shr, u_lt, u_le, u_gt, u_ge, i_lt, i_le, i_gt, i_ge,
    v_eq, v_ne, u_same, i_same, b_same, b_and, b_or, b_xor, b_not, cast_uu32, cast_uu64, cast_uu8, cast_uu16, cast_iu32, cast_iu64, cast_iu8, cast_iu16, cast_ii32, cast_ii64, cast_ii8, cast_ii16, cast_ui32, cast_ui64, cast_ui8, cast_ui16, cast_bu32, cast_bu64, cast_bu8, cast_bu16,
    do_add, do_sub, do_mul, do_div, do_rem, do_shl, do_shr, do_adds, do_subs, do_muls, do_divs32, do_divs64, do_rems32, do_rems64, do_negs, do_shls, do_shrs, ↓isAmountOf, act_when, BitVec.reduceNeg, false_and, and_false, ite_U, ite_I, ite_B, U_inj, I_inj, BitVec.setWidth_eq, BitVec.signExtend_eq, Ir.Val.isTrue, or_one_ne, one_or_ne, Option.some.injEq,
    BitVec.reduceOfInt, BitVec.reduceOfNat, BitVec.reduceToNat, BitVec.toNat_ofNat, BitVec.reduceEq, BitVec.reduceNe, BitVec.reduceSetWidth,
    BitVec.reduceULT, BitVec.reduceULE, BitVec.reduceSLT, BitVec.reduceSLE, BitVec.reduceAdd, BitVec.reduceSub, BitVec.reduceMul, BitVec.reduceAnd, BitVec.reduceOr, BitVec.reduceXOr, BitVec.reduceBEq, BitVec.reduceBNe,
    List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Option.getD_none, Option.map_some, Option.map_none,
    ne_eq, reduceCtorEq, not_false_eq_true, not_true_eq_false, true_and, and_true, forall_const, eq_self, true_or, or_true, and_self,
    Nat.reduceEqDiff, Nat.reduceAdd, Nat.reduceMod, Nat.reducePow, Nat.reduceLT, Nat.reduceSub, Int.reduceLT, Int.reduceLE, Int.reducePow, Int.reduceNeg, Nat.succ_ne_self, decide_true, decide_false, Bool.and_true, Bool.true_and, Bool.and_self,
    ite_true, ite_false, Int.reduceBNe, Int.reduceBEq, Bool.false_eq_true, Bool.true_eq_false, Bool.not_true, Bool.not_false, false_implies, true_implies, ↓reduceIte, $more,*])

macro "refine_total" : tactic => `(tactic| (refine Follows.total fun m => ?_))

macro "refine_ends" : tactic => `(tactic| (refine Follows.ends ?_))

macro "refine_run" "[" hs:num,* "]" n:num "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (refine From.steps rfl [$hs,*] $n ?_; refine_eval [*, $ts,*]))

macro "refine_run" "[" hs:num,* "]" n:num : tactic => `(tactic| refine_run [$hs,*] $n [])

macro "refine_goes" "[" hs:num,* "]" n:num "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (refine Goes.run rfl [$hs,*] $n ?_; refine_eval [*, $ts,*]))

macro "refine_goes" "[" hs:num,* "]" n:num : tactic => `(tactic| refine_goes [$hs,*] $n [])

macro "refine_goes_on" "[" hs:num,* "]" n:num "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (refine Goes.steps rfl [$hs,*] $n ?_; refine_eval [*, $ts,*]))

macro "refine_goes_on" "[" hs:num,* "]" n:num : tactic => `(tactic| refine_goes_on [$hs,*] $n [])

macro "refine_both" r:ident h:ident : tactic => `(tactic| refine fun m => ⟨fun $r $h => ?_, fun _ $h => ?_⟩)

macro "words_facts" l:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp -implicitDefEqProofs only [BitVec.ult_eq_decide, BitVec.ule_eq_decide, decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, beq_eq_false_iff_ne, bne_iff_ne, ne_eq,
    bne_eq_false_iff_eq, Bool.not_eq_true', Bool.not_eq_false', Bool.not_eq_true, Bool.not_eq_false] $(l)?)

macro "cond_facts" l:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp -implicitDefEqProofs only [beq_iff_eq, beq_eq_false_iff_ne, bne_iff_ne, ne_eq, bne_eq_false_iff_eq, Bool.not_eq_true', Bool.not_eq_false', Bool.not_eq_true, Bool.not_eq_false] $(l)?)

macro "refine_endless" : tactic =>
  `(tactic| refine endless_of_goes rfl rfl (Nat.le_refl _) fun k => ?_)

macro "refine_out" : tactic => `(tactic| exact Goes.zero rfl)

macro "words_omega" : tactic =>
  `(tactic| ((try words_facts at *) <;> (try simp -implicitDefEqProofs only [BitVec.mul_comm] at *) <;> (try simp -implicitDefEqProofs only [bitvec_to_nat, Nat.reducePow, Nat.reduceMod] at *) <;> omega))

macro "words_signed" : tactic =>
  `(tactic| (simp -implicitDefEqProofs only [BitVec.slt_eq_decide, BitVec.sle_eq_decide, BitVec.ult_eq_decide, BitVec.ule_eq_decide, BitVec.saddOverflow, BitVec.ssubOverflow, BitVec.smulOverflow, BitVec.negOverflow,
    BitVec.toInt_eq_toNat_cond, bitvec_to_nat, BitVec.reduceToNat, decide_eq_true_eq, decide_eq_false_iff_not, Bool.or_eq_false_iff, Bool.or_eq_true, beq_iff_eq, beq_eq_false_iff_ne, bne_iff_ne, ne_eq, Nat.reduceSub,
    Nat.reducePow, Nat.reduceMod, Nat.reduceMul, Nat.reduceLT, Int.reducePow, Int.reduceNeg, ite_true, ite_false, ↓reduceIte] at * <;> first | omega | grind))

macro "refine_split" h:ident : tactic => `(tactic| (refine ⟨fun $h => ?_, fun $h => ?_⟩ <;> try cond_facts at $h:ident))

macro "refine_cases" h:ident : tactic =>
  `(tactic| (repeat' with_reducible first | refine And.intro ?_ ?_ | (intro $h:ident; try cond_facts at $h:ident)) <;> (try with_reducible first | exact True.intro | contradiction))

macro "refine_start" "[" hs:num,* "]" n:num "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (refine spec_of_from rfl rfl (by first | exact Nat.le_refl _ | exact Nat.zero_le _) (From.run rfl [$hs,*] $n ?_); refine_eval [$ts,*]))

macro "refine_start" "[" hs:num,* "]" n:num : tactic => `(tactic| refine_start [$hs,*] $n [])

end A64Stave
