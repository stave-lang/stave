import IrCode.Words
import IrCode.Wcheck
import Lean
set_option autoImplicit false

namespace Ir.Code

open Lean Meta Simp

section
variable {F : Fixed} {B : Tables} {call : Calls} {e : Names} {m : Mem} {Q : Post} {K : Names → Mem → Prop}
  {go : Bid → List Val → Names → Mem → Prop}

theorem insts_nil : wpInsts F B call K [] e m = K e m := rfl
theorem insts_cons {r : Option Vid} {op : Op} {ty : Option Ty} {as : List Opnd} {tys : List (Option Ty)} {s : Option Nat}
    {is : List Inst} : wpInsts F B call K (⟨r, op, ty, as, tys, s⟩ :: is) e m = (op ≠ .slot ∧ ∀ fill,
      wpAct (call ty) m (wpInsts F B call K is) e r (act F B m fill op ty tys (as.map (e.opnd F B)))) := rfl
theorem term_br {t : Target} : wpTerm F B go Q (.br t) e m = go t.blk (t.args.map (e.opnd F B)) e m := rfl
theorem term_cbr {c : Opnd} {t f : Target} : wpTerm F B go Q (.cbr c t f) e m =
    (((e.opnd F B c).isTrue = true → go t.blk (t.args.map (e.opnd F B)) e m) ∧
      ((e.opnd F B c).isTrue = false → go f.blk (f.args.map (e.opnd F B)) e m)) := rfl
theorem term_ret {o : Option Opnd} : wpTerm F B go Q (.ret o) e m = Q (o.map (e.opnd F B)) m := rfl
theorem block_succ {bs : List Block} {n : Nat} {b : Bid} {as : List Val} :
    wpBlock F B call Q bs (n + 1) b as e m = wpOpen F B call (wpBlock F B call Q bs n) Q e m as (blockAt bs b) := rfl
theorem open_some {as : List Val} {ps : List (Vid × Ty)} {is : List Inst} {t : Term} :
    wpOpen F B call go Q e m as (some ⟨ps, ⟨is⟩, t⟩) = wpInsts F B call (wpTerm F B go Q t) is (Names.bind ps as e) m := rfl
theorem act_val {f : FnId → List Val → Mem → Post → Prop} {r : Option Vid} {v : Option Val} {n : Mem} :
    wpAct f m K e r (.val v n) = K (e.set r v) n := rfl
theorem act_run {f : FnId → List Val → Mem → Post → Prop} {r : Option Vid} {g : FnId} {as : List Val} :
    wpAct f m K e r (.call g as false) = f g as m fun v n => K (e.give r v) n := rfl

end

theorem w128_eta (a : Checked.W128) : (⟨a.hi, a.lo⟩ : Checked.W128) = a := rfl

def closedValue (e : Expr) : SimpM Simp.Step := do
  if e.hasFVar || e.hasMVar then return .continue
  let r ← withDefault (whnf e)
  if r == e then return .continue
  return .done { expr := r, proof? := some (← mkExpectedTypeHint (← mkEqRefl r) (← mkEq e r)) }

simproc_decl keyOf (Types.key _ _) := closedValue
simproc_decl keyAtOf (keyAt _ _) := closedValue
simproc_decl wideOf (wideKeys _ _ _) := closedValue
simproc_decl depthOf (Types.depth _) := closedValue
simproc_decl shapeOf (Types.shape _ _) := closedValue
simproc_decl offsetOf (Types.offset _ _ _ _) := closedValue
simproc_decl elemOf (Types.elem _ _) := closedValue
simproc_decl pointeeOf (Types.pointee _ _) := closedValue
simproc_decl layOf (Types.lay _ _) := closedValue
simproc_decl selfOf (Tables.selfThread _) := closedValue
simproc_decl exactOf (exactOp _ _ _ _) := closedValue
simproc_decl givesOf (Fn.gives _ _) := closedValue
simproc_decl blockOf (blockAt _ _) := closedValue

macro "ir_eval" ts:(Lean.Parser.Tactic.simpArgs)? : tactic => do
  let more := match ts with | some ts => ts.raw[1].getSepArgs | none => #[]
  let more : Syntax.TSepArray [`Lean.Parser.Tactic.simpStar, `Lean.Parser.Tactic.simpErase, `Lean.Parser.Tactic.simpLemma] "," := ⟨mkSepArray more (mkAtom ",")⟩
  `(tactic| simp (maxSteps := 100000) only [block_succ, open_some, insts_nil, insts_cons, term_br, term_cbr, term_ret, act_val, act_run, Names.bind, Names.opnd, Names.val, Names.set, Names.give,
    ↓keyOf, ↓keyAtOf, ↓exactOf, ↓wideOf, do_shr, do_shl, do_sub, do_sub32, cast64, run_wide, ↓givesOf, ↓blockOf, opnd_int, val64, val32, val8, valSize, valBool, run_add, run_not, run_bool_not, run_lt, run_lt_int, run_ge_int, run_eq, run_ne, word_same, int_same, bool_same, cast_wrap,
    act_total, act_cast, act_arith, act_make, act_call, act_enumMake, act_enumTag, act_enumGet, ↓tag_zero, ↓tag_one, act_get, w128, w128_eta, Val.isTrue,
    List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Option.getD_none, Option.map_some, Option.map_none,
    ne_eq, reduceCtorEq, not_false_eq_true, true_and, and_true, forall_const,
    Nat.reduceEqDiff, Nat.reduceAdd, Int.reduceToNat, Int.reduceLT, Int.reduceLE, Int.reducePow, Nat.succ_ne_self,
    ite_true, ite_false, Int.reduceBNe, Int.reduceBEq, Bool.false_eq_true, Bool.true_eq_false, Bool.not_true, Bool.not_false, false_implies, true_implies, ↓reduceIte, UInt64.reduceOfNat, UInt64.reduceToNat, UInt64.reduceLE, Nat.reduceLT, $more,*])

theorem fits_word (x : UInt64) : (IT.mk false 64).fits (x.toNat : Int) = true := by
  have := x.toNat_lt
  simp [IT.fits, IT.lo, IT.hi]
  omega

theorem fits32 {n : Nat} (h : n < 2 ^ 32) : (IT.mk false 32).fits (n : Int) = true := by
  simp [IT.fits, IT.lo, IT.hi]
  omega

theorem fits8 {n : Nat} (h : n < 2 ^ 8) : (IT.mk false 8).fits (n : Int) = true := by
  simp [IT.fits, IT.lo, IT.hi]
  omega

macro "ir_fits" "[" hs:term,* "]" : tactic =>
  `(tactic| simp only [takes, Types.has, all2, ↓keyOf, ↓depthOf, ↓shapeOf, word, IntW.bits, fits_word, fits32, fits8,
    Bool.and_true, Bool.true_and, Bool.and_self, w128, $[$hs:term],*])

macro "ir_open" x:term:max n:num : tactic =>
  `(tactic| refine Spec.of_wp (bs := (Fn.body $x).getD #[]) rfl rfl rfl (by first | exact Nat.le_refl _ | exact Nat.zero_le _) $n ?_)

end Ir.Code
