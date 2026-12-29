import A64Leaf.SymIrExec
import Leaf.ArithStep

set_option autoImplicit false

namespace A64Leaf

private theorem args_get_two {α : Type} {xs : List α} {a b : α}
    (h0 : xs[0]? = some a) (h1 : xs[1]? = some b) :
    ∃ rest, xs = a :: b :: rest := by
  cases xs with
  | nil => simp at h0
  | cons x xs' =>
    simp at h0; subst h0
    cases xs' with
    | nil => simp at h1
    | cons y ys' =>
      simp at h1; subst h1
      exact ⟨ys', rfl⟩

private theorem ks_non_opaque {T : Ir.Types} {tys : List (Option Ir.Ty)}
    (htys : ∀ u ∈ tys, match u with | some t => (T.key t).opaque = false | none => True) :
    ∀ k ∈ tys.map (fun u => match u with | some u => T.key u | none => .int true .w64), k.opaque = false := by
  intro k hk
  rw [List.mem_map] at hk
  obtain ⟨u, hu, rfl⟩ := hk
  cases u with
  | none => rfl
  | some t => exact htys (some t) hu

private theorem act_param_select_false {T : Ir.Types} {ty : Ir.Ty} {tys : List (Option Ir.Ty)}
    (htys : ∀ u ∈ tys, match u with | some t => (T.key t).opaque = false | none => True) :
    T.param .select ty (tys.map fun u => match u with | some u => T.key u | none => .int true .w64) = false := by
  unfold Ir.Types.param
  have hks := ks_non_opaque htys
  simp only [Op_lanewise_sel, Ir.Op.scalar, Bool.false_or, ite_true, Bool.true_and]
  rw [List.getD_eq_getElem?_getD]
  cases h0 : (tys.map (fun u => match u with | some u => T.key u | none => .int true .w64))[0]? with
  | none => rfl
  | some k => exact hks k (List.mem_of_getElem? h0)
where
  Op_lanewise_sel : Ir.Op.lanewise .select = false := rfl

private theorem act_total_bin_exact {F : Ir.Fixed} {B : Ir.Tables} {m : Ir.Mem} {fill : Ir.Raw}
    {op : Ir.Total} {ty : Ir.Ty} {tys : List (Option Ir.Ty)} {a b : Ir.Val} {rest : List Ir.Val}
    (ht_opq : (B.types.key ty).opaque = false)
    (htys : ∀ u ∈ tys, match u with | some t => (B.types.key t).opaque = false | none => True)
    (hop : op = .addWrap ∨ op = .subWrap ∨ op = .mulWrap ∨ op = .and ∨ op = .or ∨ op = .xor ∨
      op = .shlWrap ∨ op = .shrWrap ∨ op = .rotr) :
    Ir.act F B m fill (.total op) (some ty) tys (a :: b :: rest) = .val (some (op.run B.types ty ty a b)) m := by
  have h0 := param_false_of_irTy_list (T := B.types) (Or.inl ⟨op, rfl⟩) ht_opq htys
  dsimp only [Ir.act]
  split
  · rename_i hp; simp only [Option.getD_some] at hp; exact absurd (h0.symm.trans hp) Bool.false_ne_true
  · rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem act_total_un_exact {F : Ir.Fixed} {B : Ir.Tables} {m : Ir.Mem} {fill : Ir.Raw}
    {op : Ir.Total} {ty : Ir.Ty} {tys : List (Option Ir.Ty)} {a : Ir.Val} {rest : List Ir.Val}
    (ht_opq : (B.types.key ty).opaque = false)
    (htys : ∀ u ∈ tys, match u with | some t => (B.types.key t).opaque = false | none => True)
    (hop : op = .not ∨ op = .clz ∨ op = .reverseBits ∨ op = .bswap) :
    Ir.act F B m fill (.total op) (some ty) tys (a :: rest) = .val (some (op.run B.types ty ty a a)) m := by
  have h0 := param_false_of_irTy_list (T := B.types) (Or.inl ⟨op, rfl⟩) ht_opq htys
  dsimp only [Ir.act]
  split
  · rename_i hp; simp only [Option.getD_some] at hp; exact absurd (h0.symm.trans hp) Bool.false_ne_true
  · rcases hop with rfl | rfl | rfl | rfl <;> rfl

private theorem act_total_cmp_exact {F : Ir.Fixed} {B : Ir.Tables} {m : Ir.Mem} {fill : Ir.Raw}
    {op : Ir.Total} {ty t0 : Ir.Ty} {tys : List (Option Ir.Ty)} {a b : Ir.Val} {rest : List Ir.Val}
    (ht_opq : (B.types.key ty).opaque = false)
    (htys : ∀ u ∈ tys, match u with | some t => (B.types.key t).opaque = false | none => True)
    (ht0 : tys[0]? = some (some t0))
    (hop : op = .eq ∨ op = .ne ∨ op = .lt ∨ op = .le ∨ op = .gt ∨ op = .ge) :
    Ir.act F B m fill (.total op) (some ty) tys (a :: b :: rest) = .val (some (op.run B.types ty t0 a b)) m := by
  have hd : (tys.getD 0 none).getD 0 = t0 := by
    rw [List.getD_eq_getElem?_getD, ht0]; rfl
  have h0 := param_false_of_irTy_list (T := B.types) (Or.inl ⟨op, rfl⟩) ht_opq htys
  dsimp only [Ir.act]
  split
  · rename_i hp; simp only [Option.getD_some] at hp; exact absurd (h0.symm.trans hp) Bool.false_ne_true
  · simp only [Option.getD_some, List.getD_cons_zero, List.getD_cons_succ, hd]

private theorem bind_ir_res_step {T : Ir.Types} {ρ : SymEnv} {irEnv : Ir.Env}
    {symEnv : List (Ir.Vid × Ir.Ty × SymExpr)} {inst : Ir.Inst}
    {val : Ir.Val} {rty : Ir.Ty} {e : SymExpr} {memId : Nat}
    (hrty : inst.ty = some rty)
    (henv : IrEnvFindRel T ρ irEnv symEnv)
    (henvLe : IrEnvMemLe memId symEnv)
    (hvr : ValRep T rty val (evalSymExpr ρ e))
    (heLe : exprMemLe memId e) :
    IrEnvFindRel T ρ (irEnv.set inst.res (some val))
      (match inst.res, inst.ty with | some v, some ty => (v, ty, simpConst e) :: symEnv | _, _ => symEnv) ∧
    IrEnvMemLe memId
      (match inst.res, inst.ty with | some v, some ty => (v, ty, simpConst e) :: symEnv | _, _ => symEnv) := by
  cases hres : inst.res with
  | none =>
    exact ⟨henv, henvLe⟩
  | some v =>
    rw [hrty]
    exact ⟨irEnvFindRel_bind_res (res := some v) henv hvr, irEnvMemLe_bind_res (res := some v) (tyOpt := some rty) henvLe heLe⟩

private theorem run_total_bin_arith_case {W : Ir.World} {M : Ir.Module} {f : Ir.FnId} {blk : Ir.Bid}
    {blocks : Array Ir.Block} {L : Layout} {c : Code} {aTpl : A64.State}
    {b : Ir.Block} {pos : Nat} {inst : Ir.Inst} {rest : List Ir.Inst}
    {irEnv : Ir.Env} {m : Ir.Mem} {symEnv : List (Ir.Vid × Ir.Ty × SymExpr)} {ρ : SymEnv}
    {path : SymCond} {writes : List SymWrite} {reads : List SymRead} {memId : Nat} {n : RunLen}
    {nonNegVars : List Nat} {outs : List IrSymOutcome} {endOut : Ir.End → Prop}
    {top : Ir.Total} {sop : SymBin}
    (htop : top = .addWrap ∨ top = .subWrap ∨ top = .mulWrap)
    (hpair : (top = .addWrap ∧ sop = .add) ∨ (top = .subWrap ∧ sop = .sub) ∨ (top = .mulWrap ∧ sop = .mul))
    (hop : inst.op = .total top)
    (hbM : M.block? f blk = some b) (hdrop : b.insts.toList.drop pos = inst :: rest)
    (hns : inst.op ≠ .slot)
    (hty_sc : match inst.ty with | some t => isScalarTy M.tab.types t = true | none => True)
    (htys_opq : ∀ u ∈ inst.tys, match u with | some t => (M.tab.types.key t).opaque = false | none => True)
    (hrun : (if !isWd32Or64 (inst.ty.map M.tab.types.key) then Except.error (Refusal.unsupportedIrOp blk pos inst.op)
      else match inst.ty,
        (match inst.args[0]? with | some o => irOpndSym M symEnv o | none => none),
        (match inst.args[1]? with | some o => irOpndSym M symEnv o | none => none) with
      | some ty, some a, some b_ =>
        if !argMatchesTy M.tab.types ty a || !argMatchesTy M.tab.types ty b_ then
          Except.error (Refusal.unsupportedIrOp blk pos inst.op)
        else
          runIrInsts M f blk blocks nonNegVars rest (pos + 1)
            (match inst.res, inst.ty with
              | some v, some ty' =>
                (v, ty', simpConst (canonizeIrInt (inst.ty.map M.tab.types.key)
                  (.bin sop (match inst.ty.map M.tab.types.key with
                    | some (.int _ .w64) | some (.int _ .size) | some (.ref _ _) | some (.ptr _ _) => A64.Width.x
                    | _ => A64.Width.w) a.expr b_.expr))) :: symEnv
              | _, _ => symEnv)
            path writes reads memId
      | _, _, _ => Except.error (Refusal.unsupportedIrOp blk pos inst.op)) = .ok outs)
    (henv : IrEnvFindRel M.tab.types ρ irEnv symEnv) (henvLe : IrEnvMemLe memId symEnv)
    (hEnds : IrEndsInitN W M n ⟨[⟨f, blk, pos, irEnv, [], .none⟩], m⟩ endOut)
    (hih : ∀ {irEnv' symEnv'},
      runIrInsts M f blk blocks nonNegVars rest (pos + 1) symEnv' path writes reads memId = .ok outs →
      IrEnvFindRel M.tab.types ρ irEnv' symEnv' → IrEnvMemLe memId symEnv' →
      IrEndsInitN W M n.pred ⟨[⟨f, blk, pos + 1, irEnv', [], .none⟩], m⟩ endOut →
      ∃ io ∈ outs, IrSymRunRes W M f L c aTpl ρ memId n endOut io) :
    ∃ io ∈ outs, IrSymRunRes W M f L c aTpl ρ memId n endOut io := by
  cases hwd : isWd32Or64 (inst.ty.map M.tab.types.key) with
  | false => rw [hwd] at hrun; simp at hrun
  | true =>
    rw [hwd] at hrun; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hrun
    unfold isWd32Or64 at hwd
    cases hty : inst.ty with
    | none => rw [hty] at hrun; cases hrun
    | some ty =>
      rw [hty] at hwd hrun hty_sc; dsimp only [Option.map] at hwd hrun
      obtain ⟨s, bw, hk, h3264⟩ := isWd32Or64_spec hwd
      have htopq := key_opaque_false_of_scalar hty_sc
      cases h0 : inst.args[0]? with
      | none => rw [h0] at hrun; cases hrun
      | some o0 =>
        cases ha : irOpndSym M symEnv o0 with
        | none => rw [h0] at hrun; dsimp only at hrun; rw [ha] at hrun; cases hrun
        | some a =>
          cases h1 : inst.args[1]? with
          | none => rw [h0] at hrun; dsimp only at hrun; rw [ha, h1] at hrun; cases hrun
          | some o1 =>
            cases hb : irOpndSym M symEnv o1 with
            | none => rw [h0] at hrun; dsimp only at hrun; rw [ha, h1] at hrun; dsimp only at hrun; rw [hb] at hrun; cases hrun
            | some b_ =>
              rw [h0] at hrun; dsimp only at hrun; rw [ha, h1] at hrun; dsimp only at hrun; rw [hb] at hrun; dsimp only at hrun
              by_cases hm : (!argMatchesTy M.tab.types ty a || !argMatchesTy M.tab.types ty b_) = true
              · rw [if_pos hm] at hrun; cases hrun
              · rw [if_neg hm] at hrun
                have ⟨hma, hmb⟩ : argMatchesTy M.tab.types ty a = true ∧ argMatchesTy M.tab.types ty b_ = true := by
                  cases h1' : argMatchesTy M.tab.types ty a <;> cases h2' : argMatchesTy M.tab.types ty b_ <;> simp_all
                have hra := argMatchesTy_sound (irOpndSym_sound_find (F := W.toFixed) henv ha) hma
                have hrb := argMatchesTy_sound (irOpndSym_sound_find (F := W.toFixed) henv hb) hmb
                have haLe := irOpndSym_memLe henvLe ha
                have hbLe := irOpndSym_memLe henvLe hb
                have hpair' : (top = .addWrap ∧ sop = .add) ∨ (top = .subWrap ∧ sop = .sub) ∨
                    (top = .mulWrap ∧ sop = .mul) ∨ (top = .and ∧ sop = .and) ∨
                    (top = .or ∧ sop = .or) ∨ (top = .xor ∧ sop = .xor) := by
                  rcases hpair with h | h | h
                  · exact Or.inl h
                  · exact Or.inr (Or.inl h)
                  · exact Or.inr (Or.inr (Or.inl h))
                have hvr := total_arith_bit_sound hk h3264 hra hrb top sop hpair'
                simp only [Option.map_some, hk] at hrun
                have htop_bin : top = .addWrap ∨ top = .subWrap ∨ top = .mulWrap ∨ top = .and ∨
                    top = .or ∨ top = .xor ∨ top = .shlWrap ∨ top = .shrWrap ∨ top = .rotr := by
                  rcases htop with rfl | rfl | rfl <;> simp
                obtain ⟨ar, har⟩ := args_get_two h0 h1
                obtain ⟨n1, hn1, hnext⟩ := irEndsInitN_step_next hEnds (fun ch => by
                  rw [step_inst_eq hbM hdrop hns, hop, hty]
                  simp only [Ir.stepAct, har, List.map_cons]
                  rw [act_total_bin_exact htopq htys_opq htop_bin])
                have hfr : (Ir.Frame.mk f blk pos irEnv [] .none).after inst.res
                    (some (top.run M.tab.types ty ty (Ir.opnd W.toFixed M.tab irEnv o0) (Ir.opnd W.toFixed M.tab irEnv o1))) =
                    ⟨f, blk, pos + 1, irEnv.set inst.res
                      (some (top.run M.tab.types ty ty (Ir.opnd W.toFixed M.tab irEnv o0) (Ir.opnd W.toFixed M.tab irEnv o1))), [], .none⟩ := rfl
                rw [hfr] at hnext
                have hcanLe : exprMemLe memId (canonizeIrInt (some (M.tab.types.key ty)) (.bin sop (match bw with | .w32 => .w | _ => .x) a.expr b_.expr)) :=
                  canonizeIrInt_memLe _ (exprMemLe_bin _ _ haLe hbLe)
                rcases h3264 with rfl | rfl | rfl <;> (
                  have ⟨hrel', hle'⟩ := bind_ir_res_step hty henv henvLe hvr hcanLe
                  simp only [hty, hk] at hrel' hle'
                  exact hih hrun hrel' hle' (by subst hn1; simpa [Ir.Frame.after] using hnext))

private theorem run_total_bin_bit_case {W : Ir.World} {M : Ir.Module} {f : Ir.FnId} {blk : Ir.Bid}
    {blocks : Array Ir.Block} {L : Layout} {c : Code} {aTpl : A64.State}
    {b : Ir.Block} {pos : Nat} {inst : Ir.Inst} {rest : List Ir.Inst}
    {irEnv : Ir.Env} {m : Ir.Mem} {symEnv : List (Ir.Vid × Ir.Ty × SymExpr)} {ρ : SymEnv}
    {path : SymCond} {writes : List SymWrite} {reads : List SymRead} {memId : Nat} {n : RunLen}
    {nonNegVars : List Nat} {outs : List IrSymOutcome} {endOut : Ir.End → Prop}
    {top : Ir.Total} {sop : SymBin}
    (hpair : (top = .and ∧ sop = .and) ∨ (top = .or ∧ sop = .or) ∨ (top = .xor ∧ sop = .xor))
    (hop : inst.op = .total top)
    (hbM : M.block? f blk = some b) (hdrop : b.insts.toList.drop pos = inst :: rest)
    (hns : inst.op ≠ .slot)
    (hty_sc : match inst.ty with | some t => isScalarTy M.tab.types t = true | none => True)
    (htys_opq : ∀ u ∈ inst.tys, match u with | some t => (M.tab.types.key t).opaque = false | none => True)
    (hrun : (if !isIntOrBool (inst.ty.map M.tab.types.key) then Except.error (Refusal.unsupportedIrOp blk pos inst.op)
      else match inst.ty,
        (match inst.args[0]? with | some o => irOpndSym M symEnv o | none => none),
        (match inst.args[1]? with | some o => irOpndSym M symEnv o | none => none) with
      | some ty, some a, some b_ =>
        if !argMatchesTy M.tab.types ty a || !argMatchesTy M.tab.types ty b_ then
          Except.error (Refusal.unsupportedIrOp blk pos inst.op)
        else
          runIrInsts M f blk blocks nonNegVars rest (pos + 1)
            (match inst.res, inst.ty with
              | some v, some ty' =>
                (v, ty', simpConst (canonizeIrInt (inst.ty.map M.tab.types.key)
                  (.bin sop (match inst.ty.map M.tab.types.key with
                    | some (.int _ .w64) | some (.int _ .size) | some (.ref _ _) | some (.ptr _ _) => A64.Width.x
                    | _ => A64.Width.w) a.expr b_.expr))) :: symEnv
              | _, _ => symEnv)
            path writes reads memId
      | _, _, _ => Except.error (Refusal.unsupportedIrOp blk pos inst.op)) = .ok outs)
    (henv : IrEnvFindRel M.tab.types ρ irEnv symEnv) (henvLe : IrEnvMemLe memId symEnv)
    (hEnds : IrEndsInitN W M n ⟨[⟨f, blk, pos, irEnv, [], .none⟩], m⟩ endOut)
    (hih : ∀ {irEnv' symEnv'},
      runIrInsts M f blk blocks nonNegVars rest (pos + 1) symEnv' path writes reads memId = .ok outs →
      IrEnvFindRel M.tab.types ρ irEnv' symEnv' → IrEnvMemLe memId symEnv' →
      IrEndsInitN W M n.pred ⟨[⟨f, blk, pos + 1, irEnv', [], .none⟩], m⟩ endOut →
      ∃ io ∈ outs, IrSymRunRes W M f L c aTpl ρ memId n endOut io) :
    ∃ io ∈ outs, IrSymRunRes W M f L c aTpl ρ memId n endOut io := by
  cases hwd : isIntOrBool (inst.ty.map M.tab.types.key) with
  | false => rw [hwd] at hrun; simp at hrun
  | true =>
    rw [hwd] at hrun; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hrun
    unfold isIntOrBool at hwd
    cases hty : inst.ty with
    | none => rw [hty] at hrun; cases hrun
    | some ty =>
      rw [hty] at hwd hrun hty_sc; dsimp only [Option.map] at hwd hrun
      have htopq := key_opaque_false_of_scalar hty_sc
      cases h0 : inst.args[0]? with
      | none => rw [h0] at hrun; cases hrun
      | some o0 =>
        cases ha : irOpndSym M symEnv o0 with
        | none => rw [h0] at hrun; dsimp only at hrun; rw [ha] at hrun; cases hrun
        | some a =>
          cases h1 : inst.args[1]? with
          | none => rw [h0] at hrun; dsimp only at hrun; rw [ha, h1] at hrun; cases hrun
          | some o1 =>
            cases hb : irOpndSym M symEnv o1 with
            | none => rw [h0] at hrun; dsimp only at hrun; rw [ha, h1] at hrun; dsimp only at hrun; rw [hb] at hrun; cases hrun
            | some b_ =>
              rw [h0] at hrun; dsimp only at hrun; rw [ha, h1] at hrun; dsimp only at hrun; rw [hb] at hrun; dsimp only at hrun
              by_cases hm : (!argMatchesTy M.tab.types ty a || !argMatchesTy M.tab.types ty b_) = true
              · rw [if_pos hm] at hrun; cases hrun
              · rw [if_neg hm] at hrun
                have ⟨hma, hmb⟩ : argMatchesTy M.tab.types ty a = true ∧ argMatchesTy M.tab.types ty b_ = true := by
                  cases h1' : argMatchesTy M.tab.types ty a <;> cases h2' : argMatchesTy M.tab.types ty b_ <;> simp_all
                have hra := argMatchesTy_sound (irOpndSym_sound_find (F := W.toFixed) henv ha) hma
                have hrb := argMatchesTy_sound (irOpndSym_sound_find (F := W.toFixed) henv hb) hmb
                have haLe := irOpndSym_memLe henvLe ha
                have hbLe := irOpndSym_memLe henvLe hb
                have htop_bin : top = .addWrap ∨ top = .subWrap ∨ top = .mulWrap ∨ top = .and ∨
                    top = .or ∨ top = .xor ∨ top = .shlWrap ∨ top = .shrWrap ∨ top = .rotr := by
                  rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
                obtain ⟨ar, har⟩ := args_get_two h0 h1
                obtain ⟨n1, hn1, hnext⟩ := irEndsInitN_step_next hEnds (fun ch => by
                  rw [step_inst_eq hbM hdrop hns, hop, hty]
                  simp only [Ir.stepAct, har, List.map_cons]
                  rw [act_total_bin_exact htopq htys_opq htop_bin])
                have hfr : (Ir.Frame.mk f blk pos irEnv [] .none).after inst.res
                    (some (top.run M.tab.types ty ty (Ir.opnd W.toFixed M.tab irEnv o0) (Ir.opnd W.toFixed M.tab irEnv o1))) =
                    ⟨f, blk, pos + 1, irEnv.set inst.res
                      (some (top.run M.tab.types ty ty (Ir.opnd W.toFixed M.tab irEnv o0) (Ir.opnd W.toFixed M.tab irEnv o1))), [], .none⟩ := rfl
                rw [hfr] at hnext
                have hcanLe : ∀ wd, exprMemLe memId (canonizeIrInt (some (M.tab.types.key ty)) (.bin sop wd a.expr b_.expr)) :=
                  fun wd => canonizeIrInt_memLe _ (exprMemLe_bin _ _ haLe hbLe)
                rcases isIntOrBool_spec hwd with hbool | ⟨s, bw, hk⟩
                · have hvr := total_bool_bit_sound hbool hra hrb top sop hpair
                  have hw_eq : (match some (M.tab.types.key ty) with
                    | some (.int _ .w64) | some (.int _ .size) | some (.ref _ _) | some (.ptr _ _) => A64.Width.x
                    | _ => A64.Width.w) = A64.Width.w := by rw [hbool]
                  rw [hw_eq] at hrun
                  have ⟨hrel', hle'⟩ := bind_ir_res_step hty henv henvLe hvr (hcanLe .w)
                  simp only [hty] at hrel' hle'
                  exact hih hrun hrel' hle' (by subst hn1; simpa [Ir.Frame.after] using hnext)
                · by_cases h3264 : bw = .w32 ∨ bw = .w64 ∨ bw = .size
                  · have hpair' : (top = .addWrap ∧ sop = .add) ∨ (top = .subWrap ∧ sop = .sub) ∨
                        (top = .mulWrap ∧ sop = .mul) ∨ (top = .and ∧ sop = .and) ∨
                        (top = .or ∧ sop = .or) ∨ (top = .xor ∧ sop = .xor) := by
                      rcases hpair with h | h | h
                      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
                    have hvr := total_arith_bit_sound hk h3264 hra hrb top sop hpair'
                    simp only [Option.map_some, hk] at hrun
                    rcases h3264 with rfl | rfl | rfl <;> (
                      have ⟨hrel', hle'⟩ := bind_ir_res_step hty henv henvLe hvr (hcanLe _)
                      simp only [hty, hk] at hrel' hle'
                      exact hih hrun hrel' hle' (by subst hn1; simpa [Ir.Frame.after] using hnext))
                  · have hlt32 : bw.bits < 32 := by cases bw <;> simp_all [Ir.IntW.bits]
                    have hw_eq : (match some (M.tab.types.key ty) with
                      | some (.int _ .w64) | some (.int _ .size) | some (.ref _ _) | some (.ptr _ _) => A64.Width.x
                      | _ => A64.Width.w) = A64.Width.w := by
                      rw [hk]; cases bw <;> simp_all
                    rw [hw_eq] at hrun
                    have hvr := total_narrow_bit_sound hk hlt32 hra hrb top sop hpair
                    have ⟨hrel', hle'⟩ := bind_ir_res_step hty henv henvLe hvr (hcanLe .w)
                    simp only [hty] at hrel' hle'
                    exact hih hrun hrel' hle' (by subst hn1; simpa [Ir.Frame.after] using hnext)


private theorem load_scalar_fill_irrel {T : Ir.Types} {m : Ir.Mem} {ty : Ir.Ty}
    {addr : BitVec 64} {sz : Nat} {fill1 fill2 : Ir.Raw}
    (hsz : (T.lay ty).size = sz) (hsw : scalarByteWidth T ty = some sz)
    (hinit : ∀ j, j < sz → (m.byte (addr + BitVec.ofNat 64 j)).isSome = true) :
    T.load ty (m.raw addr fill1) = T.load ty (m.raw addr fill2) := by
  have hdepth : ∃ d, T.depth = d + 1 := ⟨T.keys.size, rfl⟩
  obtain ⟨d, hd⟩ := hdepth
  unfold Ir.Types.load
  rw [hd]
  unfold Ir.Types.decode
  have hraw_eq : ∀ j, j < sz → m.raw addr fill1 j = m.raw addr fill2 j := by
    intro j hj
    have hi := hinit j hj
    cases hb : m.byte (addr + BitVec.ofNat 64 j) with
    | none => simp [hb] at hi
    | some b => simp [Ir.Mem.raw, hb]
  have hnat_eq : ∀ n, n ≤ sz → (m.raw addr fill1).nat 0 n = (m.raw addr fill2).nat 0 n := by
    intro n hn
    unfold Ir.Raw.nat Ir.Raw.at Ir.nat
    congr 1
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    rw [Nat.zero_add]
    exact hraw_eq j (by omega)
  unfold scalarByteWidth at hsw
  cases hk : T.key ty with
  | int s bw =>
    simp only [hk] at hsw ⊢
    have hle : bw.bits / 8 ≤ sz := by cases bw <;> simp_all [Ir.IntW.bits] <;> cases hsw <;> decide
    simp only [hnat_eq (bw.bits / 8) hle]
  | bool =>
    simp only [hk] at hsw ⊢
    have h1 : 1 ≤ sz := by cases hsw; decide
    simp only [hraw_eq 0 (by omega)]
  | char =>
    simp only [hk] at hsw ⊢
    have h4 : 4 ≤ sz := by cases hsw; decide
    simp only [hnat_eq 4 h4]
  | ref _ u =>
    simp only [hk] at hsw ⊢
    cases hwu : T.wide u with
    | true => simp [hwu] at hsw
    | false =>
      simp only [hwu, Bool.false_eq_true, ite_false] at hsw ⊢
      have h8 : 8 ≤ sz := by cases hsw; decide
      have hword : (m.raw addr fill1).word 0 = (m.raw addr fill2).word 0 := by
        unfold Ir.Raw.word; rw [hnat_eq 8 h8]
      simp only [hword]
  | ptr _ u =>
    simp only [hk] at hsw ⊢
    cases hwu : T.wide u with
    | true => simp [hwu] at hsw
    | false =>
      simp only [hwu, Bool.false_eq_true, ite_false] at hsw ⊢
      have h8 : 8 ≤ sz := by cases hsw; decide
      have hword : (m.raw addr fill1).word 0 = (m.raw addr fill2).word 0 := by
        unfold Ir.Raw.word; rw [hnat_eq 8 h8]
      simp only [hword]
  | _ => simp [hk] at hsw

private theorem isNonNegArg_nonneg {T : Ir.Types} {ρ : SymEnv} {nn : List Nat}
    {arg : IrSymArg} {v : Ir.Val}
    (hnnOk : NonNegVarsOk ρ nn) (harg : IrArgRel T ρ arg v) (hnn : isNonNegArg nn arg = true) :
    0 ≤ v.toInt ∧ (evalSymExpr ρ arg.expr).toNat = v.toInt.toNat ∧ v.toInt < 2 ^ 63 := by
  have h0 : 0 ≤ (evalSymExpr ρ arg.expr).toInt := (isNonNegArg_sound hnnOk harg hnn).1
  have hlt63 : (evalSymExpr ρ arg.expr).toNat < 2 ^ 63 := by
    have := (evalSymExpr ρ arg.expr).isLt
    unfold BitVec.toInt at h0
    split at h0 <;> omega
  have heq_bv : (evalSymExpr ρ arg.expr).toInt = ((evalSymExpr ρ arg.expr).toNat : Int) := by
    unfold BitVec.toInt; split <;> omega
  cases harg with
  | @lit z hlo hhi =>
    simp only [isNonNegArg, Bool.and_eq_true, decide_eq_true_eq] at hnn
    have hto : (BitVec.ofInt 64 z).toNat = z.toNat := by
      rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt hnn.1 (by omega)]
    exact ⟨hnn.1, by simp [Ir.Val.toInt, IrSymArg.expr, evalSymExpr, hto], hnn.2⟩
  | typed hv =>
    rename_i ty e
    have hti := valRep_toInt_eq hv
    cases hk : T.key ty with
    | int s bw =>
      rw [hk] at hti
      cases s
      · have hvi : v.toInt = ((evalSymExpr ρ e).toNat : Int) := hti
        rw [hvi]; exact ⟨Int.natCast_nonneg _, by simp [IrSymArg.expr], by exact_mod_cast hlt63⟩
      · have hvi : v.toInt = ((evalSymExpr ρ e).toNat : Int) := hti.trans heq_bv
        rw [hvi]; exact ⟨Int.natCast_nonneg _, by simp [IrSymArg.expr], by exact_mod_cast hlt63⟩
    | bool =>
      unfold ValRep at hv; rw [hk] at hv
      cases v <;> try exact hv.elim
      rename_i bv; cases bv <;> simp_all [Ir.Val.toInt, IrSymArg.expr, BitVec.toNat_ofNat]
    | char =>
      rw [hk] at hti; rw [hti]; exact ⟨Int.natCast_nonneg _, by simp [IrSymArg.expr], by exact_mod_cast hlt63⟩
    | ref _ u =>
      unfold ValRep at hv; rw [hk] at hv
      cases v <;> try exact hv.elim
      rename_i addr; have hvw : evalSymExpr ρ e = addr := hv.2
      have hval : (Ir.Val.addr addr).toInt = (addr.toNat : Int) := rfl
      rw [hval]
      have hlt : addr.toNat < 2 ^ 63 := by simpa [IrSymArg.expr, hvw] using hlt63
      exact ⟨Int.natCast_nonneg _, by simp [IrSymArg.expr, hvw], by exact_mod_cast hlt⟩
    | ptr _ u =>
      unfold ValRep at hv; rw [hk] at hv
      cases v <;> try exact hv.elim
      rename_i addr; have hvw : evalSymExpr ρ e = addr := hv.2
      have hval : (Ir.Val.addr addr).toInt = (addr.toNat : Int) := rfl
      rw [hval]
      have hlt : addr.toNat < 2 ^ 63 := by simpa [IrSymArg.expr, hvw] using hlt63
      exact ⟨Int.natCast_nonneg _, by simp [IrSymArg.expr, hvw], by exact_mod_cast hlt⟩
    | _ => unfold ValRep at hv; rw [hk] at hv; exact hv.elim

private theorem countArg_nonneg {T : Ir.Types} {ρ : SymEnv} {nn : List Nat} {arg : IrSymArg} {v : Ir.Val}
    (hnnOk : NonNegVarsOk ρ nn) (harg : IrArgRel T ρ arg v) (hnn : countArg T nn arg = true) :
    0 ≤ v.toInt ∧ (evalSymExpr ρ arg.expr).toNat = v.toInt.toNat := by
  unfold countArg at hnn
  rcases (Bool.or_eq_true _ _).mp hnn with h | h
  · have := isNonNegArg_nonneg hnnOk harg h
    exact ⟨this.1, this.2.1⟩
  · cases harg with
    | lit hlo hhi => cases h
    | typed hv =>
      rename_i ty e
      have hti := valRep_toInt_eq hv
      cases hk : T.key ty with
      | int s bw =>
        cases s with
        | true => simp only [hk] at h; cases h
        | false =>
          rw [hk] at hti
          have hvi : v.toInt = ((evalSymExpr ρ e).toNat : Int) := hti
          rw [hvi]
          exact ⟨Int.natCast_nonneg _, by simp [IrSymArg.expr]⟩
      | _ => simp only [hk] at h; cases h

private theorem run_total_un_case {W : Ir.World} {M : Ir.Module} {f : Ir.FnId} {blk : Ir.Bid}
    {blocks : Array Ir.Block} {L : Layout} {c : Code} {aTpl : A64.State}
    {b : Ir.Block} {pos : Nat} {inst : Ir.Inst} {rest : List Ir.Inst}
    {irEnv : Ir.Env} {m : Ir.Mem} {symEnv : List (Ir.Vid × Ir.Ty × SymExpr)} {ρ : SymEnv}
    {path : SymCond} {writes : List SymWrite} {reads : List SymRead} {memId : Nat} {n : RunLen}
    {nonNegVars : List Nat} {outs : List IrSymOutcome} {endOut : Ir.End → Prop}
    {top : Ir.Total} {sop : SymUn}
    (htop : top = .not ∨ top = .clz ∨ top = .reverseBits)
    (hop : inst.op = .total top)
    (hbM : M.block? f blk = some b) (hdrop : b.insts.toList.drop pos = inst :: rest)
    (hns : inst.op ≠ .slot)
    (hty_sc : match inst.ty with | some t => isScalarTy M.tab.types t = true | none => True)
    (htys_opq : ∀ u ∈ inst.tys, match u with | some t => (M.tab.types.key t).opaque = false | none => True)
    (hvr_fn : ∀ {ty : Ir.Ty} {s : Bool} {bw : Ir.IntW} {a : Ir.Val} {ea : SymExpr},
      M.tab.types.key ty = .int s bw → (bw = .w32 ∨ bw = .w64 ∨ bw = .size) →
      ValRep M.tab.types ty a (evalSymExpr ρ ea) →
      ValRep M.tab.types ty (top.run M.tab.types ty ty a a)
        (evalSymExpr ρ (canonizeIrInt (some (M.tab.types.key ty))
          (.un sop (match bw with | .w32 => .w | _ => .x) ea))))
    (hrun : (if !isWd32Or64 (inst.ty.map M.tab.types.key) then Except.error (Refusal.unsupportedIrOp blk pos inst.op)
      else match inst.ty,
        (match inst.args[0]? with | some o => irOpndSym M symEnv o | none => none) with
      | some ty, some a =>
        if !argMatchesTy M.tab.types ty a then
          Except.error (Refusal.unsupportedIrOp blk pos inst.op)
        else
          runIrInsts M f blk blocks nonNegVars rest (pos + 1)
            (match inst.res, inst.ty with
              | some v, some ty' =>
                (v, ty', simpConst (canonizeIrInt (inst.ty.map M.tab.types.key)
                  (.un sop (match inst.ty.map M.tab.types.key with
                    | some (.int _ .w64) | some (.int _ .size) | some (.ref _ _) | some (.ptr _ _) => A64.Width.x
                    | _ => A64.Width.w) a.expr))) :: symEnv
              | _, _ => symEnv)
            path writes reads memId
      | _, _ => Except.error (Refusal.unsupportedIrOp blk pos inst.op)) = .ok outs)
    (henv : IrEnvFindRel M.tab.types ρ irEnv symEnv) (henvLe : IrEnvMemLe memId symEnv)
    (hEnds : IrEndsInitN W M n ⟨[⟨f, blk, pos, irEnv, [], .none⟩], m⟩ endOut)
    (hih : ∀ {irEnv' symEnv'},
      runIrInsts M f blk blocks nonNegVars rest (pos + 1) symEnv' path writes reads memId = .ok outs →
      IrEnvFindRel M.tab.types ρ irEnv' symEnv' → IrEnvMemLe memId symEnv' →
      IrEndsInitN W M n.pred ⟨[⟨f, blk, pos + 1, irEnv', [], .none⟩], m⟩ endOut →
      ∃ io ∈ outs, IrSymRunRes W M f L c aTpl ρ memId n endOut io) :
    ∃ io ∈ outs, IrSymRunRes W M f L c aTpl ρ memId n endOut io := by
  cases hwd : isWd32Or64 (inst.ty.map M.tab.types.key) with
  | false => rw [hwd] at hrun; simp at hrun
  | true =>
    rw [hwd] at hrun; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hrun
    unfold isWd32Or64 at hwd
    cases hty : inst.ty with
    | none => rw [hty] at hrun; cases hrun
    | some ty =>
      rw [hty] at hwd hrun hty_sc; dsimp only [Option.map] at hwd hrun
      obtain ⟨s, bw, hk, h3264⟩ := isWd32Or64_spec hwd
      have htopq := key_opaque_false_of_scalar hty_sc
      cases h0 : inst.args[0]? with
      | none => rw [h0] at hrun; cases hrun
      | some o0 =>
        cases ha : irOpndSym M symEnv o0 with
        | none => rw [h0] at hrun; dsimp only at hrun; rw [ha] at hrun; cases hrun
        | some a =>
          rw [h0] at hrun; dsimp only at hrun; rw [ha] at hrun; dsimp only at hrun
          by_cases hm : (!argMatchesTy M.tab.types ty a) = true
          · rw [if_pos hm] at hrun; cases hrun
          · rw [if_neg hm] at hrun
            have hma : argMatchesTy M.tab.types ty a = true := by cases h : argMatchesTy M.tab.types ty a <;> simp_all
            have hra := argMatchesTy_sound (irOpndSym_sound_find (F := W.toFixed) henv ha) hma
            have hvr := hvr_fn hk h3264 hra
            simp only [Option.map_some, hk] at hrun
            cases har : inst.args with
            | nil => simp [har] at h0
            | cons x xs =>
              simp [har] at h0; subst h0
              have htop_u : top = .not ∨ top = .clz ∨ top = .reverseBits ∨ top = .bswap := by
                rcases htop with rfl | rfl | rfl <;> simp
              obtain ⟨n1, hn1, hnext⟩ := irEndsInitN_step_next hEnds (fun ch => by
                rw [step_inst_eq hbM hdrop hns, hop, hty]; simp only [Ir.stepAct, har, List.map_cons]
                rw [act_total_un_exact htopq htys_opq htop_u])
              have hcanLe : exprMemLe memId (canonizeIrInt (some (M.tab.types.key ty)) (.un sop (match bw with | .w32 => .w | _ => .x) a.expr)) :=
                canonizeIrInt_memLe (some (M.tab.types.key ty)) (exprMemLe_un _ _ (irOpndSym_memLe henvLe ha))
              rcases h3264 with rfl | rfl | rfl <;> (
                have ⟨hrel', hle'⟩ := bind_ir_res_step hty henv henvLe hvr hcanLe
                simp only [hty, hk] at hrel' hle'
                exact hih hrun hrel' hle' (by subst hn1; simpa [Ir.Frame.after] using hnext))

private theorem run_total_shift_case {W : Ir.World} {M : Ir.Module} {f : Ir.FnId} {blk : Ir.Bid}
    {blocks : Array Ir.Block} {L : Layout} {c : Code} {aTpl : A64.State}
    {b : Ir.Block} {pos : Nat} {inst : Ir.Inst} {rest : List Ir.Inst}
    {irEnv : Ir.Env} {m : Ir.Mem} {symEnv : List (Ir.Vid × Ir.Ty × SymExpr)} {ρ : SymEnv}
    {path : SymCond} {writes : List SymWrite} {reads : List SymRead} {memId : Nat} {n : RunLen}
    {nonNegVars : List Nat} {outs : List IrSymOutcome} {endOut : Ir.End → Prop}
    {top : Ir.Total}
    (htop : top = .shlWrap ∨ top = .shrWrap ∨ top = .rotr)
    (hop : inst.op = .total top)
    (hbM : M.block? f blk = some b) (hdrop : b.insts.toList.drop pos = inst :: rest)
    (hns : inst.op ≠ .slot)
    (hty_sc : match inst.ty with | some t => isScalarTy M.tab.types t = true | none => True)
    (htys_opq : ∀ u ∈ inst.tys, match u with | some t => (M.tab.types.key t).opaque = false | none => True)
    (hrun : (if !isWd32Or64 (inst.ty.map M.tab.types.key) then Except.error (Refusal.unsupportedIrOp blk pos inst.op)
      else match inst.ty,
        (match inst.args[0]? with | some o => irOpndSym M symEnv o | none => none),
        (match inst.args[1]? with | some o => irOpndSym M symEnv o | none => none) with
      | some ty, some a, some b_ =>
        if !argMatchesTy M.tab.types ty a || !argIsIntOrLit64 M.tab.types b_ then
          Except.error (Refusal.unsupportedIrOp blk pos inst.op)
        else
          runIrInsts M f blk blocks nonNegVars rest (pos + 1)
            (match inst.res, inst.ty with
              | some v, some ty' =>
                (v, ty', simpConst (canonizeIrInt (inst.ty.map M.tab.types.key)
                  (.bin (match top, inst.ty.map M.tab.types.key with
                    | .shlWrap, _ => .lsl
                    | .rotr, _ => .ror
                    | _, some (.int true _) => .asr
                    | _, _ => .lsr)
                    (match inst.ty.map M.tab.types.key with
                      | some (.int _ .w64) | some (.int _ .size) | some (.ref _ _) | some (.ptr _ _) => A64.Width.x
                      | _ => A64.Width.w) a.expr b_.expr))) :: symEnv
              | _, _ => symEnv)
            path writes reads memId
      | _, _, _ => Except.error (Refusal.unsupportedIrOp blk pos inst.op)) = .ok outs)
    (henv : IrEnvFindRel M.tab.types ρ irEnv symEnv) (henvLe : IrEnvMemLe memId symEnv)
    (hEnds : IrEndsInitN W M n ⟨[⟨f, blk, pos, irEnv, [], .none⟩], m⟩ endOut)
    (hih : ∀ {irEnv' symEnv'},
      runIrInsts M f blk blocks nonNegVars rest (pos + 1) symEnv' path writes reads memId = .ok outs →
      IrEnvFindRel M.tab.types ρ irEnv' symEnv' → IrEnvMemLe memId symEnv' →
      IrEndsInitN W M n.pred ⟨[⟨f, blk, pos + 1, irEnv', [], .none⟩], m⟩ endOut →
      ∃ io ∈ outs, IrSymRunRes W M f L c aTpl ρ memId n endOut io) :
    ∃ io ∈ outs, IrSymRunRes W M f L c aTpl ρ memId n endOut io := by
  cases hwd : isWd32Or64 (inst.ty.map M.tab.types.key) with
  | false => rw [hwd] at hrun; simp at hrun
  | true =>
    rw [hwd] at hrun; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hrun
    unfold isWd32Or64 at hwd
    cases hty : inst.ty with
    | none => rw [hty] at hrun; cases hrun
    | some ty =>
      rw [hty] at hwd hrun hty_sc; dsimp only [Option.map] at hwd hrun
      obtain ⟨s, bw, hk, h3264⟩ := isWd32Or64_spec hwd
      have htopq := key_opaque_false_of_scalar hty_sc
      cases h0 : inst.args[0]? with
      | none => rw [h0] at hrun; cases hrun
      | some o0 =>
        cases ha : irOpndSym M symEnv o0 with
        | none => rw [h0] at hrun; dsimp only at hrun; rw [ha] at hrun; cases hrun
        | some a =>
          cases h1 : inst.args[1]? with
          | none => rw [h0] at hrun; dsimp only at hrun; rw [ha, h1] at hrun; cases hrun
          | some o1 =>
            cases hb : irOpndSym M symEnv o1 with
            | none => rw [h0] at hrun; dsimp only at hrun; rw [ha, h1] at hrun; dsimp only at hrun; rw [hb] at hrun; cases hrun
            | some b_ =>
              rw [h0] at hrun; dsimp only at hrun; rw [ha, h1] at hrun; dsimp only at hrun; rw [hb] at hrun; dsimp only at hrun
              by_cases hm : (!argMatchesTy M.tab.types ty a || !argIsIntOrLit64 M.tab.types b_) = true
              · rw [if_pos hm] at hrun; cases hrun
              · rw [if_neg hm] at hrun
                have ⟨hma, hmb⟩ : argMatchesTy M.tab.types ty a = true ∧ argIsIntOrLit64 M.tab.types b_ = true := by
                  cases h1' : argMatchesTy M.tab.types ty a <;> cases h2' : argIsIntOrLit64 M.tab.types b_ <;> simp_all
                have hra := argMatchesTy_sound (irOpndSym_sound_find (F := W.toFixed) henv ha) hma
                have hrb := irOpndSym_sound_find (F := W.toFixed) henv hb
                obtain ⟨ar, har⟩ := args_get_two h0 h1
                have htop_b : top = .addWrap ∨ top = .subWrap ∨ top = .mulWrap ∨ top = .and ∨
                    top = .or ∨ top = .xor ∨ top = .shlWrap ∨ top = .shrWrap ∨ top = .rotr := by
                  rcases htop with rfl | rfl | rfl <;> simp
                obtain ⟨n1, hn1, hnext⟩ := irEndsInitN_step_next hEnds (fun ch => by
                  rw [step_inst_eq hbM hdrop hns, hop, hty]; simp only [Ir.stepAct, har, List.map_cons]
                  rw [act_total_bin_exact htopq htys_opq htop_b])
                have hcanLe : ∀ sop, exprMemLe memId (canonizeIrInt (some (M.tab.types.key ty)) (.bin sop (match bw with | .w32 => .w | _ => .x) a.expr b_.expr)) :=
                  fun sop => canonizeIrInt_memLe _ (exprMemLe_bin _ _ (irOpndSym_memLe henvLe ha) (irOpndSym_memLe henvLe hb))
                simp only [Option.map_some, hk] at hrun
                rcases htop with rfl | rfl | rfl
                · have hvr := (total_shift_sound hk h3264 hra hrb hmb).1
                  rcases h3264 with rfl | rfl | rfl <;> (
                    have ⟨hrel', hle'⟩ := bind_ir_res_step hty henv henvLe hvr (hcanLe .lsl)
                    simp only [hty, hk] at hrel' hle'
                    exact hih hrun hrel' hle' (by subst hn1; simpa [Ir.Frame.after] using hnext))
                · have hvr := (total_shift_sound hk h3264 hra hrb hmb).2
                  cases s with
                  | false =>
                    rcases h3264 with rfl | rfl | rfl <;> (
                      have ⟨hrel', hle'⟩ := bind_ir_res_step hty henv henvLe hvr (hcanLe .lsr)
                      simp only [hty, hk] at hrel' hle'
                      exact hih hrun hrel' hle' (by subst hn1; simpa [Ir.Frame.after] using hnext))
                  | true =>
                    rcases h3264 with rfl | rfl | rfl <;> (
                      have ⟨hrel', hle'⟩ := bind_ir_res_step hty henv henvLe hvr (hcanLe .asr)
                      simp only [hty, hk] at hrel' hle'
                      exact hih hrun hrel' hle' (by subst hn1; simpa [Ir.Frame.after] using hnext))
                · have hvr := total_rotr_sound hk h3264 hra hrb hmb
                  rcases h3264 with rfl | rfl | rfl <;> (
                    have ⟨hrel', hle'⟩ := bind_ir_res_step hty henv henvLe hvr (hcanLe .ror)
                    simp only [hty, hk] at hrel' hle'
                    exact hih hrun hrel' hle' (by subst hn1; simpa [Ir.Frame.after] using hnext))

private theorem run_total_cmp_case {W : Ir.World} {M : Ir.Module} {f : Ir.FnId} {blk : Ir.Bid}
    {blocks : Array Ir.Block} {L : Layout} {c : Code} {aTpl : A64.State}
    {b : Ir.Block} {pos : Nat} {inst : Ir.Inst} {rest : List Ir.Inst}
    {irEnv : Ir.Env} {m : Ir.Mem} {symEnv : List (Ir.Vid × Ir.Ty × SymExpr)} {ρ : SymEnv}
    {path : SymCond} {writes : List SymWrite} {reads : List SymRead} {memId : Nat} {n : RunLen}
    {nonNegVars : List Nat} {outs : List IrSymOutcome} {endOut : Ir.End → Prop}
    {top : Ir.Total}
    (htop : top = .eq ∨ top = .ne ∨ top = .lt ∨ top = .le ∨ top = .gt ∨ top = .ge)
    (hop : inst.op = .total top)
    (hbM : M.block? f blk = some b) (hdrop : b.insts.toList.drop pos = inst :: rest)
    (hns : inst.op ≠ .slot)
    (hty_sc : match inst.ty with | some t => isScalarTy M.tab.types t = true | none => True)
    (htys_opq : ∀ u ∈ inst.tys, match u with | some t => (M.tab.types.key t).opaque = false | none => True)
    (hrun : (if (inst.ty.map M.tab.types.key != some Ir.Key.bool) then Except.error (Refusal.unsupportedIrOp blk pos inst.op)
      else match inst.tys[0]? with
      | some (some t0) =>
        if !isScalarTy M.tab.types t0 then Except.error (Refusal.unsupportedIrOp blk pos inst.op)
        else
        let t1Ok := match inst.tys[1]? with
          | none => true
          | some (some t1) => keyEq M.tab.types (M.tab.types.key t1) (M.tab.types.key t0)
          | some none => false
        if !t1Ok then Except.error (Refusal.unsupportedIrOp blk pos inst.op)
        else
        let argTy := M.tab.types.key t0
        let cmpWd := match argTy with
          | .int _ .w64 | .int _ .size | .ref _ _ | .ptr _ _ => A64.Width.x
          | _ => A64.Width.w
        let signed := match argTy with | .int true _ => true | _ => false
        let cop := match top with
          | .eq => SymCmp.eq
          | .ne => SymCmp.ne
          | .lt => if signed then SymCmp.slt else SymCmp.ult
          | .le => if signed then SymCmp.sle else SymCmp.ule
          | .gt => if signed then SymCmp.slt else SymCmp.ult
          | _ => if signed then SymCmp.sle else SymCmp.ule
        match (match inst.args[0]? with | some o => irOpndSym M symEnv o | none => none),
              (match inst.args[1]? with | some o => irOpndSym M symEnv o | none => none) with
        | some a, some b_ =>
          if !argMatchesTy M.tab.types t0 a || !argMatchesTy M.tab.types t0 b_ then
            Except.error (Refusal.unsupportedIrOp blk pos inst.op)
          else
            let cc := match top with
              | .gt | .ge => SymCond.cmp cop cmpWd b_.expr a.expr
              | _ => SymCond.cmp cop cmpWd a.expr b_.expr
            runIrInsts M f blk blocks nonNegVars rest (pos + 1)
              (match inst.res, inst.ty with | some v, some ty => (v, ty, simpConst (.ite cc (.const 1#64) (.const 0#64))) :: symEnv | _, _ => symEnv)
              path writes reads memId
        | _, _ => Except.error (Refusal.unsupportedIrOp blk pos inst.op)
      | _ => Except.error (Refusal.unsupportedIrOp blk pos inst.op)) = .ok outs)
    (henv : IrEnvFindRel M.tab.types ρ irEnv symEnv) (henvLe : IrEnvMemLe memId symEnv)
    (hEnds : IrEndsInitN W M n ⟨[⟨f, blk, pos, irEnv, [], .none⟩], m⟩ endOut)
    (hih : ∀ {irEnv' symEnv'},
      runIrInsts M f blk blocks nonNegVars rest (pos + 1) symEnv' path writes reads memId = .ok outs →
      IrEnvFindRel M.tab.types ρ irEnv' symEnv' → IrEnvMemLe memId symEnv' →
      IrEndsInitN W M n.pred ⟨[⟨f, blk, pos + 1, irEnv', [], .none⟩], m⟩ endOut →
      ∃ io ∈ outs, IrSymRunRes W M f L c aTpl ρ memId n endOut io) :
    ∃ io ∈ outs, IrSymRunRes W M f L c aTpl ρ memId n endOut io := by
  cases hty : inst.ty with
  | none => rw [hty] at hrun; simp at hrun
  | some ty =>
    rw [hty] at hrun hty_sc; dsimp only [Option.map] at hrun
    have htopq := key_opaque_false_of_scalar hty_sc
    cases hbool : M.tab.types.key ty with
    | bool =>
      simp only [hbool, bne_self_eq_false, Bool.false_eq_true, ite_false] at hrun
      cases ht0 : inst.tys[0]? with
      | none => rw [ht0] at hrun; cases hrun
      | some t0opt =>
        cases t0opt with
        | none => rw [ht0] at hrun; cases hrun
        | some t0 =>
          rw [ht0] at hrun; dsimp only at hrun
          cases hs0 : isScalarTy M.tab.types t0 with
          | false => rw [hs0] at hrun; cases hrun
          | true =>
            rw [hs0] at hrun; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hrun
            cases ht1 : (match inst.tys[1]? with
              | none => true
              | some (some t1) => keyEq M.tab.types (M.tab.types.key t1) (M.tab.types.key t0)
              | some none => false) with
            | false => rw [ht1] at hrun; cases hrun
            | true =>
              rw [ht1] at hrun; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hrun
              cases h0 : inst.args[0]? with
              | none => rw [h0] at hrun; cases hrun
              | some o0 =>
                cases ha : irOpndSym M symEnv o0 with
                | none => rw [h0] at hrun; dsimp only at hrun; rw [ha] at hrun; cases hrun
                | some a =>
                  cases h1 : inst.args[1]? with
                  | none => rw [h0] at hrun; dsimp only at hrun; rw [ha, h1] at hrun; cases hrun
                  | some o1 =>
                    cases hb : irOpndSym M symEnv o1 with
                    | none => rw [h0] at hrun; dsimp only at hrun; rw [ha, h1] at hrun; dsimp only at hrun; rw [hb] at hrun; cases hrun
                    | some b_ =>
                      rw [h0] at hrun; dsimp only at hrun; rw [ha, h1] at hrun; dsimp only at hrun; rw [hb] at hrun; dsimp only at hrun
                      by_cases hm : (!argMatchesTy M.tab.types t0 a || !argMatchesTy M.tab.types t0 b_) = true
                      · rw [if_pos hm] at hrun; cases hrun
                      · rw [if_neg hm] at hrun
                        have ⟨hma, hmb⟩ : argMatchesTy M.tab.types t0 a = true ∧ argMatchesTy M.tab.types t0 b_ = true := by
                          cases h1' : argMatchesTy M.tab.types t0 a <;> cases h2' : argMatchesTy M.tab.types t0 b_ <;> simp_all
                        have hra := argMatchesTy_sound (irOpndSym_sound_find (F := W.toFixed) henv ha) hma
                        have hrb := argMatchesTy_sound (irOpndSym_sound_find (F := W.toFixed) henv hb) hmb
                        have hvr := total_cmp_sound hbool hra hrb top htop
                        obtain ⟨ar, har⟩ := args_get_two h0 h1
                        obtain ⟨n1, hn1, hnext⟩ := irEndsInitN_step_next hEnds (fun ch => by
                          rw [step_inst_eq hbM hdrop hns, hop, hty]; simp only [Ir.stepAct, har, List.map_cons]
                          rw [act_total_cmp_exact htopq htys_opq ht0 htop])
                        have haLe := irOpndSym_memLe henvLe ha
                        have hbLe := irOpndSym_memLe henvLe hb
                        have hle_cc : ∀ (cop_ : SymCmp) (wd_ : A64.Width),
                            exprMemLe memId (.ite (match top with | .gt | .ge => .cmp cop_ wd_ b_.expr a.expr | _ => .cmp cop_ wd_ a.expr b_.expr) (.const 1#64) (.const 0#64)) := by
                          intro cop_ wd_
                          apply exprMemLe_ite _ (exprMemLe_const _) (exprMemLe_const _)
                          rcases htop with rfl | rfl | rfl | rfl | rfl | rfl <;>
                            first | exact condMemLe_cmp _ _ haLe hbLe | exact condMemLe_cmp _ _ hbLe haLe
                        rcases htop with rfl | rfl | rfl | rfl | rfl | rfl <;> (
                          have ⟨hrel', hle'⟩ := bind_ir_res_step hty henv henvLe hvr (hle_cc _ _)
                          simp only [hty] at hrel' hle'
                          exact hih hrun hrel' hle' (by subst hn1; simpa [Ir.Frame.after] using hnext))
    | _ => simp [hbool] at hrun

private theorem argIsNarrowPtr_val {T : Ir.Types} {ρ : SymEnv} {arg : IrSymArg} {v : Ir.Val} {pty : Ir.Ty}
    (hrel : IrArgRel T ρ arg v) (hchk : argIsNarrowPtr T arg = some pty) :
    v = .addr (evalSymExpr ρ arg.expr) := by
  have ⟨hv_, hnp_⟩ := argIsNarrowPtr_sound hrel hchk
  unfold ValRep at hv_
  unfold keyIsNarrowPtr at hnp_
  cases hk' : T.key pty with
  | ref _ _ =>
    rw [hk'] at hv_ hnp_; dsimp only at hv_ hnp_
    cases v <;> try exact False.elim hv_
    exact congrArg Ir.Val.addr hv_.2.symm
  | ptr _ _ =>
    rw [hk'] at hv_ hnp_; dsimp only at hv_ hnp_
    cases v <;> try exact False.elim hv_
    exact congrArg Ir.Val.addr hv_.2.symm
  | _ => rw [hk'] at hnp_; simp at hnp_

private theorem runIrInsts_sound_load {W : Ir.World} {M : Ir.Module} {f : Ir.FnId} {blk : Ir.Bid}
    {blocks : Array Ir.Block} {L : Layout} {c : Code} {aTpl : A64.State}
    {b : Ir.Block} {nonNegVars : List Nat} {endOut : Ir.End → Prop}
    {inst : Ir.Inst} {rest : List Ir.Inst} {pos : Nat} {irEnv : Ir.Env} {m : Ir.Mem}
    {symEnv : List (Ir.Vid × Ir.Ty × SymExpr)} {ρ : SymEnv}
    {path : SymCond} {writes : List SymWrite} {reads : List SymRead} {memId : Nat} {n : RunLen}
    {outs : List IrSymOutcome}
    (hbM : M.block? f blk = some b)
    (hdrop : b.insts.toList.drop pos = inst :: rest)
    (hdrop' : b.insts.toList.drop (pos + 1) = rest)
    (hns : inst.op ≠ .slot)
    (hop : inst.op = .load)
    (hrun : runIrInsts M f blk blocks nonNegVars (inst :: rest) pos symEnv path writes reads memId = .ok outs)
    (henv : IrEnvFindRel M.tab.types ρ irEnv symEnv)
    (henvLe : IrEnvMemLe memId symEnv)
    (hnnOk : NonNegVarsOk ρ nonNegVars)
    (hpath : evalSymCond ρ path = true)
    (hpathLe : condMemLe memId path)
    (hwOk : IrWritesOk memId writes)
    (hrOk : IrReadsOk memId reads)
    (hstep : MemIrStepOk L ρ writes reads)
    (hcd : IrWritesCodeDisj c ρ writes)
    (hrd : IrReadsFrameDisj L ρ reads)
    (hmOk : m.Ok) (hdisj : DisjointMem L m) (hcmt : CodeMatchesText c m)
    (hagree : MemAgree m { aTpl with mem := ρ.memAt memId })
    (hEnds : IrEndsInitN W M n ⟨[⟨f, blk, pos, irEnv, [], .none⟩], m⟩ endOut)
    (hnotWrong : ∀ w, ¬ endOut (.wrong w))
    (hih : ∀ (pos' : Nat) (irEnv' : Ir.Env) (m' : Ir.Mem) (symEnv' : List (Ir.Vid × Ir.Ty × SymExpr))
        (ρ' : SymEnv) (path' : SymCond) (writes' : List SymWrite) (reads' : List SymRead) (memId' : Nat)
        (outs' : List IrSymOutcome),
        b.insts.toList.drop pos' = rest →
        runIrInsts M f blk blocks nonNegVars rest pos' symEnv' path' writes' reads' memId' = .ok outs' →
        IrEnvFindRel M.tab.types ρ' irEnv' symEnv' →
        IrEnvMemLe memId' symEnv' →
        NonNegVarsOk ρ' nonNegVars →
        evalSymCond ρ' path' = true →
        condMemLe memId' path' →
        IrWritesOk memId' writes' →
        IrReadsOk memId' reads' →
        MemIrStepOk L ρ' writes' reads' →
        IrWritesCodeDisj c ρ' writes' →
        IrReadsFrameDisj L ρ' reads' →
        m'.Ok → DisjointMem L m' → CodeMatchesText c m' →
        MemAgree m' { aTpl with mem := ρ'.memAt memId' } →
        IrEndsInitN W M n.pred ⟨[⟨f, blk, pos', irEnv', [], .none⟩], m'⟩ endOut →
        ∃ io ∈ outs', IrSymRunRes W M f L c aTpl ρ' memId' n.pred endOut io) :
    ∃ io ∈ outs, IrSymRunRes W M f L c aTpl ρ memId n endOut io := by
  unfold runIrInsts at hrun; dsimp only at hrun; rw [hop] at hrun; dsimp only at hrun
  cases h0 : inst.args[0]? with
  | none => rw [h0] at hrun; cases hrun
  | some o0 =>
    cases ha : irOpndSym M symEnv o0 with
    | none => rw [h0] at hrun; dsimp only at hrun; rw [ha] at hrun; cases hrun
    | some addr =>
      cases hty : inst.ty with
      | none => rw [h0] at hrun; dsimp only at hrun; rw [ha, hty] at hrun; cases hrun
      | some ty =>
        rw [h0] at hrun; dsimp only at hrun; rw [ha, hty] at hrun; dsimp only at hrun
        cases hnp : argIsNarrowPtr M.tab.types addr with
        | none => rw [hnp] at hrun; simp at hrun
        | some pty =>
          rw [hnp] at hrun
          simp only [Option.isNone_some, Bool.false_eq_true, ite_false] at hrun
          by_cases hsw_ok : (scalarByteWidth M.tab.types ty != some (M.tab.types.lay ty).size) = true
          · rw [ite_eq_left hsw_ok] at hrun; cases hrun
          · rw [ite_eq_right hsw_ok] at hrun
            have hsw : scalarByteWidth M.tab.types ty = some (M.tab.types.lay ty).size := by
              cases h : scalarByteWidth M.tab.types ty with
              | none => simp [bne, h] at hsw_ok
              | some n =>
                by_cases he : n = (M.tab.types.lay ty).size
                · exact congrArg some he
                · simp [bne, h, he] at hsw_ok
            have hpr := argIsNarrowPtr_sound (irOpndSym_sound_find (F := W.toFixed) henv ha) hnp
            have haLe := irOpndSym_memLe henvLe ha
            cases har : inst.args with
            | nil => simp [har] at h0
            | cons x xs =>
              simp [har] at h0; subst h0
              have haddr_val : Ir.opnd W.toFixed M.tab irEnv x = .addr (evalSymExpr ρ addr.expr) := argIsNarrowPtr_val (irOpndSym_sound_find (F := W.toFixed) henv ha) hnp
              have hp_ir : M.tab.types.param .load ty (inst.tys.map (fun u => match u with | some u => M.tab.types.key u | none => .int true .w64)) = false := by
                simp [Ir.Types.param, Ir.Op.lanewise, Ir.Op.scalar]
              let sz := (M.tab.types.lay ty).size
              have hreach_none : m.reach (evalSymExpr ρ addr.expr) sz false = none := by
                cases hrc : m.reach (evalSymExpr ρ addr.expr) sz false with
                | none => rfl
                | some w =>
                  have hwrong := irEndsInitN_step_fin hEnds (fun ch => by
                    rw [step_inst_eq hbM hdrop hns, hop, hty]
                    dsimp only [Ir.stepAct, Ir.act]
                    rw [ite_eq_right (by intro hp; simp only [Option.getD_some] at hp; exact absurd (hp_ir.symm.trans hp) Bool.false_ne_true)]
                    simp only [Option.getD_some, har, List.map_cons, List.getD_cons_zero, Ir.loadAt, haddr_val, Ir.Val.word]
                    rw [show (M.tab.types.lay ty).size = sz from rfl, hrc])
                  exact absurd hwrong (hnotWrong w)
              have hstep_load : ∀ {mw : A64.MemWidth} {signed : Bool} {lwd : A64.Width},
                  mwOfSize sz = some mw →
                  M.tab.types.key ty ≠ .bool →
                  (match M.tab.types.key ty with
                    | .int s bw => signed = s ∧ lwd = (if s || bw.bits == 64 then .x else .w)
                    | .char => signed = false ∧ lwd = .w
                    | .ref _ _ | .ptr _ _ => signed = false ∧ lwd = .x
                    | _ => False) →
                  runIrInsts M f blk blocks nonNegVars rest (pos + 1)
                    (match inst.res, some ty with
                      | some v, some ty' => (v, ty', simpConst (.load memId mw signed lwd (simpConst addr.expr))) :: symEnv
                      | _, _ => symEnv)
                    path writes ({ memId := memId, addr := simpConst addr.expr, mw := mw } :: reads) memId = .ok outs →
                  ∃ io ∈ outs, IrSymRunRes W M f L c aTpl ρ memId n endOut io := by
                intro mw signed lwd hmw hnb hlwd hru
                have hmw_b : mw.bytes = sz := by
                  show mw.bytes = (M.tab.types.lay ty).size
                  change mwOfSize (M.tab.types.lay ty).size = some mw at hmw
                  revert hmw
                  generalize (M.tab.types.lay ty).size = n
                  intro hmw
                  unfold mwOfSize at hmw
                  split at hmw <;> (try cases hmw) <;> rfl
                have hsz_pos : 0 < sz := by rw [← hmw_b]; cases mw <;> decide
                have hinit_bytes : AllLoadedBytesInit M ⟨[⟨f, blk, pos, irEnv, [], .none⟩], m⟩ → ∀ j : Nat, j < sz → (m.byte (evalSymExpr ρ addr.expr + BitVec.ofNat 64 j)).isSome = true := by
                  have hget : b.insts[pos]? = some inst := by
                    have hd0 := congrArg (fun l => l[0]?) hdrop
                    rw [List.getElem?_drop, Nat.add_zero] at hd0
                    simpa [Array.getElem?_toList] using hd0
                  intro hall_head j hj
                  unfold AllLoadedBytesInit at hall_head
                  simp only [hbM, hget, hop, beq_self_eq_true, ite_true, har, List.getD_cons_zero, hty, Option.getD_some] at hall_head
                  have haddr_ir : (Ir.opnd {
                      fnAddr := fun _ => 0#64
                      fnAt := fun _ => none
                      strAddr := fun _ => 0#64
                      staticAddr := fun _ => 0#64
                      table := fun _ => 0#64
                      pure := fun _ _ _ => fun _ => 0
                      trap := fun _ _ _ => none
                      other := fun _ _ _ => fun _ => 0
                    } M.tab irEnv x).word = evalSymExpr ρ addr.expr := by
                    rw [irOpnd_fixed_irrel (F2 := W.toFixed) ha, haddr_val]; rfl
                  simpa [haddr_ir, sz] using hall_head j hj
                have ⟨r_ld, hr_ld, hhas_ld, hfd_ld, _, _⟩ := reach_none_props hmOk hsz_pos hdisj hreach_none
                let fill : Ir.Raw := fun i =>
                  match (ρ.memAt memId) (evalSymExpr ρ addr.expr + BitVec.ofNat 64 i) with
                  | some b => UInt8.ofNat b.toNat
                  | none => 0
                have hfilled : ∀ j, j < sz →
                    (ρ.memAt memId) (evalSymExpr ρ addr.expr + BitVec.ofNat 64 j) =
                      some (u8ToBv (m.raw (evalSymExpr ρ addr.expr) fill j)) :=
                  memAgree_reach_filled hagree hr_ld hhas_ld
                obtain ⟨n1, hn1, hnext⟩ := irEndsInitN_step_load hEnds
                  (fnext := fun fill => ⟨[⟨f, blk, pos + 1, irEnv.set inst.res (some (M.tab.types.load ty (m.raw (evalSymExpr ρ addr.expr) fill))), [], .none⟩], m⟩)
                  fill
                  (fun ch => by
                    rw [step_inst_eq hbM hdrop hns, hop, hty]
                    dsimp only [Ir.stepAct, Ir.act]
                    rw [ite_eq_right (by intro hp; simp only [Option.getD_some] at hp; exact absurd (hp_ir.symm.trans hp) Bool.false_ne_true)]
                    simp only [Option.getD_some, har, List.map_cons, List.getD_cons_zero, Ir.loadAt, haddr_val, Ir.Val.word]
                    rw [show (M.tab.types.lay ty).size = sz from rfl, hreach_none]
                    dsimp only [Ir.Frame.after])
                  (fun hall fill' => by
                    have hraw_eq := load_scalar_fill_irrel (fill1 := fill') (fill2 := fill) rfl hsw (hinit_bytes hall)
                    congr 1; simp only [hraw_eq])
                have ⟨w_ld, hrm_ld, hvr_ld⟩ := load_scalar_eq_sym (r := m.raw (evalSymExpr ρ addr.expr) fill) (a := { aTpl with mem := ρ.memAt memId })
                  (fun _ _ => rfl) hfilled rfl hsw hmw hnb hlwd
                have hvr : ValRep M.tab.types ty
                    (M.tab.types.load ty (m.raw (evalSymExpr ρ addr.expr) fill))
                    (evalSymExpr ρ (.load memId mw signed lwd (simpConst addr.expr))) := by
                  simp only [evalSymExpr, eval_simpConst, hrm_ld, Option.getD_some]
                  exact hvr_ld
                have hrd_ok : IrReadsOk memId ({ memId := memId, addr := simpConst addr.expr, mw := mw } :: reads) :=
                  hrOk.cons rfl (exprMemLe_simpConst haLe)
                have hrd_frame : IrReadsFrameDisj L ρ ({ memId := memId, addr := simpConst addr.expr, mw := mw } :: reads) := by
                  intro r' hr'
                  rcases List.mem_cons.mp hr' with rfl | hrm
                  · intro j hj
                    obtain ⟨r, hr, hhas, hfd, _, _⟩ := reach_none_props hmOk hsz_pos hdisj hreach_none
                    rw [eval_simpConst]; exact hfd j (by simpa [hmw_b] using hj)
                  · exact hrd r' hrm
                have hstep' : MemIrStepOk L ρ writes ({ memId := memId, addr := simpConst addr.expr, mw := mw } :: reads) :=
                  ⟨hstep.1, hstep.2.1, hstep.2.2.1, fun r' hr' j hj => by
                    rcases List.mem_cons.mp hr' with rfl | hrm
                    · exact ⟨_, by rw [eval_simpConst]; exact hfilled j (by simpa [hmw_b] using hj)⟩
                    · exact hstep.2.2.2.1 r' hrm j hj, hstep.2.2.2.2⟩
                have hle_load : exprMemLe memId (.load memId mw signed lwd (simpConst addr.expr)) :=
                  exprMemLe_load (Nat.le_refl _) mw signed lwd (exprMemLe_simpConst haLe)
                have ⟨hrel', hle'⟩ := bind_ir_res_step hty henv henvLe hvr hle_load
                rw [hty] at hrel' hle'
                obtain ⟨io, hio, hres⟩ := hih (pos + 1) _ m _ ρ path writes _ memId outs hdrop' hru hrel' hle' hnnOk hpath hpathLe
                  hwOk hrd_ok hstep' hcd hrd_frame hmOk hdisj hcmt hagree (by subst hn1; simpa [Ir.Frame.after] using hnext)
                exact ⟨io, hio, IrSymRunRes.mono_mem (Nat.le_refl _) n.pred_le rfl rfl (fun _ _ => rfl) hres⟩
              cases hk : M.tab.types.key ty with
              | bool => rw [hk] at hrun; simp at hrun
              | int s bw =>
                rw [hk] at hrun
                cases hmw : mwOfSize sz with
                | none => rw [hmw] at hrun; simp at hrun
                | some mw =>
                  rw [hmw] at hrun
                  exact hstep_load hmw (by rw [hk]; simp) (by rw [hk]; exact ⟨rfl, rfl⟩) hrun
              | char =>
                rw [hk] at hrun
                cases hmw : mwOfSize sz with
                | none => rw [hmw] at hrun; simp at hrun
                | some mw =>
                  rw [hmw] at hrun
                  exact hstep_load hmw (by rw [hk]; simp) (by rw [hk]; exact ⟨rfl, rfl⟩) hrun
              | ref m_ u =>
                rw [hk] at hrun
                cases hmw : mwOfSize sz with
                | none => rw [hmw] at hrun; simp at hrun
                | some mw =>
                  rw [hmw] at hrun
                  exact hstep_load hmw (by rw [hk]; simp) (by rw [hk]; exact ⟨rfl, rfl⟩) hrun
              | ptr m_ u =>
                rw [hk] at hrun
                cases hmw : mwOfSize sz with
                | none => rw [hmw] at hrun; simp at hrun
                | some mw =>
                  rw [hmw] at hrun
                  exact hstep_load hmw (by rw [hk]; simp) (by rw [hk]; exact ⟨rfl, rfl⟩) hrun
              | _ => rw [hk] at hrun; simp at hrun

private theorem runIrInsts_sound_thread {W : Ir.World} {M : Ir.Module} {f : Ir.FnId} {blk : Ir.Bid}
    {blocks : Array Ir.Block} {L : Layout} {c : Code} {aTpl : A64.State}
    {b : Ir.Block} {nonNegVars : List Nat} {endOut : Ir.End → Prop}
    {inst : Ir.Inst} {rest : List Ir.Inst} {pos : Nat} {irEnv : Ir.Env} {m : Ir.Mem}
    {symEnv : List (Ir.Vid × Ir.Ty × SymExpr)} {ρ : SymEnv}
    {path : SymCond} {writes : List SymWrite} {reads : List SymRead} {memId : Nat} {n : RunLen}
    {outs : List IrSymOutcome}
    (hbM : M.block? f blk = some b)
    (hdrop : b.insts.toList.drop pos = inst :: rest)
    (hdrop' : b.insts.toList.drop (pos + 1) = rest)
    (hns : inst.op ≠ .slot)
    (hop : inst.op = .threadBlock)
    (hrun : runIrInsts M f blk blocks nonNegVars (inst :: rest) pos symEnv path writes reads memId = .ok outs)
    (henv : IrEnvFindRel M.tab.types ρ irEnv symEnv)
    (henvLe : IrEnvMemLe memId symEnv)
    (hnnOk : NonNegVarsOk ρ nonNegVars)
    (hpath : evalSymCond ρ path = true)
    (hpathLe : condMemLe memId path)
    (hwOk : IrWritesOk memId writes)
    (hrOk : IrReadsOk memId reads)
    (hstep : MemIrStepOk L ρ writes reads)
    (hhv : homeOf M = L.homeVar)
    (hcd : IrWritesCodeDisj c ρ writes)
    (hrd : IrReadsFrameDisj L ρ reads)
    (hmOk : m.Ok) (hdisj : DisjointMem L m) (hcmt : CodeMatchesText c m)
    (hagree : MemAgree m { aTpl with mem := ρ.memAt memId })
    (hEnds : IrEndsInitN W M n ⟨[⟨f, blk, pos, irEnv, [], .none⟩], m⟩ endOut)
    (hnotWrong : ∀ w, ¬ endOut (.wrong w))
    (hih : ∀ (pos' : Nat) (irEnv' : Ir.Env) (m' : Ir.Mem) (symEnv' : List (Ir.Vid × Ir.Ty × SymExpr))
        (ρ' : SymEnv) (path' : SymCond) (writes' : List SymWrite) (reads' : List SymRead) (memId' : Nat)
        (outs' : List IrSymOutcome),
        b.insts.toList.drop pos' = rest →
        runIrInsts M f blk blocks nonNegVars rest pos' symEnv' path' writes' reads' memId' = .ok outs' →
        IrEnvFindRel M.tab.types ρ' irEnv' symEnv' →
        IrEnvMemLe memId' symEnv' →
        NonNegVarsOk ρ' nonNegVars →
        evalSymCond ρ' path' = true →
        condMemLe memId' path' →
        IrWritesOk memId' writes' →
        IrReadsOk memId' reads' →
        MemIrStepOk L ρ' writes' reads' →
        IrWritesCodeDisj c ρ' writes' →
        IrReadsFrameDisj L ρ' reads' →
        m'.Ok → DisjointMem L m' → CodeMatchesText c m' →
        MemAgree m' { aTpl with mem := ρ'.memAt memId' } →
        IrEndsInitN W M n.pred ⟨[⟨f, blk, pos', irEnv', [], .none⟩], m'⟩ endOut →
        ∃ io ∈ outs', IrSymRunRes W M f L c aTpl ρ' memId' n.pred endOut io) :
    ∃ io ∈ outs, IrSymRunRes W M f L c aTpl ρ memId n endOut io := by
  have hthr : ρ.vars (homeOf M) = m.thread := by rw [hhv, hstep.2.2.2.2.home, hdisj.thread]
  unfold runIrInsts at hrun; dsimp only at hrun; rw [hop] at hrun; dsimp only at hrun
  cases hty : inst.ty with
  | none => rw [hty] at hrun; cases hrun
  | some ty =>
    rw [hty] at hrun; dsimp only at hrun
    by_cases hbad : (M.tab.types.key ty != .int false .size || (M.tab.types.lay ty).size != 8) = true
    · rw [ite_eq_left hbad] at hrun; cases hrun
    rw [ite_eq_right hbad] at hrun
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Classical.not_not] at hbad
    obtain ⟨hk, hsize⟩ := hbad
    have hsw : scalarByteWidth M.tab.types ty = some 8 := by unfold scalarByteWidth; rw [hk]; rfl
    have hp_ir : M.tab.types.param .threadBlock ty
        (inst.tys.map (fun u => match u with | some u => M.tab.types.key u | none => .int true .w64)) = false := by
      simp [Ir.Types.param, Ir.Op.lanewise, Ir.Op.scalar]
    cases hself : M.tab.selfThread with
    | false =>
      rw [hself] at hrun; simp only [Bool.false_eq_true, ite_false] at hrun
      obtain ⟨n1, hn1, hnext⟩ := irEndsInitN_step_next hEnds
        (s1 := ⟨[⟨f, blk, pos + 1, irEnv.set inst.res (some ((M.tab.types.key ty).val m.thread.toNat)), [], .none⟩], m⟩) (fun ch => by
          rw [step_inst_eq hbM hdrop hns, hop, hty]
          dsimp only [Ir.stepAct, Ir.act]
          rw [ite_eq_right (by intro hp; simp only [Option.getD_some] at hp; exact absurd (hp_ir.symm.trans hp) Bool.false_ne_true)]
          simp only [hself, Bool.false_eq_true, ite_false, Option.getD_some]
          dsimp only [Ir.Frame.after])
      have hvr : ValRep M.tab.types ty ((M.tab.types.key ty).val m.thread.toNat) (evalSymExpr ρ (.var (homeOf M))) := by
        rw [hk]
        unfold ValRep
        rw [hk]
        have hlt := m.thread.isLt
        refine ⟨?_, ?_⟩
        · show (decide _ && decide _) = true
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          constructor <;> simp [Ir.IT.lo, Ir.IT.hi, Ir.IntW.bits] <;> omega
        · show ρ.vars (homeOf M) = _
          rw [hthr, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      have ⟨hrel', hle'⟩ := bind_ir_res_step hty henv henvLe hvr (exprMemLe_var (homeOf M))
      rw [hty] at hrel' hle'
      obtain ⟨io, hio, hres⟩ := hih (pos + 1) _ m _ ρ path writes _ memId outs hdrop' hrun hrel' hle' hnnOk hpath hpathLe
        hwOk hrOk hstep hcd hrd hmOk hdisj hcmt hagree (by subst hn1; exact hnext)
      exact ⟨io, hio, IrSymRunRes.mono_mem (Nat.le_refl _) n.pred_le rfl rfl (fun _ _ => rfl) hres⟩
    | true =>
      rw [hself] at hrun; simp only [ite_true] at hrun
      have hreach_none : m.reach m.thread 8 false = none := by
        cases hrc : m.reach m.thread 8 false with
        | none => rfl
        | some w =>
          have hwrong := irEndsInitN_step_fin (e := .wrong w) hEnds (fun ch => by
            rw [step_inst_eq hbM hdrop hns, hop, hty]
            dsimp only [Ir.stepAct, Ir.act]
            rw [ite_eq_right (by intro hp; simp only [Option.getD_some] at hp; exact absurd (hp_ir.symm.trans hp) Bool.false_ne_true)]
            simp only [hself, ite_true, Option.getD_some, Ir.loadAt, hsize, hrc])
          exact absurd hwrong (hnotWrong w)
      have hinit_bytes : AllLoadedBytesInit M ⟨[⟨f, blk, pos, irEnv, [], .none⟩], m⟩ →
          ∀ j : Nat, j < 8 → (m.byte (m.thread + BitVec.ofNat 64 j)).isSome = true := by
        have hget : b.insts[pos]? = some inst := by
          have hd0 := congrArg (fun l => l[0]?) hdrop
          rw [List.getElem?_drop, Nat.add_zero] at hd0
          simpa [Array.getElem?_toList] using hd0
        intro hall j hj
        unfold AllLoadedBytesInit at hall
        simp only [hbM, hget, hop, hty, hself, Option.getD_some, hsize] at hall
        exact hall j hj
      have ⟨r_ld, hr_ld, hhas_ld, hfd_ld, _, _⟩ := reach_none_props hmOk (by decide) hdisj hreach_none
      let fill : Ir.Raw := fun i =>
        match (ρ.memAt memId) (m.thread + BitVec.ofNat 64 i) with
        | some b => UInt8.ofNat b.toNat
        | none => 0
      have hfilled : ∀ j, j < 8 → (ρ.memAt memId) (m.thread + BitVec.ofNat 64 j) = some (u8ToBv (m.raw m.thread fill j)) :=
        memAgree_reach_filled hagree hr_ld hhas_ld
      obtain ⟨n1, hn1, hnext⟩ := irEndsInitN_step_load hEnds
        (fnext := fun fill => ⟨[⟨f, blk, pos + 1, irEnv.set inst.res (some (M.tab.types.load ty (m.raw m.thread fill))), [], .none⟩], m⟩)
        fill
        (fun ch => by
          rw [step_inst_eq hbM hdrop hns, hop, hty]
          dsimp only [Ir.stepAct, Ir.act]
          rw [ite_eq_right (by intro hp; simp only [Option.getD_some] at hp; exact absurd (hp_ir.symm.trans hp) Bool.false_ne_true)]
          simp only [hself, ite_true, Option.getD_some, Ir.loadAt, hsize, hreach_none]
          dsimp only [Ir.Frame.after])
        (fun hall fill' => by
          have hraw_eq := load_scalar_fill_irrel (fill1 := fill') (fill2 := fill) hsize hsw (hinit_bytes hall)
          congr 1; simp only [hraw_eq])
      have ⟨w_ld, hrm_ld, hvr_ld⟩ := load_scalar_eq_sym (signed := false) (lwd := .x) (mw := .x) (r := m.raw m.thread fill)
        (a := { aTpl with mem := ρ.memAt memId }) (fun _ _ => rfl) hfilled hsize hsw rfl (by rw [hk]; simp) (by rw [hk]; exact ⟨rfl, rfl⟩)
      have hvr : ValRep M.tab.types ty (M.tab.types.load ty (m.raw m.thread fill))
          (evalSymExpr ρ (.load memId .x false .x (.var (homeOf M)))) := by
        simp only [evalSymExpr, hthr, hrm_ld, Option.getD_some]
        exact hvr_ld
      have hrd_ok : IrReadsOk memId ({ memId := memId, addr := .var (homeOf M), mw := .x } :: reads) :=
        hrOk.cons rfl (exprMemLe_var (homeOf M))
      have hrd_frame : IrReadsFrameDisj L ρ ({ memId := memId, addr := .var (homeOf M), mw := .x } :: reads) := by
        intro r' hr'
        rcases List.mem_cons.mp hr' with rfl | hrm
        · intro j hj
          show L.frameSpan.contains (ρ.vars (homeOf M) + BitVec.ofNat 64 j) 1 = false
          rw [hthr]; exact hfd_ld j hj
        · exact hrd r' hrm
      have hstep' : MemIrStepOk L ρ writes ({ memId := memId, addr := .var (homeOf M), mw := .x } :: reads) :=
        ⟨hstep.1, hstep.2.1, hstep.2.2.1, fun r' hr' j hj => by
          rcases List.mem_cons.mp hr' with rfl | hrm
          · exact ⟨_, by show ρ.memAt memId (ρ.vars (homeOf M) + BitVec.ofNat 64 j) = _; rw [hthr]; exact hfilled j hj⟩
          · exact hstep.2.2.2.1 r' hrm j hj, hstep.2.2.2.2⟩
      have ⟨hrel', hle'⟩ := bind_ir_res_step hty henv henvLe hvr
        (exprMemLe_load (Nat.le_refl memId) .x false .x (exprMemLe_var (homeOf M)))
      rw [hty] at hrel' hle'
      obtain ⟨io, hio, hres⟩ := hih (pos + 1) _ m _ ρ path writes _ memId outs hdrop' hrun hrel' hle' hnnOk hpath hpathLe
        hwOk hrd_ok hstep' hcd hrd_frame hmOk hdisj hcmt hagree (by subst hn1; exact hnext)
      exact ⟨io, hio, IrSymRunRes.mono_mem (Nat.le_refl _) n.pred_le rfl rfl (fun _ _ => rfl) hres⟩

private theorem runIrInsts_sound_addrOff {W : Ir.World} {M : Ir.Module} {f : Ir.FnId} {blk : Ir.Bid}
    {blocks : Array Ir.Block} {L : Layout} {c : Code} {aTpl : A64.State}
    {b : Ir.Block} {nonNegVars : List Nat} {endOut : Ir.End → Prop}
    {inst : Ir.Inst} {rest : List Ir.Inst} {pos : Nat} {irEnv : Ir.Env} {m : Ir.Mem}
    {symEnv : List (Ir.Vid × Ir.Ty × SymExpr)} {ρ : SymEnv}
    {path : SymCond} {writes : List SymWrite} {reads : List SymRead} {memId : Nat} {n : RunLen}
    {outs : List IrSymOutcome} {v i : Nat}
    (hbM : M.block? f blk = some b)
    (hdrop : b.insts.toList.drop pos = inst :: rest)
    (hdrop' : b.insts.toList.drop (pos + 1) = rest)
    (hns : inst.op ≠ .slot)
    (hop : inst.op = .addrField i ∨ inst.op = .addrEnumField v i)
    (hrun : runIrInsts M f blk blocks nonNegVars (inst :: rest) pos symEnv path writes reads memId = .ok outs)
    (henv : IrEnvFindRel M.tab.types ρ irEnv symEnv)
    (henvLe : IrEnvMemLe memId symEnv)
    (hnnOk : NonNegVarsOk ρ nonNegVars)
    (hpath : evalSymCond ρ path = true)
    (hpathLe : condMemLe memId path)
    (hwOk : IrWritesOk memId writes)
    (hrOk : IrReadsOk memId reads)
    (hstep : MemIrStepOk L ρ writes reads)
    (hcd : IrWritesCodeDisj c ρ writes)
    (hrd : IrReadsFrameDisj L ρ reads)
    (hmOk : m.Ok) (hdisj : DisjointMem L m) (hcmt : CodeMatchesText c m)
    (hagree : MemAgree m { aTpl with mem := ρ.memAt memId })
    (hEnds : IrEndsInitN W M n ⟨[⟨f, blk, pos, irEnv, [], .none⟩], m⟩ endOut)
    (hih : ∀ (pos' : Nat) (irEnv' : Ir.Env) (m' : Ir.Mem) (symEnv' : List (Ir.Vid × Ir.Ty × SymExpr))
        (ρ' : SymEnv) (path' : SymCond) (writes' : List SymWrite) (reads' : List SymRead) (memId' : Nat)
        (outs' : List IrSymOutcome),
        b.insts.toList.drop pos' = rest →
        runIrInsts M f blk blocks nonNegVars rest pos' symEnv' path' writes' reads' memId' = .ok outs' →
        IrEnvFindRel M.tab.types ρ' irEnv' symEnv' →
        IrEnvMemLe memId' symEnv' →
        NonNegVarsOk ρ' nonNegVars →
        evalSymCond ρ' path' = true →
        condMemLe memId' path' →
        IrWritesOk memId' writes' →
        IrReadsOk memId' reads' →
        MemIrStepOk L ρ' writes' reads' →
        IrWritesCodeDisj c ρ' writes' →
        IrReadsFrameDisj L ρ' reads' →
        m'.Ok → DisjointMem L m' → CodeMatchesText c m' →
        MemAgree m' { aTpl with mem := ρ'.memAt memId' } →
        IrEndsInitN W M n.pred ⟨[⟨f, blk, pos', irEnv', [], .none⟩], m'⟩ endOut →
        ∃ io ∈ outs', IrSymRunRes W M f L c aTpl ρ' memId' n.pred endOut io) :
    ∃ io ∈ outs, IrSymRunRes W M f L c aTpl ρ memId n endOut io := by
  let vv := match inst.op with | .addrField _ => 0 | .addrEnumField v' _ => v' | _ => v
  unfold runIrInsts at hrun; dsimp only at hrun
  rcases hop with hopF | hopF <;> (
    rw [hopF] at hrun; dsimp only at hrun
    cases hty : inst.ty with
    | none => rw [hty] at hrun; cases hrun
    | some rty =>
      cases h0 : inst.args[0]? with
      | none => rw [hty, h0] at hrun; cases hrun
      | some o0 =>
        cases ha : irOpndSym M symEnv o0 with
        | none => rw [hty, h0] at hrun; dsimp only at hrun; rw [ha] at hrun; cases hrun
        | some addr =>
          cases ht0 : inst.tys.getD 0 none with
          | none => rw [hty, h0] at hrun; dsimp only at hrun; rw [ha, ht0] at hrun; cases hrun
          | some pty =>
            rw [hty] at hrun; rw [h0] at hrun; dsimp only at hrun; rw [ha] at hrun; rw [ht0] at hrun; dsimp only at hrun
            cases hnp : argIsNarrowPtr M.tab.types addr with
            | none => rw [hnp] at hrun; simp at hrun
            | some ptyA =>
              rw [hnp] at hrun
              dsimp only [Option.isNone_some, Bool.false_eq_true, ite_false] at hrun
              by_cases hok_p : ((ptyA != pty) || !keyIsNarrowPtr M.tab.types (M.tab.types.key rty)) = true
              · rw [ite_eq_left hok_p] at hrun; cases hrun
              · rw [ite_eq_right hok_p] at hrun
                have hnw : keyIsNarrowPtr M.tab.types (M.tab.types.key rty) = true := by
                  cases h1' : (ptyA != pty) <;> cases h2' : keyIsNarrowPtr M.tab.types (M.tab.types.key rty) <;> simp_all
                have haLe := irOpndSym_memLe henvLe ha
                have hro := irOpndSym_sound_find (F := W.toFixed) henv ha
                have haddr_val : (Ir.opnd W.toFixed M.tab irEnv o0).word = evalSymExpr ρ addr.expr := by
                  cases addr with
                  | lit _ _ => simp [argIsNarrowPtr] at hnp
                  | typed tya ea =>
                    simp only [argIsNarrowPtr] at hnp
                    by_cases hkw : keyIsNarrowPtr M.tab.types (M.tab.types.key tya) = true
                    · rw [ite_eq_left hkw] at hnp
                      have hta : tya = ptyA := Option.some.inj hnp
                      subst hta
                      unfold IrSymArg.expr
                      have hv : ValRep M.tab.types tya (Ir.opnd W.toFixed M.tab irEnv o0) (evalSymExpr ρ ea) := by
                        cases hro with | typed h => exact h
                      cases hnp' : M.tab.types.key tya with
                      | ref _ u =>
                        unfold ValRep at hv; rw [hnp'] at hv
                        cases hval : Ir.opnd W.toFixed M.tab irEnv o0 <;> rw [hval] at hv <;> first | exact False.elim hv | exact hv.2.symm
                      | ptr _ u =>
                        unfold ValRep at hv; rw [hnp'] at hv
                        cases hval : Ir.opnd W.toFixed M.tab irEnv o0 <;> rw [hval] at hv <;> first | exact False.elim hv | exact hv.2.symm
                      | _ => simp [keyIsNarrowPtr, hnp'] at hkw
                    · rw [ite_eq_right hkw] at hnp; cases hnp
                cases har : inst.args with
                | nil => simp [har] at h0
                | cons x xs =>
                  simp [har] at h0; subst h0
                  have ht0' : (inst.tys[0]?.getD none).getD 0 = pty := by
                    change (inst.tys.getD 0 none).getD 0 = pty
                    rw [ht0]; rfl
                  obtain ⟨n1, hn1, hnext⟩ := irEndsInitN_step_next hEnds (fun ch => by
                    rw [step_inst_eq hbM hdrop hns, hopF, hty]
                    dsimp only [Ir.stepAct, Ir.act]
                    have hp_ir : M.tab.types.param inst.op rty (inst.tys.map (fun u => match u with | some u => M.tab.types.key u | none => .int true .w64)) = false := by
                      rw [hopF]; simp [Ir.Types.param, Ir.Op.lanewise, Ir.Op.scalar]
                    rw [hopF] at hp_ir
                    rw [ite_eq_right (by intro hp; simp only [Option.getD_some] at hp; exact absurd (hp_ir.symm.trans hp) Bool.false_ne_true)])
                  have hvr : ValRep M.tab.types rty
                      (.addr (evalSymExpr ρ addr.expr + BitVec.ofNat 64 (M.tab.types.offset pty (match inst.op with | .addrField _ => 0 | .addrEnumField v' _ => v' | _ => 0) i)))
                      (evalSymExpr ρ (symAddrOffset addr.expr (BitVec.ofNat 64 (M.tab.types.offset pty (match inst.op with | .addrField _ => 0 | .addrEnumField v' _ => v' | _ => 0) i)))) := by
                    rw [eval_symAddrOffset]
                    unfold ValRep
                    cases hk : M.tab.types.key rty with
                    | ref _ u => simp [keyIsNarrowPtr, hk] at hnw; exact ⟨hnw, rfl⟩
                    | ptr _ u => simp [keyIsNarrowPtr, hk] at hnw; exact ⟨hnw, rfl⟩
                    | _ => simp [keyIsNarrowPtr, hk] at hnw
                  have ⟨hrel', hle'⟩ := bind_ir_res_step hty henv henvLe hvr (symAddrOffset_memLe _ haLe)
                  rw [hopF, hty] at hrel' hle'
                  dsimp only at hrel' hle'
                  have hnext : IrEndsInitN W M n.pred ⟨[⟨f, blk, pos + 1, irEnv.set inst.res (some (.addr (evalSymExpr ρ addr.expr + BitVec.ofNat 64 (M.tab.types.offset pty (match inst.op with | .addrField _ => 0 | .addrEnumField v' _ => v' | _ => 0) i)))), [], .none⟩], m⟩ endOut := by
                    dsimp only [Ir.Frame.after] at hnext
                    have ht0'' : (inst.tys.getD 0 none).getD 0 = pty := by rw [ht0]; rfl
                    simp only [har, ht0'', List.map_cons, List.getD_cons_zero, haddr_val] at hnext
                    rw [hopF]; subst hn1; simpa using hnext
                  obtain ⟨io, hio, hres⟩ := hih (pos + 1) _ m _ ρ path writes reads memId outs hdrop' hrun
                    hrel' hle' hnnOk hpath hpathLe hwOk hrOk hstep hcd hrd hmOk hdisj hcmt hagree (by rw [hopF] at hnext; exact hnext)
                  exact ⟨io, hio, IrSymRunRes.mono_mem (Nat.le_refl _) n.pred_le rfl rfl (fun _ _ => rfl) hres⟩)

private theorem runIrInsts_sound_addrElem {W : Ir.World} {M : Ir.Module} {f : Ir.FnId} {blk : Ir.Bid}
    {blocks : Array Ir.Block} {L : Layout} {c : Code} {aTpl : A64.State}
    {b : Ir.Block} {nonNegVars : List Nat} {endOut : Ir.End → Prop}
    {inst : Ir.Inst} {rest : List Ir.Inst} {pos : Nat} {irEnv : Ir.Env} {m : Ir.Mem}
    {symEnv : List (Ir.Vid × Ir.Ty × SymExpr)} {ρ : SymEnv}
    {path : SymCond} {writes : List SymWrite} {reads : List SymRead} {memId : Nat} {n : RunLen}
    {outs : List IrSymOutcome}
    (hbM : M.block? f blk = some b)
    (hdrop : b.insts.toList.drop pos = inst :: rest)
    (hdrop' : b.insts.toList.drop (pos + 1) = rest)
    (hns : inst.op ≠ .slot)
    (hop : inst.op = .addrElem)
    (hrun : runIrInsts M f blk blocks nonNegVars (inst :: rest) pos symEnv path writes reads memId = .ok outs)
    (henv : IrEnvFindRel M.tab.types ρ irEnv symEnv)
    (henvLe : IrEnvMemLe memId symEnv)
    (hnnOk : NonNegVarsOk ρ nonNegVars)
    (hpath : evalSymCond ρ path = true)
    (hpathLe : condMemLe memId path)
    (hwOk : IrWritesOk memId writes)
    (hrOk : IrReadsOk memId reads)
    (hstep : MemIrStepOk L ρ writes reads)
    (hcd : IrWritesCodeDisj c ρ writes)
    (hrd : IrReadsFrameDisj L ρ reads)
    (hmOk : m.Ok) (hdisj : DisjointMem L m) (hcmt : CodeMatchesText c m)
    (hagree : MemAgree m { aTpl with mem := ρ.memAt memId })
    (hEnds : IrEndsInitN W M n ⟨[⟨f, blk, pos, irEnv, [], .none⟩], m⟩ endOut)
    (hnotWrong : ∀ w, ¬ endOut (.wrong w))
    (hih : ∀ (pos' : Nat) (irEnv' : Ir.Env) (m' : Ir.Mem) (symEnv' : List (Ir.Vid × Ir.Ty × SymExpr))
        (ρ' : SymEnv) (path' : SymCond) (writes' : List SymWrite) (reads' : List SymRead) (memId' : Nat)
        (outs' : List IrSymOutcome),
        b.insts.toList.drop pos' = rest →
        runIrInsts M f blk blocks nonNegVars rest pos' symEnv' path' writes' reads' memId' = .ok outs' →
        IrEnvFindRel M.tab.types ρ' irEnv' symEnv' →
        IrEnvMemLe memId' symEnv' →
        NonNegVarsOk ρ' nonNegVars →
        evalSymCond ρ' path' = true →
        condMemLe memId' path' →
        IrWritesOk memId' writes' →
        IrReadsOk memId' reads' →
        MemIrStepOk L ρ' writes' reads' →
        IrWritesCodeDisj c ρ' writes' →
        IrReadsFrameDisj L ρ' reads' →
        m'.Ok → DisjointMem L m' → CodeMatchesText c m' →
        MemAgree m' { aTpl with mem := ρ'.memAt memId' } →
        IrEndsInitN W M n.pred ⟨[⟨f, blk, pos', irEnv', [], .none⟩], m'⟩ endOut →
        ∃ io ∈ outs', IrSymRunRes W M f L c aTpl ρ' memId' n.pred endOut io) :
    ∃ io ∈ outs, IrSymRunRes W M f L c aTpl ρ memId n endOut io := by
  unfold runIrInsts at hrun; dsimp only at hrun; rw [hop] at hrun; dsimp only at hrun
  cases hty : inst.ty with
  | none => rw [hty] at hrun; cases hrun
  | some rty =>
    cases h0 : inst.args[0]? with
    | none => rw [hty, h0] at hrun; cases hrun
    | some o0 =>
      cases ha : irOpndSym M symEnv o0 with
      | none => rw [hty, h0] at hrun; dsimp only at hrun; rw [ha] at hrun; cases hrun
      | some base =>
        cases h1 : inst.args[1]? with
        | none => rw [hty, h0] at hrun; dsimp only at hrun; rw [ha, h1] at hrun; cases hrun
        | some o1 =>
          cases hi : irOpndSym M symEnv o1 with
          | none => rw [hty, h0] at hrun; dsimp only at hrun; rw [ha, h1] at hrun; dsimp only at hrun; rw [hi] at hrun; cases hrun
          | some idx =>
            cases ht0 : inst.tys.getD 0 none with
            | none => rw [hty, h0] at hrun; dsimp only at hrun; rw [ha, h1] at hrun; dsimp only at hrun; rw [hi, ht0] at hrun; cases hrun
            | some pty =>
              rw [hty] at hrun; rw [h0] at hrun; dsimp only at hrun; rw [ha] at hrun; rw [h1] at hrun; dsimp only at hrun; rw [hi] at hrun; rw [ht0] at hrun; dsimp only at hrun
              cases hnp : argIsNarrowPtr M.tab.types base with
              | none => rw [hnp] at hrun; simp at hrun
              | some ptyA =>
                rw [hnp] at hrun
                dsimp only [Option.isNone_some, Bool.false_eq_true, ite_false] at hrun
                by_cases hok_p : ((ptyA != pty) || !argIsIntOrLit64 M.tab.types idx || !keyIsNarrowPtr M.tab.types (M.tab.types.key rty)) = true
                · rw [ite_eq_left hok_p] at hrun; cases hrun
                · rw [ite_eq_right hok_p] at hrun
                  have ⟨hidx_i, hnw⟩ : argIsIntOrLit64 M.tab.types idx = true ∧
                      keyIsNarrowPtr M.tab.types (M.tab.types.key rty) = true := by
                    cases h1' : (ptyA != pty) <;> cases h2' : argIsIntOrLit64 M.tab.types idx <;>
                    cases h3' : keyIsNarrowPtr M.tab.types (M.tab.types.key rty) <;> simp_all
                  have hro := irOpndSym_sound_find (F := W.toFixed) henv ha
                  have haddr_val : (Ir.opnd W.toFixed M.tab irEnv o0).word = evalSymExpr ρ base.expr := by
                    cases base with
                    | lit _ _ => simp [argIsNarrowPtr] at hnp
                    | typed tya ea =>
                      simp only [argIsNarrowPtr] at hnp
                      by_cases hkw : keyIsNarrowPtr M.tab.types (M.tab.types.key tya) = true
                      · rw [ite_eq_left hkw] at hnp
                        have hta : tya = ptyA := Option.some.inj hnp
                        subst hta
                        unfold IrSymArg.expr
                        have hv : ValRep M.tab.types tya (Ir.opnd W.toFixed M.tab irEnv o0) (evalSymExpr ρ ea) := by
                          cases hro with | typed h => exact h
                        cases hnp' : M.tab.types.key tya with
                        | ref _ u =>
                          unfold ValRep at hv; rw [hnp'] at hv
                          cases hval : Ir.opnd W.toFixed M.tab irEnv o0 <;> rw [hval] at hv <;> first | exact False.elim hv | exact hv.2.symm
                        | ptr _ u =>
                          unfold ValRep at hv; rw [hnp'] at hv
                          cases hval : Ir.opnd W.toFixed M.tab irEnv o0 <;> rw [hval] at hv <;> first | exact False.elim hv | exact hv.2.symm
                        | _ => simp [keyIsNarrowPtr, hnp'] at hkw
                      · rw [ite_eq_right hkw] at hnp; cases hnp
                  have hri := irOpndSym_sound_find (F := W.toFixed) henv hi
                  have haLe := irOpndSym_memLe henvLe ha
                  have hiLe := irOpndSym_memLe henvLe hi
                  obtain ⟨ar, har⟩ := args_get_two h0 h1
                  have ht0' : (inst.tys[0]?.getD none).getD 0 = pty := by
                    change (inst.tys.getD 0 none).getD 0 = pty
                    rw [ht0]; rfl
                  have hp_ir : M.tab.types.param .addrElem rty (inst.tys.map (fun u => match u with | some u => M.tab.types.key u | none => .int true .w64)) = false := by
                    simp [Ir.Types.param, Ir.Op.lanewise, Ir.Op.scalar]
                  obtain ⟨n1, hn1, hnext⟩ := irEndsInitN_step_next hEnds (fun ch => by
                    rw [step_inst_eq hbM hdrop hns, hop, hty]
                    dsimp only [Ir.stepAct, Ir.act]
                    rw [ite_eq_right (by intro hp; simp only [Option.getD_some] at hp; exact absurd (hp_ir.symm.trans hp) Bool.false_ne_true)])
                  have hidx_bv : BitVec.ofInt 64 ((Ir.opnd W.toFixed M.tab irEnv o1).toInt * (M.tab.types.elem pty : Int)) =
                      evalSymExpr ρ idx.expr * BitVec.ofNat 64 (M.tab.types.elem pty) := by
                    rw [bitvec_ofInt_mul_nat, val_toInt_word_of_int_or_lit hri hidx_i]
                  have hvr : ValRep M.tab.types rty
                      (.addr (evalSymExpr ρ base.expr + BitVec.ofInt 64 ((Ir.opnd W.toFixed M.tab irEnv o1).toInt * (M.tab.types.elem pty : Int))))
                      (evalSymExpr ρ (.bin .add .x base.expr (simpConst (.bin .mul .x idx.expr (.const (BitVec.ofNat 64 (M.tab.types.elem pty))))))) := by
                    simp only [evalSymExpr, eval_simpConst, evalSymBin, A64.State.maskWidth, hidx_bv]
                    unfold ValRep
                    cases hk : M.tab.types.key rty with
                    | ref _ u => simp [keyIsNarrowPtr, hk] at hnw; exact ⟨hnw, rfl⟩
                    | ptr _ u => simp [keyIsNarrowPtr, hk] at hnw; exact ⟨hnw, rfl⟩
                    | _ => simp [keyIsNarrowPtr, hk] at hnw
                  have hle_e : exprMemLe memId (.bin .add .x base.expr (simpConst (.bin .mul .x idx.expr (.const (BitVec.ofNat 64 (M.tab.types.elem pty)))))) :=
                    exprMemLe_bin .add .x haLe (exprMemLe_simpConst (exprMemLe_bin .mul .x hiLe (exprMemLe_const _)))
                  have ⟨hrel', hle'⟩ := bind_ir_res_step hty henv henvLe hvr hle_e
                  rw [hty] at hrel' hle'
                  have hrun' : runIrInsts M f blk blocks nonNegVars rest (pos + 1)
                      (match inst.res, some rty with
                        | some v, some ty' => (v, ty', simpConst (.bin .add .x base.expr (simpConst (.bin .mul .x idx.expr (.const (BitVec.ofNat 64 (M.tab.types.elem pty))))))) :: symEnv
                        | _, _ => symEnv)
                      path writes reads memId = .ok outs := hrun
                  have hnext' : IrEndsInitN W M n.pred ⟨[⟨f, blk, pos + 1, irEnv.set inst.res (some (.addr (evalSymExpr ρ base.expr + BitVec.ofInt 64 ((Ir.opnd W.toFixed M.tab irEnv o1).toInt * (M.tab.types.elem pty : Int))))), [], .none⟩], m⟩ endOut := by
                    subst hn1; simpa [Ir.Frame.after, har, ht0', haddr_val] using hnext
                  obtain ⟨io, hio, hres⟩ := hih (pos + 1) _ m _ ρ path writes reads memId outs hdrop' hrun' hrel' hle'
                    hnnOk hpath hpathLe hwOk hrOk hstep hcd hrd hmOk hdisj hcmt hagree hnext'
                  exact ⟨io, hio, IrSymRunRes.mono_mem (Nat.le_refl _) n.pred_le rfl rfl (fun _ _ => rfl) hres⟩

private theorem runIrInsts_sound_checkBounds {W : Ir.World} {M : Ir.Module} {f : Ir.FnId} {blk : Ir.Bid}
    {blocks : Array Ir.Block} {L : Layout} {c : Code} {aTpl : A64.State}
    {b : Ir.Block} {nonNegVars : List Nat} {endOut : Ir.End → Prop}
    {inst : Ir.Inst} {rest : List Ir.Inst} {pos : Nat} {irEnv : Ir.Env} {m : Ir.Mem}
    {symEnv : List (Ir.Vid × Ir.Ty × SymExpr)} {ρ : SymEnv}
    {path : SymCond} {writes : List SymWrite} {reads : List SymRead} {memId : Nat} {n : RunLen}
    {outs : List IrSymOutcome}
    (hbM : M.block? f blk = some b)
    (hdrop : b.insts.toList.drop pos = inst :: rest)
    (hdrop' : b.insts.toList.drop (pos + 1) = rest)
    (hns : inst.op ≠ .slot)
    (hop : inst.op = .checkBounds)
    (hrun : runIrInsts M f blk blocks nonNegVars (inst :: rest) pos symEnv path writes reads memId = .ok outs)
    (henv : IrEnvFindRel M.tab.types ρ irEnv symEnv)
    (henvLe : IrEnvMemLe memId symEnv)
    (hnnOk : NonNegVarsOk ρ nonNegVars)
    (hpath : evalSymCond ρ path = true)
    (hpathLe : condMemLe memId path)
    (hwOk : IrWritesOk memId writes)
    (hrOk : IrReadsOk memId reads)
    (hstep : MemIrStepOk L ρ writes reads)
    (hcd : IrWritesCodeDisj c ρ writes)
    (hrd : IrReadsFrameDisj L ρ reads)
    (hmOk : m.Ok) (hdisj : DisjointMem L m) (hcmt : CodeMatchesText c m)
    (hagree : MemAgree m { aTpl with mem := ρ.memAt memId })
    (hEnds : IrEndsInitN W M n ⟨[⟨f, blk, pos, irEnv, [], .none⟩], m⟩ endOut)
    (hnotWrong : ∀ w, ¬ endOut (.wrong w))
    (hih : ∀ (pos' : Nat) (irEnv' : Ir.Env) (m' : Ir.Mem) (symEnv' : List (Ir.Vid × Ir.Ty × SymExpr))
        (ρ' : SymEnv) (path' : SymCond) (writes' : List SymWrite) (reads' : List SymRead) (memId' : Nat)
        (outs' : List IrSymOutcome),
        b.insts.toList.drop pos' = rest →
        runIrInsts M f blk blocks nonNegVars rest pos' symEnv' path' writes' reads' memId' = .ok outs' →
        IrEnvFindRel M.tab.types ρ' irEnv' symEnv' →
        IrEnvMemLe memId' symEnv' →
        NonNegVarsOk ρ' nonNegVars →
        evalSymCond ρ' path' = true →
        condMemLe memId' path' →
        IrWritesOk memId' writes' →
        IrReadsOk memId' reads' →
        MemIrStepOk L ρ' writes' reads' →
        IrWritesCodeDisj c ρ' writes' →
        IrReadsFrameDisj L ρ' reads' →
        m'.Ok → DisjointMem L m' → CodeMatchesText c m' →
        MemAgree m' { aTpl with mem := ρ'.memAt memId' } →
        IrEndsInitN W M n.pred ⟨[⟨f, blk, pos', irEnv', [], .none⟩], m'⟩ endOut →
        ∃ io ∈ outs', IrSymRunRes W M f L c aTpl ρ' memId' n.pred endOut io) :
    ∃ io ∈ outs, IrSymRunRes W M f L c aTpl ρ memId n endOut io := by
  unfold runIrInsts at hrun; dsimp only at hrun; rw [hop] at hrun; dsimp only at hrun
  cases h0 : inst.args[0]? with
  | none => rw [h0] at hrun; cases hrun
  | some o0 =>
    cases ha : irOpndSym M symEnv o0 with
    | none => rw [h0] at hrun; dsimp only at hrun; rw [ha] at hrun; cases hrun
    | some a =>
      cases h1 : inst.args[1]? with
      | none => rw [h0] at hrun; dsimp only at hrun; rw [ha, h1] at hrun; cases hrun
      | some o1 =>
        cases hb : irOpndSym M symEnv o1 with
        | none => rw [h0] at hrun; dsimp only at hrun; rw [ha, h1] at hrun; dsimp only at hrun; rw [hb] at hrun; cases hrun
        | some b_ =>
          rw [h0] at hrun; dsimp only at hrun; rw [ha] at hrun; rw [h1] at hrun; dsimp only at hrun; rw [hb] at hrun; dsimp only at hrun
          by_cases hnn_bad : (!countArg M.tab.types nonNegVars a || !countArg M.tab.types nonNegVars b_) = true
          · rw [ite_eq_left hnn_bad] at hrun; cases hrun
          · rw [ite_eq_right hnn_bad] at hrun
            have ⟨hnna, hnnb⟩ : countArg M.tab.types nonNegVars a = true ∧ countArg M.tab.types nonNegVars b_ = true := by
              cases h1' : countArg M.tab.types nonNegVars a <;> cases h2' : countArg M.tab.types nonNegVars b_ <;>
                first | exact ⟨rfl, rfl⟩ | (exfalso; rw [h1', h2'] at hnn_bad; exact hnn_bad (by decide))
            have hra := irOpndSym_sound_find (F := W.toFixed) henv ha
            have hrb := irOpndSym_sound_find (F := W.toFixed) henv hb
            have haLe := irOpndSym_memLe henvLe ha
            have hbLe := irOpndSym_memLe henvLe hb
            cases hrest : runIrInsts M f blk blocks nonNegVars rest (pos + 1) symEnv
                (normCond (simpAnd path (simpNot (.cmp .ule .x b_.expr a.expr)))) writes reads memId with
            | error e => rw [hrest] at hrun; simp [bind, Except.bind] at hrun
            | ok okOuts =>
              rw [hrest] at hrun; simp only [bind, Except.bind, Except.ok.injEq] at hrun; subst hrun
              obtain ⟨ar, har⟩ := args_get_two h0 h1
              have hp_ir : M.tab.types.param .checkBounds (inst.ty.getD 0)
                  (inst.tys.map (fun u => match u with | some u => M.tab.types.key u | none => .int true .w64)) = false := by
                simp [Ir.Types.param, Ir.Op.lanewise, Ir.Op.scalar]
              have ⟨_, ha_nat⟩ := countArg_nonneg hnnOk hra hnna
              have ⟨_, hb_nat⟩ := countArg_nonneg hnnOk hrb hnnb
              have hle_iff : (evalSymExpr ρ b_.expr ≤ evalSymExpr ρ a.expr) ↔
                  ((Ir.opnd W.toFixed M.tab irEnv o1).toInt ≤ (Ir.opnd W.toFixed M.tab irEnv o0).toInt) := by
                rw [BitVec.le_def, ha_nat, hb_nat]; omega
              by_cases hok_b : (Ir.opnd W.toFixed M.tab irEnv o0).toInt < (Ir.opnd W.toFixed M.tab irEnv o1).toInt
              · obtain ⟨n1, hn1, hnext⟩ := irEndsInitN_step_next hEnds (fun ch => by
                  rw [step_inst_eq hbM hdrop hns, hop]
                  dsimp only [Ir.stepAct, Ir.act]
                  rw [ite_eq_right (by intro hp; exact absurd (hp_ir.symm.trans hp) Bool.false_ne_true)]
                  simp only [har, List.map_cons, List.getD_cons_zero, List.getD_cons_succ, hok_b, ite_true]; rfl)
                have hbad_f : evalSymCond ρ (SymCond.cmp .ule .x b_.expr a.expr) = false := by
                  simp only [evalSymCond, evalSymCmp, A64.State.maskWidth]
                  exact decide_eq_false (fun h => by have := hle_iff.mp h; omega)
                have hok_c : evalSymCond ρ (normCond (simpAnd path (simpNot (.cmp .ule .x b_.expr a.expr)))) = true := by
                  rw [eval_normCond, eval_simpAnd, eval_simpNot, hpath, hbad_f]; rfl
                have hok_le := normCond_memLe (simpAnd_memLe hpathLe (simpNot_memLe (condMemLe_cmp .ule .x hbLe haLe)))
                have hfr : (Ir.Frame.mk f blk pos irEnv [] .none).after inst.res none =
                    ⟨f, blk, pos + 1, irEnv, [], .none⟩ := by cases inst.res <;> rfl
                rw [hfr] at hnext
                obtain ⟨io, hio, hres⟩ := hih (pos + 1) irEnv m symEnv ρ _ writes reads memId okOuts
                  hdrop' hrest henv henvLe hnnOk hok_c hok_le hwOk hrOk hstep hcd hrd hmOk hdisj hcmt hagree (by subst hn1; simpa [Ir.Frame.after] using hnext)
                exact ⟨io, List.mem_cons_of_mem _ hio, IrSymRunRes.mono_mem (Nat.le_refl _) n.pred_le rfl rfl (fun _ _ => rfl) hres⟩
              · have heq := irEndsInitN_step_fin hEnds (fun ch => by
                  rw [step_inst_eq hbM hdrop hns, hop]
                  dsimp only [Ir.stepAct, Ir.act]
                  rw [ite_eq_right (by intro hp; exact absurd (hp_ir.symm.trans hp) Bool.false_ne_true)]
                  simp only [har, List.map_cons, List.getD_cons_zero, List.getD_cons_succ, hok_b]; rfl)
                have hbad_t : evalSymCond ρ (SymCond.cmp .ule .x b_.expr a.expr) = true := by
                  simp only [evalSymCond, evalSymCmp, A64.State.maskWidth]
                  exact decide_eq_true (hle_iff.mpr (by omega))
                have htc : evalSymCond ρ (normCond (simpAnd path (.cmp .ule .x b_.expr a.expr))) = true := by
                  rw [eval_normCond, eval_simpAnd, hpath, hbad_t]; rfl
                exact ⟨{ cond := normCond (simpAnd path (.cmp .ule .x b_.expr a.expr)), writes := writes, reads := reads, end_ := .trap .bounds inst.site },
                  List.mem_cons_self, .trap ρ .bounds inst.site m rfl rfl (fun _ _ => rfl)
                  htc rfl heq hstep (fun w hw => (hwOk.2 w hw).1) hcd hrd (by rw [hwOk.symWriteIr_eq]) hmOk hdisj hcmt (by rwa [hwOk.1])⟩

private theorem runIrInsts_sound_panic {W : Ir.World} {M : Ir.Module} {f : Ir.FnId} {blk : Ir.Bid}
    {blocks : Array Ir.Block} {L : Layout} {c : Code} {aTpl : A64.State}
    {b : Ir.Block} {nonNegVars : List Nat} {endOut : Ir.End → Prop}
    {inst : Ir.Inst} {rest : List Ir.Inst} {pos : Nat} {irEnv : Ir.Env} {m : Ir.Mem}
    {symEnv : List (Ir.Vid × Ir.Ty × SymExpr)} {ρ : SymEnv}
    {path : SymCond} {writes : List SymWrite} {reads : List SymRead} {memId : Nat} {n : RunLen}
    {outs : List IrSymOutcome} {k : Ir.TrapKind}
    (hbM : M.block? f blk = some b)
    (hdrop : b.insts.toList.drop pos = inst :: rest)
    (hns : inst.op ≠ .slot)
    (hop : inst.op = .panic k)
    (hrun : runIrInsts M f blk blocks nonNegVars (inst :: rest) pos symEnv path writes reads memId = .ok outs)
    (hpath : evalSymCond ρ path = true)
    (hwOk : IrWritesOk memId writes)
    (hstep : MemIrStepOk L ρ writes reads)
    (hcd : IrWritesCodeDisj c ρ writes)
    (hrd : IrReadsFrameDisj L ρ reads)
    (hmOk : m.Ok) (hdisj : DisjointMem L m) (hcmt : CodeMatchesText c m)
    (hagree : MemAgree m { aTpl with mem := ρ.memAt memId })
    (hEnds : IrEndsInitN W M n ⟨[⟨f, blk, pos, irEnv, [], .none⟩], m⟩ endOut) :
    ∃ io ∈ outs, IrSymRunRes W M f L c aTpl ρ memId n endOut io := by
  have hrun_p : [{ cond := path, writes := writes, reads := reads, end_ := .trap k inst.site }] = outs := by
    unfold runIrInsts at hrun; dsimp only at hrun; rw [hop] at hrun; exact Except.ok.inj hrun
  subst hrun_p
  have hp_ir : M.tab.types.param (.panic k) (inst.ty.getD 0)
      (inst.tys.map (fun u => match u with | some u => M.tab.types.key u | none => .int true .w64)) = false := by
    simp [Ir.Types.param, Ir.Op.lanewise, Ir.Op.scalar]
  have heq := irEndsInitN_step_fin hEnds (fun ch => by
    rw [step_inst_eq hbM hdrop hns, hop]
    dsimp only [Ir.stepAct, Ir.act]
    rw [ite_eq_right (by intro hp; exact absurd (hp_ir.symm.trans hp) Bool.false_ne_true)])
  exact ⟨{ cond := path, writes := writes, reads := reads, end_ := .trap k inst.site },
    List.mem_singleton_self _, .trap ρ k inst.site m rfl rfl (fun _ _ => rfl)
    hpath rfl heq hstep (fun w hw => (hwOk.2 w hw).1) hcd hrd (by rw [hwOk.symWriteIr_eq]) hmOk hdisj hcmt (by rwa [hwOk.1])⟩

private theorem runIrInsts_sound_store {W : Ir.World} {M : Ir.Module} {f : Ir.FnId} {blk : Ir.Bid}
    {blocks : Array Ir.Block} {L : Layout} {c : Code} {aTpl : A64.State}
    {b : Ir.Block} {nonNegVars : List Nat} {endOut : Ir.End → Prop}
    {inst : Ir.Inst} {rest : List Ir.Inst} {pos : Nat} {irEnv : Ir.Env} {m : Ir.Mem}
    {symEnv : List (Ir.Vid × Ir.Ty × SymExpr)} {ρ : SymEnv}
    {path : SymCond} {writes : List SymWrite} {reads : List SymRead} {memId : Nat} {n : RunLen}
    {outs : List IrSymOutcome}
    (hLOk : L.CodeOk c)
    (hbM : M.block? f blk = some b)
    (hdrop : b.insts.toList.drop pos = inst :: rest)
    (hdrop' : b.insts.toList.drop (pos + 1) = rest)
    (hns : inst.op ≠ .slot)
    (hop : inst.op = .store)
    (hrun : runIrInsts M f blk blocks nonNegVars (inst :: rest) pos symEnv path writes reads memId = .ok outs)
    (henv : IrEnvFindRel M.tab.types ρ irEnv symEnv)
    (henvLe : IrEnvMemLe memId symEnv)
    (hnnOk : NonNegVarsOk ρ nonNegVars)
    (hpath : evalSymCond ρ path = true)
    (hpathLe : condMemLe memId path)
    (hwOk : IrWritesOk memId writes)
    (hrOk : IrReadsOk memId reads)
    (hstep : MemIrStepOk L ρ writes reads)
    (hcd : IrWritesCodeDisj c ρ writes)
    (hrd : IrReadsFrameDisj L ρ reads)
    (hmOk : m.Ok) (hdisj : DisjointMem L m) (hcmt : CodeMatchesText c m)
    (hagree : MemAgree m { aTpl with mem := ρ.memAt memId })
    (hEnds : IrEndsInitN W M n ⟨[⟨f, blk, pos, irEnv, [], .none⟩], m⟩ endOut)
    (hnotWrong : ∀ w, ¬ endOut (.wrong w))
    (hih : ∀ (pos' : Nat) (irEnv' : Ir.Env) (m' : Ir.Mem) (symEnv' : List (Ir.Vid × Ir.Ty × SymExpr))
        (ρ' : SymEnv) (path' : SymCond) (writes' : List SymWrite) (reads' : List SymRead) (memId' : Nat)
        (outs' : List IrSymOutcome),
        b.insts.toList.drop pos' = rest →
        runIrInsts M f blk blocks nonNegVars rest pos' symEnv' path' writes' reads' memId' = .ok outs' →
        IrEnvFindRel M.tab.types ρ' irEnv' symEnv' →
        IrEnvMemLe memId' symEnv' →
        NonNegVarsOk ρ' nonNegVars →
        evalSymCond ρ' path' = true →
        condMemLe memId' path' →
        IrWritesOk memId' writes' →
        IrReadsOk memId' reads' →
        MemIrStepOk L ρ' writes' reads' →
        IrWritesCodeDisj c ρ' writes' →
        IrReadsFrameDisj L ρ' reads' →
        m'.Ok → DisjointMem L m' → CodeMatchesText c m' →
        MemAgree m' { aTpl with mem := ρ'.memAt memId' } →
        IrEndsInitN W M n.pred ⟨[⟨f, blk, pos', irEnv', [], .none⟩], m'⟩ endOut →
        ∃ io ∈ outs', IrSymRunRes W M f L c aTpl ρ' memId' n.pred endOut io) :
    ∃ io ∈ outs, IrSymRunRes W M f L c aTpl ρ memId n endOut io := by
  unfold runIrInsts at hrun; dsimp only at hrun; rw [hop] at hrun; dsimp only at hrun
  cases h0 : inst.args[0]? with
  | none => rw [h0] at hrun; cases hrun
  | some o0 =>
    cases ha : irOpndSym M symEnv o0 with
    | none => rw [h0] at hrun; dsimp only at hrun; rw [ha] at hrun; cases hrun
    | some addr =>
      cases h1 : inst.args[1]? with
      | none => rw [h0] at hrun; dsimp only at hrun; rw [ha, h1] at hrun; cases hrun
      | some o1 =>
        cases hv : irOpndSym M symEnv o1 with
        | none => rw [h0] at hrun; dsimp only at hrun; rw [ha, h1] at hrun; dsimp only at hrun; rw [hv] at hrun; cases hrun
        | some val =>
          cases ht0 : inst.tys.getD 0 none with
          | none => rw [h0] at hrun; dsimp only at hrun; rw [ha, h1] at hrun; dsimp only at hrun; rw [hv, ht0] at hrun; cases hrun
          | some pty =>
            rw [h0] at hrun; dsimp only at hrun; rw [ha, h1] at hrun; dsimp only at hrun; rw [hv, ht0] at hrun; dsimp only at hrun
            cases hnp : argIsNarrowPtr M.tab.types addr with
            | none => rw [hnp] at hrun; simp at hrun
            | some ptyA =>
              rw [hnp] at hrun
              dsimp only [Option.isNone_some, Bool.false_eq_true, ite_false] at hrun
              by_cases hpt_ok : ((ptyA != pty) || !keyIsNarrowPtr M.tab.types (M.tab.types.key pty)) = true
              · rw [ite_eq_left hpt_ok] at hrun; cases hrun
              · rw [ite_eq_right hpt_ok] at hrun
                have ⟨hpty_eq, _⟩ : ptyA = pty ∧ keyIsNarrowPtr M.tab.types (M.tab.types.key pty) = true := by
                  cases h1' : (ptyA != pty) <;> cases h2' : keyIsNarrowPtr M.tab.types (M.tab.types.key pty) <;>
                    first | exact ⟨eq_of_beq (by simpa [bne] using h1'), rfl⟩ | (exfalso; rw [h1', h2'] at hpt_ok; exact hpt_ok (by decide))
                subst hpty_eq
                let vty := M.tab.types.pointee ptyA
                split at hrun
                · cases hrun
                · rename_i hv_ok
                  have hmv : argMatchesTy M.tab.types vty val = true := by
                    cases h1' : isScalarTy M.tab.types vty <;> cases h2' : argMatchesTy M.tab.types vty val
                    · exfalso; exact hv_ok (by dsimp only [vty] at h1' h2'; rw [h1', h2']; rfl)
                    · rfl
                    · exfalso; exact hv_ok (by dsimp only [vty] at h1' h2'; rw [h1', h2']; rfl)
                    · rfl
                  split at hrun
                  · cases hrun
                  · rename_i hsw_not
                    have hsw : scalarByteWidth M.tab.types vty = some (M.tab.types.lay vty).size := by
                      cases h : scalarByteWidth M.tab.types vty with
                      | none =>
                        exfalso; exact hsw_not (by dsimp only [vty] at h; rw [h]; rfl)
                      | some n =>
                        by_cases he : n = (M.tab.types.lay vty).size
                        · exact congrArg some he
                        · exfalso; exact hsw_not (by dsimp only [vty] at h he; rw [h]; simp [bne, he])
                    cases hmw : mwOfSize (M.tab.types.lay vty).size with
                    | none => rw [hmw] at hrun; simp at hrun
                    | some mw =>
                      rw [hmw] at hrun; dsimp only at hrun
                      have hpr := argIsNarrowPtr_sound (irOpndSym_sound_find (F := W.toFixed) henv ha) hnp
                      have hrv := argMatchesTy_sound (irOpndSym_sound_find (F := W.toFixed) henv hv) hmv
                      have haLe := irOpndSym_memLe henvLe ha
                      have hvLe := irOpndSym_memLe henvLe hv
                      obtain ⟨ar, har⟩ := args_get_two h0 h1
                      have haddr_val : Ir.opnd W.toFixed M.tab irEnv o0 = .addr (evalSymExpr ρ addr.expr) := argIsNarrowPtr_val (irOpndSym_sound_find (F := W.toFixed) henv ha) hnp
                      have hp_ir : M.tab.types.param .store (inst.ty.getD 0) (inst.tys.map (fun u => match u with | some u => M.tab.types.key u | none => .int true .w64)) = false := by
                        simp [Ir.Types.param, Ir.Op.lanewise, Ir.Op.scalar]
                      have hreach_none : m.reach (evalSymExpr ρ addr.expr) (M.tab.types.lay vty).size true = none := by
                        cases hrc : m.reach (evalSymExpr ρ addr.expr) (M.tab.types.lay vty).size true with
                        | none => rfl
                        | some w =>
                          have hwrong := irEndsInitN_step_fin hEnds (fun ch => by
                            rw [step_inst_eq hbM hdrop hns, hop]
                            dsimp only [Ir.stepAct, Ir.act]
                            rw [ite_eq_right (by intro hp; exact absurd (hp_ir.symm.trans hp) Bool.false_ne_true)]
                            simp only [har, List.map_cons, List.getD_cons_zero, List.getD_cons_succ,
                              Ir.storeAt, haddr_val, Ir.Val.word, Option.getD_some, ht0]
                            dsimp only [vty] at hrc
                            rw [hrc])
                          exact absurd hwrong (hnotWrong w)
                      let m' := m.write (evalSymExpr ρ addr.expr) (M.tab.types.store vty (Ir.opnd W.toFixed M.tab irEnv o1))
                      let wLog : SymWrite := { id := memId, space := .irMem, addr := simpConst addr.expr, mw := mw, val := simpConst val.expr }
                      let memNext := applyMemWrite (ρ.memAt memId) wLog.mw (evalSymExpr ρ wLog.addr) (evalSymExpr ρ wLog.val)
                      let ρ' := extendMem ρ memId memNext
                      obtain ⟨n1, hn1, hnext⟩ := irEndsInitN_step_next hEnds (fun ch => by
                        rw [step_inst_eq hbM hdrop hns, hop]
                        dsimp only [Ir.stepAct, Ir.act]
                        rw [ite_eq_right (by intro hp; exact absurd (hp_ir.symm.trans hp) Bool.false_ne_true)]
                        simp only [har, List.map_cons, List.getD_cons_zero, List.getD_cons_succ,
                          Ir.storeAt, haddr_val, Ir.Val.word, Option.getD_some, ht0]
                        dsimp only [vty] at hreach_none
                        rw [hreach_none])
                      have hfr : (Ir.Frame.mk f blk pos irEnv [] .none).after inst.res none =
                          ⟨f, blk, pos + 1, irEnv, [], .none⟩ := by cases inst.res <;> rfl
                      rw [hfr] at hnext
                      have hmw_b : mw.bytes = (M.tab.types.lay vty).size := by
                        change mwOfSize (M.tab.types.lay vty).size = some mw at hmw
                        revert hmw
                        generalize (M.tab.types.lay vty).size = n
                        intro hmw
                        unfold mwOfSize at hmw
                        split at hmw <;> (try cases hmw) <;> rfl
                      have hsz_pos : 0 < (M.tab.types.lay vty).size := by rw [← hmw_b]; cases mw <;> decide
                      have hcells_len : (M.tab.types.store vty (Ir.opnd W.toFixed M.tab irEnv o1)).length = (M.tab.types.lay vty).size := by
                        have ⟨_, hcells⟩ := store_scalar_cells_eq hrv rfl hsw hmw
                        rw [hcells]; simp [bytes_length, hmw_b]
                      have hmOk' : m'.Ok := mem_ok_write hmOk (by rw [hcells_len]; exact hreach_none)
                      have hdisj' : DisjointMem L m' := disjointMem_write hdisj
                      have hcmt' : CodeMatchesText c m' := codeMatchesText_write hmOk hcmt (by rw [hcells_len]; exact hreach_none)
                      have hagree' : MemAgree m' { aTpl with mem := ρ'.memAt (memId + 1) } := by
                        rw [extendMem_memAt_succ]
                        have hmeq : memNext = (A64.writeMem { aTpl with mem := ρ.memAt memId } mw (evalSymExpr ρ addr.expr) (evalSymExpr ρ val.expr)).mem := by
                          dsimp only [memNext, wLog]; rw [eval_simpConst, eval_simpConst, writeMem_mem_eq]
                        rw [hmeq]
                        exact memAgree_write_scalar hmOk hagree hreach_none hrv rfl hsw hmw
                      obtain ⟨r, hr, hhas, hfd, _, hcd_r⟩ := reach_none_props hmOk hsz_pos hdisj hreach_none
                      have hcode_w : ∀ j, j < mw.bytes → ∀ i, i < c.size →
                          c.base + BitVec.ofNat 64 i ≠ evalSymExpr ρ addr.expr + BitVec.ofNat 64 j := by
                        intro j hj i hi heq
                        have h1' := span_contains_code_byte hLOk hi
                        rw [heq] at h1'
                        have h2' := hcd_r rfl j (by omega)
                        exact absurd h1' (by simp [h2'])
                      have hframe_w : ∀ j, j < mw.bytes →
                          L.frameSpan.contains (evalSymExpr ρ addr.expr + BitVec.ofNat 64 j) 1 = false := by
                        intro j hj; exact hfd j (by omega)
                      have hmapped_w : ∀ j : Nat, j < wLog.mw.bytes →
                          ∃ b, ρ.memAt memId (evalSymExpr ρ wLog.addr + BitVec.ofNat 64 j) = some b := by
                        intro j hj
                        have hj' : j < (M.tab.types.lay vty).size := by
                          dsimp only [wLog] at hj; omega
                        have hsub := hhas j hj'
                        unfold Span.contains regionSpan at hsub
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at hsub
                        have h1 : r.base.toNat ≤ (evalSymExpr ρ addr.expr + BitVec.ofNat 64 j).toNat := hsub.1.1
                        have h2 : (evalSymExpr ρ addr.expr + BitVec.ofNat 64 j).toNat + 1 ≤ r.base.toNat + r.size := hsub.1.2
                        have hoff_lt : (evalSymExpr ρ addr.expr + BitVec.ofNat 64 j).toNat - r.base.toNat < r.size := by omega
                        have haddr_eq : r.base + BitVec.ofNat 64 ((evalSymExpr ρ addr.expr + BitVec.ofNat 64 j).toNat - r.base.toNat) =
                            evalSymExpr ρ wLog.addr + BitVec.ofNat 64 j := by
                          dsimp only [wLog]; rw [eval_simpConst]
                          apply BitVec.eq_of_toNat_eq
                          have hlt := (evalSymExpr ρ addr.expr + BitVec.ofNat 64 j).isLt
                          rw [BitVec.toNat_add, BitVec.toNat_ofNat]
                          omega
                        have hma := (hagree r hr _ hoff_lt).1
                        rwa [haddr_eq] at hma
                      have hwa : exprMemLe memId wLog.addr := exprMemLe_simpConst haLe
                      have hwv : exprMemLe memId wLog.val := exprMemLe_simpConst hvLe
                      have hstep' : MemIrStepOk L ρ' (wLog :: writes) reads :=
                        memIrStepOk_cons_store hstep hwOk hrOk hwa hwv
                          (by intro j hj; dsimp only [wLog] at hj ⊢; rw [eval_simpConst]; exact hframe_w j hj)
                          hmapped_w
                      have hcd' : IrWritesCodeDisj c ρ' (wLog :: writes) :=
                        irWritesCodeDisj_cons hwOk hcd hwa
                          (by intro j hj i hi; dsimp only [wLog] at hj ⊢; rw [eval_simpConst]; exact hcode_w j hj i hi)
                      have hrd' : IrReadsFrameDisj L ρ' reads := irReadsFrameDisj_extendMem hrOk hrd
                      have hwOk' : IrWritesOk (memId + 1) (wLog :: writes) :=
                        hwOk.cons rfl rfl hwa hwv
                      have hrOk' : IrReadsOk (memId + 1) reads := hrOk.mono (Nat.le_succ _)
                      have hrel' : IrEnvFindRel M.tab.types ρ' irEnv symEnv := fun v p h => by
                        obtain ⟨val_, h1', h2'⟩ := henv v p h
                        have hmem := henvLe p (List.mem_of_find?_eq_some h)
                        exact ⟨val_, h1', by rw [evalSymExpr_extendMem hmem]; exact h2'⟩
                      have hpath' : evalSymCond ρ' path = true := by
                        rw [evalSymCond_extendMem hpathLe]; exact hpath
                      have hnnOk' : NonNegVarsOk ρ' nonNegVars := fun id hid => by
                        simpa [ρ', extendMem] using hnnOk id hid
                      obtain ⟨io, hio, hres⟩ := hih (pos + 1) irEnv m' symEnv ρ' path (wLog :: writes) reads (memId + 1) outs
                        hdrop' hrun hrel' (henvLe.mono (Nat.le_succ _)) hnnOk' hpath' (condMemLe_mono (Nat.le_succ _) hpathLe)
                        hwOk' hrOk' hstep' hcd' hrd' hmOk' hdisj' hcmt' hagree' (by subst hn1; simpa [Ir.Frame.after] using hnext)
                      exact ⟨io, hio, IrSymRunRes.mono_mem (ρ0 := ρ) (ρ1 := ρ') (memId0 := memId) (memId1 := memId + 1) (n0 := n) (n1 := n.pred) (Nat.le_succ _) n.pred_le rfl rfl (fun k hk => extendMem_memAt_le ρ memId memNext hk) hres⟩

private theorem runIrInsts_sound_select {W : Ir.World} {M : Ir.Module} {f : Ir.FnId} {blk : Ir.Bid}
    {blocks : Array Ir.Block} {L : Layout} {c : Code} {aTpl : A64.State}
    {b : Ir.Block} {nonNegVars : List Nat} {endOut : Ir.End → Prop}
    {inst : Ir.Inst} {rest : List Ir.Inst} {pos : Nat} {irEnv : Ir.Env} {m : Ir.Mem}
    {symEnv : List (Ir.Vid × Ir.Ty × SymExpr)} {ρ : SymEnv}
    {path : SymCond} {writes : List SymWrite} {reads : List SymRead} {memId : Nat} {n : RunLen}
    {outs : List IrSymOutcome}
    (hbM : M.block? f blk = some b)
    (hdrop : b.insts.toList.drop pos = inst :: rest)
    (hns : inst.op ≠ .slot)
    (htys_opq : ∀ u ∈ inst.tys, match u with | some t => (M.tab.types.key t).opaque = false | none => True)
    (hop : inst.op = .select)
    (hrun : runIrInsts M f blk blocks nonNegVars (inst :: rest) pos symEnv path writes reads memId = .ok outs)
    (henv : IrEnvFindRel M.tab.types ρ irEnv symEnv)
    (henvLe : IrEnvMemLe memId symEnv)
    (hpath : evalSymCond ρ path = true)
    (hpathLe : condMemLe memId path)
    (hEnds : IrEndsInitN W M n ⟨[⟨f, blk, pos, irEnv, [], .none⟩], m⟩ endOut)
    (hih_same : ∀ {irEnv' symEnv' path'},
      runIrInsts M f blk blocks nonNegVars rest (pos + 1) symEnv' path' writes reads memId = .ok outs →
      IrEnvFindRel M.tab.types ρ irEnv' symEnv' →
      IrEnvMemLe memId symEnv' →
      evalSymCond ρ path' = true →
      condMemLe memId path' →
      IrEndsInitN W M n.pred ⟨[⟨f, blk, pos + 1, irEnv', [], .none⟩], m⟩ endOut →
      ∃ io ∈ outs, IrSymRunRes W M f L c aTpl ρ memId n endOut io) :
    ∃ io ∈ outs, IrSymRunRes W M f L c aTpl ρ memId n endOut io := by
  unfold runIrInsts at hrun; dsimp only at hrun
  rw [hop] at hrun; dsimp only at hrun
  cases hty : inst.ty with
  | none => rw [hty] at hrun; cases hrun
  | some ty =>
    rw [hty] at hrun
    have hp_ir := act_param_select_false (T := M.tab.types) (ty := ty) htys_opq
    cases h0 : inst.args[0]? with
    | none => rw [h0] at hrun; cases hrun
    | some o0 =>
      rw [h0] at hrun; dsimp only at hrun
      cases hc : irOpndSym M symEnv o0 with
      | none => rw [hc] at hrun; cases hrun
      | some c_ =>
        rw [hc] at hrun
        cases h1 : inst.args[1]? with
        | none => rw [h1] at hrun; cases hrun
        | some o1 =>
          rw [h1] at hrun; dsimp only at hrun
          cases ht : irOpndSym M symEnv o1 with
          | none => rw [ht] at hrun; cases hrun
          | some t_ =>
            rw [ht] at hrun
            cases h2 : inst.args[2]? with
            | none => rw [h2] at hrun; cases hrun
            | some o2 =>
              rw [h2] at hrun; dsimp only at hrun
              cases hf : irOpndSym M symEnv o2 with
              | none => rw [hf] at hrun; cases hrun
              | some f_ =>
                rw [hf] at hrun; dsimp only at hrun
                by_cases hm : (!argIsScalarOrLit64 M.tab.types c_ || !argMatchesTy M.tab.types ty t_ || !argMatchesTy M.tab.types ty f_) = true
                · rw [ite_eq_left hm] at hrun; cases hrun
                · rw [ite_eq_right hm] at hrun
                  have ⟨_, hmt, hmf⟩ : argIsScalarOrLit64 M.tab.types c_ = true ∧
                      argMatchesTy M.tab.types ty t_ = true ∧ argMatchesTy M.tab.types ty f_ = true := by
                    cases h1' : argIsScalarOrLit64 M.tab.types c_ <;>
                    cases h2' : argMatchesTy M.tab.types ty t_ <;>
                    cases h3' : argMatchesTy M.tab.types ty f_ <;>
                    first | exact ⟨rfl, rfl, rfl⟩ | (exfalso; rw [h1', h2', h3'] at hm; exact hm rfl)
                  have hrc := (irOpndSym_sound_find (F := W.toFixed) henv hc).expr_val_toInt_word
                  have hrt := argMatchesTy_sound (irOpndSym_sound_find (F := W.toFixed) henv ht) hmt
                  have hrf := argMatchesTy_sound (irOpndSym_sound_find (F := W.toFixed) henv hf) hmf
                  have hcLe := irOpndSym_memLe henvLe hc
                  have htLe := irOpndSym_memLe henvLe ht
                  have hfLe := irOpndSym_memLe henvLe hf
                  cases har : inst.args with
                  | nil => simp [har] at h0
                  | cons x0 xs1 =>
                    cases xs1 with
                    | nil => simp [har] at h1
                    | cons x1 xs2 =>
                      cases xs2 with
                      | nil => simp [har] at h2
                      | cons x2 xs3 =>
                        simp [har] at h0 h1 h2; subst h0; subst h1; subst h2
                        obtain ⟨n1, hn1, hnext⟩ := irEndsInitN_step_next hEnds (fun ch => by
                          rw [step_inst_eq hbM hdrop hns, hop, hty]
                          dsimp only [Ir.stepAct, Ir.act]
                          rw [ite_eq_right (by intro hp; simp only [Option.getD_some] at hp; exact absurd (hp_ir.symm.trans hp) Bool.false_ne_true)])
                        simp only [har, List.map_cons, List.getD_cons_zero, List.getD_cons_succ, Ir.Frame.after] at hnext
                        have hvr : ValRep M.tab.types ty
                            (if (Ir.opnd W.toFixed M.tab irEnv x0).isTrue
                              then Ir.opnd W.toFixed M.tab irEnv x1
                              else Ir.opnd W.toFixed M.tab irEnv x2)
                            (evalSymExpr ρ (.ite (.cmp .ne .x c_.expr (.const 0#64)) t_.expr f_.expr)) := by
                          change ValRep M.tab.types ty
                            (if (Ir.opnd W.toFixed M.tab irEnv x0).isTrue = true
                              then Ir.opnd W.toFixed M.tab irEnv x1
                              else Ir.opnd W.toFixed M.tab irEnv x2)
                            (if evalSymCond ρ (.cmp .ne .x c_.expr (.const 0#64)) = true
                              then evalSymExpr ρ t_.expr
                              else evalSymExpr ρ f_.expr)
                          have hcond_eq : evalSymCond ρ (.cmp .ne .x c_.expr (.const 0#64)) = (Ir.opnd W.toFixed M.tab irEnv x0).isTrue := by
                            simp only [evalSymCond, evalSymCmp, evalSymExpr]
                            exact hrc.2.symm
                          by_cases htr : (Ir.opnd W.toFixed M.tab irEnv x0).isTrue = true
                          · rw [ite_eq_left htr, ite_eq_left (hcond_eq.trans htr)]; exact hrt
                          · rw [ite_eq_right htr, ite_eq_right (by intro h; exact htr (hcond_eq.symm.trans h))]; exact hrf
                        have hiteLe : exprMemLe memId (.ite (.cmp .ne .x c_.expr (.const 0#64)) t_.expr f_.expr) :=
                          exprMemLe_ite (condMemLe_cmp SymCmp.ne .x hcLe (exprMemLe_const 0#64)) htLe hfLe
                        have ⟨hrel', hle'⟩ := bind_ir_res_step hty henv henvLe hvr hiteLe
                        rw [hty] at hrel' hle'
                        exact hih_same hrun hrel' hle' hpath hpathLe (by subst hn1; simpa [Ir.Frame.after] using hnext)

private theorem param_false_sat {T : Ir.Types} {ty : Ir.Ty} {tys : List (Option Ir.Ty)} (ht : (T.key ty).opaque = false)
    (htys : ∀ u ∈ tys, match u with | some t => (T.key t).opaque = false | none => True) :
    T.param (.cast .sat) ty (tys.map fun u => match u with | some u => T.key u | none => .int true .w64) = false := by
  have h := param_false_of_irTy_list (T := T) (op := .cast .exact) (Or.inr (Or.inr (Or.inl rfl))) ht htys
  exact h

private theorem runIrInsts_sound_arith {W : Ir.World} {M : Ir.Module} {f : Ir.FnId} {blk : Ir.Bid}
    {b : Ir.Block} {endOut : Ir.End → Prop}
    {inst : Ir.Inst} {rest : List Ir.Inst} {pos : Nat} {irEnv : Ir.Env} {m : Ir.Mem}
    {symEnv : List (Ir.Vid × Ir.Ty × SymExpr)} {ρ : SymEnv} {memId : Nat} {n : RunLen} {o : Leaf.Out}
    (hbM : M.block? f blk = some b)
    (hdrop : b.insts.toList.drop pos = inst :: rest)
    (hns : inst.op ≠ .slot)
    (hty_sc : match inst.ty with | some t => isScalarTy M.tab.types t = true | none => True)
    (htys_opq : ∀ u ∈ inst.tys, match u with | some t => (M.tab.types.key t).opaque = false | none => True)
    (hk : arithStep M.tab.selfThread M.tab.types inst.op inst.ty inst.tys
      (match inst.args[0]? with | some o => irOpndSym M symEnv o | none => none)
      (match inst.args[1]? with | some o => irOpndSym M symEnv o | none => none) = some o)
    (henv : IrEnvFindRel M.tab.types ρ irEnv symEnv)
    (henvLe : IrEnvMemLe memId symEnv)
    (hEnds : IrEndsInitN W M n ⟨[⟨f, blk, pos, irEnv, [], .none⟩], m⟩ endOut) :
    Leaf.OutLe memId o ∧
    ((∃ k, Leaf.firstTrap ρ o.traps = some k ∧ endOut (.trap k inst.site m)) ∨
     (Leaf.firstTrap ρ o.traps = none ∧ ∃ irEnv',
        IrEnvFindRel M.tab.types ρ irEnv'
          (match inst.res, inst.ty with | some v, some ty => (v, ty, simpConst o.val) :: symEnv | _, _ => symEnv) ∧
        IrEnvMemLe memId
          (match inst.res, inst.ty with | some v, some ty => (v, ty, simpConst o.val) :: symEnv | _, _ => symEnv) ∧
        IrEndsInitN W M n.pred ⟨[⟨f, blk, pos + 1, irEnv', [], .none⟩], m⟩ endOut)) := by
  have hget : ∀ (i : Nat) (x : IrSymArg),
      (match inst.args[i]? with | some o => irOpndSym M symEnv o | none => none) = some x →
      IrArgRel M.tab.types ρ x ((inst.args.map (Ir.opnd W.toFixed M.tab irEnv)).getD i (.int 0)) ∧ exprMemLe memId x.expr := by
    intro i x hx
    cases h0 : inst.args[i]? with
    | none => rw [h0] at hx; cases hx
    | some o0 =>
      rw [h0] at hx
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, h0]
      exact ⟨irOpndSym_sound_find (F := W.toFixed) henv hx, irOpndSym_memLe henvLe hx⟩
  have hval : ∀ (t : Ir.Ty) (v : Ir.Val), inst.ty = some t → Leaf.firstTrap ρ o.traps = none → Leaf.OutLe memId o →
      ValRep M.tab.types t v (evalSymExpr ρ o.val) →
      (∀ ch : Ir.Choice, Ir.step W.toFixed M ch ⟨[⟨f, blk, pos, irEnv, [], .none⟩], m⟩ =
        Ir.stepAct M ch ⟨f, blk, pos, irEnv, [], .none⟩ [] m inst (.val (some v) m)) →
      (Leaf.firstTrap ρ o.traps = none ∧ ∃ irEnv',
        IrEnvFindRel M.tab.types ρ irEnv'
          (match inst.res, inst.ty with | some v, some ty => (v, ty, simpConst o.val) :: symEnv | _, _ => symEnv) ∧
        IrEnvMemLe memId
          (match inst.res, inst.ty with | some v, some ty => (v, ty, simpConst o.val) :: symEnv | _, _ => symEnv) ∧
        IrEndsInitN W M n.pred ⟨[⟨f, blk, pos + 1, irEnv', [], .none⟩], m⟩ endOut) := by
    intro t v hty hnone hle hvr hact
    have ⟨hrel', hle'⟩ := bind_ir_res_step hty henv henvLe hvr hle.val
    obtain ⟨n1, hn1, hnext⟩ := irEndsInitN_step_next hEnds (fun ch => by rw [hact ch]; rfl)
    exact ⟨hnone, _, hrel', hle', by subst hn1; simpa [Ir.Frame.after] using hnext⟩
  rcases Leaf.ArithStep.arithStep_op hk with ⟨aop, hop, hargs⟩ | ⟨top, hop, hargs⟩ | ⟨hop, hargs⟩
  · obtain ⟨t, s, bw, hty, hkey, _, _, hgood, hle⟩ := Leaf.ArithStep.arithArgs_sound hargs (hget 0) (hget 1)
    refine ⟨hle, ?_⟩
    rw [hty] at hty_sc
    have hp_ir := param_false_of_irTy_list (T := M.tab.types) (Or.inr (Or.inl ⟨aop, rfl⟩)) (key_opaque_false_of_scalar hty_sc) htys_opq
    have hact : ∀ ch : Ir.Choice, Ir.step W.toFixed M ch ⟨[⟨f, blk, pos, irEnv, [], .none⟩], m⟩ =
        Ir.stepAct M ch ⟨f, blk, pos, irEnv, [], .none⟩ [] m inst
          (match aop.run (Ir.IT.mk s bw.bits) ((inst.args.map (Ir.opnd W.toFixed M.tab irEnv)).getD 0 (.int 0)).toInt
              ((inst.args.map (Ir.opnd W.toFixed M.tab irEnv)).getD 1 (.int 0)).toInt with
            | .ok z => .val (some (.int z)) m
            | .trap k => .trap k) := by
      intro ch
      rw [step_inst_eq hbM hdrop hns, hop, hty]
      dsimp only [Ir.act]
      rw [ite_eq_right (by intro hp; simp only [Option.getD_some] at hp; exact absurd (hp_ir.symm.trans hp) Bool.false_ne_true)]
      simp only [Option.getD_some, hkey, Ir.Key.it]
      cases aop.run (Ir.IT.mk s bw.bits) ((inst.args.map (Ir.opnd W.toFixed M.tab irEnv)).getD 0 (.int 0)).toInt
        ((inst.args.map (Ir.opnd W.toFixed M.tab irEnv)).getD 1 (.int 0)).toInt <;> rfl
    cases hres : aop.run (Ir.IT.mk s bw.bits) ((inst.args.map (Ir.opnd W.toFixed M.tab irEnv)).getD 0 (.int 0)).toInt
        ((inst.args.map (Ir.opnd W.toFixed M.tab irEnv)).getD 1 (.int 0)).toInt with
    | trap k =>
      rw [hres] at hgood
      exact Or.inl ⟨k, hgood, irEndsInitN_step_fin hEnds (fun ch => by rw [hact ch, hres]; rfl)⟩
    | ok z =>
      rw [hres] at hgood
      obtain ⟨hnone, hv, hfit⟩ := hgood
      refine Or.inr (hval t (.int z) hty hnone hle ?_ (fun ch => by rw [hact ch, hres]))
      unfold ValRep; rw [hkey]; exact ⟨hfit, hv⟩
  · obtain ⟨t, hty, hnone, hle, hvr⟩ := Leaf.ArithStep.totalArgs_sound hargs (hget 0) (hget 1)
    refine ⟨hle, Or.inr (hval t _ hty hnone hle hvr ?_)⟩
    intro ch
    rw [hty] at hty_sc
    have hp_ir := param_false_of_irTy_list (T := M.tab.types) (Or.inl ⟨top, rfl⟩) (key_opaque_false_of_scalar hty_sc) htys_opq
    rw [step_inst_eq hbM hdrop hns, hop, hty]
    dsimp only [Ir.act]
    rw [ite_eq_right (by intro hp; simp only [Option.getD_some] at hp; exact absurd (hp_ir.symm.trans hp) Bool.false_ne_true)]
    rfl
  · obtain ⟨t, hty, hnone, hle, hvr⟩ := Leaf.ArithStep.castArgs_sound hargs (hget 0)
    refine ⟨hle, Or.inr (hval t _ hty hnone hle hvr ?_)⟩
    intro ch
    rw [hty] at hty_sc
    have hp_ir := param_false_sat (T := M.tab.types) (key_opaque_false_of_scalar hty_sc) htys_opq
    rw [step_inst_eq hbM hdrop hns, hop, hty]
    dsimp only [Ir.act]
    rw [ite_eq_right (by intro hp; simp only [Option.getD_some] at hp; exact absurd (hp_ir.symm.trans hp) Bool.false_ne_true)]
    rfl

private theorem two_step {α : Type} {P : List α → Prop} (nil : P [])
    (cons : ∀ a l, P l → (∀ g r, l = g :: r → P r) → P (a :: l)) (l : List α) : P l := by
  have h : P l ∧ ∀ g r, l = g :: r → P r := by
    induction l with
    | nil => exact ⟨nil, fun _ _ h => nomatch h⟩
    | cons a l ih => exact ⟨cons a l ih.1 ih.2, fun _ _ h => by cases h; exact ih.1⟩
  exact h.1

private theorem wide_none {x86 : Bool} {T : Ir.Types} {ty : Option Ir.Ty} {tys : List (Option Ir.Ty)} {a b : Option IrSymArg} :
    arithStep x86 T (.total .mulWide) ty tys a b = none := by
  show totalArgs x86 T .mulWide ty tys a b = none
  unfold totalArgs
  split
  · split
    · split <;> rfl
    · split
      · split
        · split <;> rfl
        · rfl
      · rfl
    · rfl
  · split
    · split <;> rfl
    · split
      · rename_i h; cases h.1
      · rfl
    · rfl
  · rfl

private theorem halfOf_spec {T : Ir.Types} {i g : Ir.Inst} {s : Bool} {bw : Ir.IntW} {hi : Bool} {r : Ir.Ty}
    (h : halfOf T i g = some (s, bw, hi, r)) : ∃ p kh kl w k u, i.ty = some p ∧ g.ty = some r ∧ g.op = .get ∧ g.args = [.val w, .int k u] ∧
      T.key p = .tuple [kh, kl] ∧ T.key r = .int s bw ∧ i.res = some w ∧ plainInt T u = true ∧ (k = 0 ∨ k = 1) ∧ (bw.bits = 32 ∨ bw.bits = 64) ∧
      (T.key ((i.tys.getD 0 none).getD 0)).it.bits = bw.bits ∧ (T.key kh).it = Ir.IT.mk s bw.bits ∧ (T.key kl).it = Ir.IT.mk s bw.bits ∧
      hi = decide (k = 0) := by
  unfold halfOf at h
  split at h
  case h_2 => cases h
  rename_i e1 e2 e3 e4
  split at h
  case h_2 => cases h
  rename_i e5 e6
  split at h
  case isFalse => cases h
  rename_i c
  cases h
  exact ⟨_, _, _, _, _, _, e1, e2, e3, e4, e5, e6, c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1, c.2.2.2.2.2.2, rfl⟩

private theorem plainInt_opnd {F : Ir.Fixed} {B : Ir.Tables} {e : Ir.Env} {k : Int} {u : Option Ir.Ty} (h : plainInt B.types u = true) :
    Ir.opnd F B e (.int k u) = .int k := by
  cases u with
  | none => rfl
  | some t =>
    unfold plainInt at h
    show (B.types.key t).val k = .int k
    dsimp only at h
    split at h
    · rename_i hk; rw [hk]; rfl
    · cases h

private theorem int_of {T : Ir.Types} {r : Ir.Ty} {s : Bool} {bw : Ir.IntW} (hk : T.key r = .int s bw) {v : Ir.Val} {w : BitVec 64}
    (h : ValRep T r v w) : (Ir.IT.mk s bw.bits).fits v.toInt = true ∧ w = BitVec.ofInt 64 v.toInt := by
  unfold ValRep at h
  rw [hk] at h
  cases v with
  | int z => exact h
  | _ => exact h.elim

private theorem runIrInsts_sound_wide {W : Ir.World} {M : Ir.Module} {f : Ir.FnId} {blk : Ir.Bid} {blocks : Array Ir.Block} {b : Ir.Block}
    {nonNegVars : List Nat} {endOut : Ir.End → Prop} {inst : Ir.Inst} {rest : List Ir.Inst} {pos : Nat} {irEnv : Ir.Env} {m : Ir.Mem}
    {symEnv : List (Ir.Vid × Ir.Ty × SymExpr)} {ρ : SymEnv} {path : SymCond} {writes : List SymWrite} {reads : List SymRead} {memId : Nat}
    {n : RunLen} {outs : List IrSymOutcome}
    (hbM : M.block? f blk = some b) (hdrop : b.insts.toList.drop pos = inst :: rest) (hop : inst.op = .total .mulWide)
    (htys_opq : ∀ u ∈ inst.tys, match u with | some t => (M.tab.types.key t).opaque = false | none => True)
    (hrun : runIrInsts M f blk blocks nonNegVars (inst :: rest) pos symEnv path writes reads memId = .ok outs)
    (henv : IrEnvFindRel M.tab.types ρ irEnv symEnv) (henvLe : IrEnvMemLe memId symEnv)
    (hEnds : IrEndsInitN W M n ⟨[⟨f, blk, pos, irEnv, [], .none⟩], m⟩ endOut) :
    ∃ g rest2 irEnv' symEnv', rest = g :: rest2 ∧ b.insts.toList.drop (pos + 2) = rest2 ∧
      runIrInsts M f blk blocks nonNegVars rest2 (pos + 2) symEnv' path writes reads memId = .ok outs ∧
      IrEnvFindRel M.tab.types ρ irEnv' symEnv' ∧ IrEnvMemLe memId symEnv' ∧
      IrEndsInitN W M n.pred.pred ⟨[⟨f, blk, pos + 2, irEnv', [], .none⟩], m⟩ endOut := by
  unfold runIrInsts at hrun
  dsimp only at hrun
  rw [hop, wide_none] at hrun
  dsimp only at hrun
  cases rest with
  | nil => cases hrun
  | cons g rest2 =>
  dsimp only at hrun
  split at hrun
  case h_2 => cases hrun
  rename_i s bw hi r a b_ hhalf ha hb_
  split at hrun
  · cases hrun
  rename_i hchk
  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false, Bool.not_eq_true] at hchk
  obtain ⟨⟨hma, hmb⟩, hfree⟩ := hchk
  obtain ⟨p, kh, kl, w, k, u, hpty, hrty, hgop, hgargs, hkp, hkr, hres, hu, hk01, hbits, hargb, hkh, hkl, hhi⟩ := halfOf_spec hhalf
  have hget : ∀ (i : Nat) (x : IrSymArg),
      (match inst.args[i]? with | some o => irOpndSym M symEnv o | none => none) = some x →
      IrArgRel M.tab.types ρ x ((inst.args.map (Ir.opnd W.toFixed M.tab irEnv)).getD i (.int 0)) ∧ exprMemLe memId x.expr := by
    intro i x hx
    cases h0 : inst.args[i]? with
    | none => rw [h0] at hx; cases hx
    | some o0 =>
      rw [h0] at hx
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, h0]
      exact ⟨irOpndSym_sound_find (F := W.toFixed) henv hx, irOpndSym_memLe henvLe hx⟩
  obtain ⟨ha1, haLe⟩ := hget 0 a ha
  obtain ⟨hb1, hbLe⟩ := hget 1 b_ hb_
  obtain ⟨hax, hae⟩ := int_of hkr (argMatchesTy_sound ha1 hma)
  obtain ⟨hbx, hbe⟩ := int_of hkr (argMatchesTy_sound hb1 hmb)
  generalize hA : (inst.args.map (Ir.opnd W.toFixed M.tab irEnv)).getD 0 (.int 0) = A at hax hae
  generalize hB : (inst.args.map (Ir.opnd W.toFixed M.tab irEnv)).getD 1 (.int 0) = B at hbx hbe
  have hw := Leaf.ArithCast.wideOf_eval (ρ := ρ) hbits hae hbe hax hbx
  have hwLe := Leaf.ArithCast.wideOf_le (n := bw.bits) (s := s) haLe hbLe
  have htopq : (M.tab.types.key p).opaque = false := by rw [hkp]; rfl
  have hp_ir := param_false_of_irTy_list (T := M.tab.types) (Or.inl ⟨.mulWide, rfl⟩) htopq htys_opq
  let zh := (Ir.IT.mk s bw.bits).wrap (A.toInt * B.toInt / 2 ^ bw.bits)
  let zl := (Ir.IT.mk s bw.bits).wrap (A.toInt * B.toInt)
  have hns : inst.op ≠ .slot := by rw [hop]; intro h; cases h
  obtain ⟨n1, hn1, hnext⟩ := irEndsInitN_step_next (s1 := ⟨[⟨f, blk, pos + 1, irEnv.insert w (.agg [.int zh, .int zl]), [], .none⟩], m⟩) hEnds
    (fun ch => by
      rw [step_inst_eq hbM hdrop hns, hop, hpty]
      dsimp only [Ir.act]
      rw [ite_eq_right (by intro hp; simp only [Option.getD_some] at hp; exact absurd (hp_ir.symm.trans hp) Bool.false_ne_true)]
      rw [hA, hB]
      simp only [Option.getD_some, Ir.Total.run, hkp, hargb, hkh, hkl, Ir.stepAct, Ir.Frame.after, hres, Ir.Env.set]
      rfl)
  subst hn1
  have hdrop' : b.insts.toList.drop (pos + 1) = g :: rest2 := by
    have h1 : (b.insts.toList.drop pos).drop 1 = b.insts.toList.drop (pos + 1) := by rw [List.drop_drop, Nat.add_comm]
    rw [← h1, hdrop]; rfl
  have hdrop2 : b.insts.toList.drop (pos + 2) = rest2 := by
    have h1 : (b.insts.toList.drop pos).drop 2 = b.insts.toList.drop (pos + 2) := by rw [List.drop_drop, Nat.add_comm]
    rw [← h1, hdrop]; rfl
  have hgs : g.op ≠ .slot := by rw [hgop]; intro h; cases h
  have hv : Ir.opnd W.toFixed M.tab (irEnv.insert w (.agg [.int zh, .int zl])) (.val w) = .agg [.int zh, .int zl] := by
    unfold Ir.opnd Ir.Env.val
    simp
  obtain ⟨n2, hn2, hnext2⟩ := irEndsInitN_step_next
    (s1 := ⟨[⟨f, blk, pos + 2, Ir.Env.set (irEnv.insert w (.agg [.int zh, .int zl])) g.res (some (.int (if hi then zh else zl))), [], .none⟩], m⟩) hnext
    (fun ch => by
      rw [step_inst_eq hbM hdrop' hgs, hgop, hgargs, List.map_cons, List.map_cons, List.map_nil, hv, plainInt_opnd hu, hhi]
      rcases hk01 with rfl | rfl <;> rfl)
  subst hn2
  have henv2 : IrEnvFindRel M.tab.types ρ (irEnv.insert w (.agg [.int zh, .int zl])) symEnv := by
    intro vid q hq
    obtain ⟨v, h1, h2⟩ := henv vid q hq
    refine ⟨v, ?_, h2⟩
    have hne : w ≠ vid := by
      intro e
      have h3 := List.any_eq_false.mp hfree q (List.mem_of_find?_eq_some hq)
      have h4 : q.1 = vid := eq_of_beq (by simpa using List.find?_some hq)
      rw [hres, h4, e] at h3
      exact h3 (by simp)
    rw [Std.TreeMap.getElem?_insert, ite_eq_right (by simpa using hne)]
    exact h1
  have hvr : ValRep M.tab.types r (.int (if hi then zh else zl))
      (evalSymExpr ρ (if hi then (Leaf.Arith.wideOf s bw.bits a.expr b_.expr).1 else (Leaf.Arith.wideOf s bw.bits a.expr b_.expr).2)) := by
    have hpos : 0 < bw.bits := by omega
    unfold ValRep
    rw [hkr]
    cases hi with
    | true => exact ⟨int_wrap_fits _ hpos _, hw.1⟩
    | false => exact ⟨int_wrap_fits _ hpos _, hw.2⟩
  have hLe : exprMemLe memId (if hi then (Leaf.Arith.wideOf s bw.bits a.expr b_.expr).1 else (Leaf.Arith.wideOf s bw.bits a.expr b_.expr).2) := by
    cases hi with
    | true => exact hwLe.1
    | false => exact hwLe.2
  obtain ⟨hrel', hle'⟩ := bind_ir_res_step hrty henv2 henvLe hvr hLe
  exact ⟨g, rest2, _, _, rfl, hdrop2, hrun, hrel', hle', hnext2⟩

theorem runIrInsts_sound {W : Ir.World} {M : Ir.Module} {f : Ir.FnId} {blk : Ir.Bid}
    {blocks : Array Ir.Block} {L : Layout} {c : Code} {aTpl : A64.State}
    {b : Ir.Block} {nonNegVars : List Nat} {endOut : Ir.End → Prop}
    (hLOk : L.CodeOk c)
    (hbo : ∀ (bi : Nat) (b' : Ir.Block), blocks[bi]? = some b' →
      (b'.params.map Prod.fst).Nodup ∧
      (∀ p ∈ b'.params, isScalarTy M.tab.types p.2 = true) ∧
      (∀ inst ∈ b'.insts.toList,
        inst.op ≠ .slot ∧
        (inst.op ≠ .total .mulWide → match inst.ty with | some t => isScalarTy M.tab.types t = true | none => True) ∧
        (∀ u ∈ inst.tys, match u with | some t => (M.tab.types.key t).opaque = false | none => True)))
    (hblocks_eq : ∀ bi, blocks[bi]? = M.block? f bi)
    (hb : blocks[blk]? = some b)
    (hnotWrong : ∀ w, ¬ endOut (.wrong w)) (hhv : homeOf M = L.homeVar) :
    ∀ (insts : List Ir.Inst) (pos : Nat) (irEnv : Ir.Env) (m : Ir.Mem)
      (symEnv : List (Ir.Vid × Ir.Ty × SymExpr)) (ρ : SymEnv)
      (path : SymCond) (writes : List SymWrite) (reads : List SymRead) (memId : Nat) (n : RunLen)
      (outs : List IrSymOutcome),
      b.insts.toList.drop pos = insts →
      runIrInsts M f blk blocks nonNegVars insts pos symEnv path writes reads memId = .ok outs →
      IrEnvFindRel M.tab.types ρ irEnv symEnv →
      IrEnvMemLe memId symEnv →
      NonNegVarsOk ρ nonNegVars →
      evalSymCond ρ path = true →
      condMemLe memId path →
      IrWritesOk memId writes →
      IrReadsOk memId reads →
      MemIrStepOk L ρ writes reads →
      IrWritesCodeDisj c ρ writes →
      IrReadsFrameDisj L ρ reads →
      m.Ok → DisjointMem L m → CodeMatchesText c m →
      MemAgree m { aTpl with mem := ρ.memAt memId } →
      IrEndsInitN W M n ⟨[⟨f, blk, pos, irEnv, [], .none⟩], m⟩ endOut →
      ∃ io ∈ outs, IrSymRunRes W M f L c aTpl ρ memId n endOut io := by
  intro insts
  induction insts using two_step with
  | nil =>
    intro pos irEnv m symEnv ρ path writes reads memId n outs hdrop hrun henv henvLe _ hpath hpathLe hwOk hrOk hstep hcd hrd hmOk hdisj hcmt hagree hEnds
    exact runIrInsts_sound_term hbo hblocks_eq hb hdrop hrun henv henvLe hpath hpathLe hwOk hrOk hstep hcd hrd hmOk hdisj hcmt hagree hEnds
  | cons inst rest ih ih2 =>
    intro pos irEnv m symEnv ρ path writes reads memId n outs hdrop hrun henv henvLe hnnOk hpath hpathLe hwOk hrOk hstep hcd hrd hmOk hdisj hcmt hagree hEnds
    have hbM : M.block? f blk = some b := by rw [← hblocks_eq]; exact hb
    have hinst_mem : inst ∈ b.insts.toList := by
      have : inst ∈ b.insts.toList.drop pos := by rw [hdrop]; simp
      exact List.mem_of_mem_drop this
    have ⟨hns, hty_sc, htys_opq⟩ := (hbo blk b hb).2.2 inst hinst_mem
    by_cases hmw : inst.op = .total .mulWide
    · obtain ⟨g, rest2, irEnv', symEnv', hr, hdrop2, hrun2, hrel', hle', hEnds'⟩ :=
        runIrInsts_sound_wide hbM hdrop hmw htys_opq hrun henv henvLe hEnds
      obtain ⟨io, hio, hres⟩ := ih2 g rest2 hr (pos + 2) irEnv' m symEnv' ρ path writes reads memId n.pred.pred outs hdrop2 hrun2 hrel' hle' hnnOk
        hpath hpathLe hwOk hrOk hstep hcd hrd hmOk hdisj hcmt hagree hEnds'
      exact ⟨io, hio, IrSymRunRes.mono_mem (Nat.le_refl _) n.pred_le rfl rfl (fun _ _ => rfl)
        (IrSymRunRes.mono_mem (Nat.le_refl _) n.pred.pred_le rfl rfl (fun _ _ => rfl) hres)⟩
    replace hty_sc := hty_sc hmw
    have hdrop' : b.insts.toList.drop (pos + 1) = rest := by
      have h1 : (b.insts.toList.drop pos).drop 1 = b.insts.toList.drop (pos + 1) := by
        rw [List.drop_drop, Nat.add_comm]
      rw [← h1, hdrop]; rfl
    have hih_same : ∀ {irEnv' symEnv' path'},
        runIrInsts M f blk blocks nonNegVars rest (pos + 1) symEnv' path' writes reads memId = .ok outs →
        IrEnvFindRel M.tab.types ρ irEnv' symEnv' → IrEnvMemLe memId symEnv' →
        evalSymCond ρ path' = true → condMemLe memId path' →
        IrEndsInitN W M n.pred ⟨[⟨f, blk, pos + 1, irEnv', [], .none⟩], m⟩ endOut →
        ∃ io ∈ outs, IrSymRunRes W M f L c aTpl ρ memId n endOut io := by
      intro irEnv' symEnv' path' hru hrel hle hp hpl hne
      exact let ⟨io, hio, hres⟩ := ih (pos + 1) irEnv' m symEnv' ρ path' writes reads memId n.pred outs hdrop' hru hrel hle hnnOk hp hpl hwOk hrOk hstep hcd hrd hmOk hdisj hcmt hagree hne; ⟨io, hio, IrSymRunRes.mono_mem (Nat.le_refl _) n.pred_le rfl rfl (fun _ _ => rfl) hres⟩
    have hih_sub : ∀ {irEnv' symEnv' path' okOuts},
        runIrInsts M f blk blocks nonNegVars rest (pos + 1) symEnv' path' writes reads memId = .ok okOuts →
        IrEnvFindRel M.tab.types ρ irEnv' symEnv' → IrEnvMemLe memId symEnv' →
        evalSymCond ρ path' = true → condMemLe memId path' →
        IrEndsInitN W M n.pred ⟨[⟨f, blk, pos + 1, irEnv', [], .none⟩], m⟩ endOut →
        ∃ io ∈ okOuts, IrSymRunRes W M f L c aTpl ρ memId n endOut io := by
      intro irEnv' symEnv' path' okOuts hru hrel hle hp hpl hne
      exact let ⟨io, hio, hres⟩ := ih (pos + 1) irEnv' m symEnv' ρ path' writes reads memId n.pred okOuts hdrop' hru hrel hle hnnOk hp hpl hwOk hrOk hstep hcd hrd hmOk hdisj hcmt hagree hne; ⟨io, hio, IrSymRunRes.mono_mem (Nat.le_refl _) n.pred_le rfl rfl (fun _ _ => rfl) hres⟩
    have hrun0 := hrun
    unfold runIrInsts at hrun
    dsimp only at hrun
    generalize hk : arithStep _ _ _ _ _ _ _ = st at hrun
    cases st with
    | some o =>
      dsimp only at hrun
      obtain ⟨hoLe, hcase⟩ := runIrInsts_sound_arith hbM hdrop hns hty_sc htys_opq hk henv henvLe hEnds
      cases hrest : runIrInsts M f blk blocks nonNegVars rest (pos + 1) _ (trapRest path o.traps) writes reads memId with
      | error e => rw [hrest] at hrun; simp [bind, Except.bind] at hrun
      | ok okOuts =>
        rw [hrest] at hrun; simp only [bind, Except.bind, Except.ok.injEq] at hrun; subst hrun
        rcases hcase with ⟨k, hft, hend⟩ | ⟨hft, irEnv', hrel', hle', hnext⟩
        · obtain ⟨d, hd, hmem⟩ := Leaf.ArithStep.trapOuts_some (writes := writes) (reads := reads) (site := inst.site) o.traps path hpath hft
          exact ⟨_, List.mem_append_left _ hmem, .trap ρ k inst.site m rfl rfl (fun _ _ => rfl)
            hd rfl hend hstep (fun w hw => (hwOk.2 w hw).1) hcd hrd (by rw [hwOk.symWriteIr_eq]) hmOk hdisj hcmt (by rwa [hwOk.1])⟩
        · have ⟨hp', hpl'⟩ := Leaf.ArithStep.trapRest_none o.traps path hpath hpathLe hft hoLe.traps
          obtain ⟨io, hio, hres⟩ := hih_sub hrest hrel' hle' hp' hpl' hnext
          exact ⟨io, List.mem_append_right _ hio, hres⟩
    | none =>
    dsimp only at hrun
    cases hop : inst.op with
    | total top =>
      cases top with
      | addWrap =>
        rw [hop] at hrun; dsimp only at hrun; rw [← hop] at hrun
        exact run_total_bin_arith_case (Or.inl rfl) (Or.inl ⟨rfl, rfl⟩) hop hbM hdrop hns hty_sc htys_opq hrun henv henvLe hEnds
          (fun hru hrel hle hne => hih_same hru hrel hle hpath hpathLe hne)
      | subWrap =>
        rw [hop] at hrun; dsimp only at hrun; rw [← hop] at hrun
        exact run_total_bin_arith_case (Or.inr (Or.inl rfl)) (Or.inr (Or.inl ⟨rfl, rfl⟩)) hop hbM hdrop hns hty_sc htys_opq hrun henv henvLe hEnds
          (fun hru hrel hle hne => hih_same hru hrel hle hpath hpathLe hne)
      | mulWrap =>
        rw [hop] at hrun; dsimp only at hrun; rw [← hop] at hrun
        exact run_total_bin_arith_case (Or.inr (Or.inr rfl)) (Or.inr (Or.inr ⟨rfl, rfl⟩)) hop hbM hdrop hns hty_sc htys_opq hrun henv henvLe hEnds
          (fun hru hrel hle hne => hih_same hru hrel hle hpath hpathLe hne)
      | and =>
        rw [hop] at hrun; dsimp only at hrun; rw [← hop] at hrun
        exact run_total_bin_bit_case (Or.inl ⟨rfl, rfl⟩) hop hbM hdrop hns hty_sc htys_opq hrun henv henvLe hEnds
          (fun hru hrel hle hne => hih_same hru hrel hle hpath hpathLe hne)
      | or =>
        rw [hop] at hrun; dsimp only at hrun; rw [← hop] at hrun
        exact run_total_bin_bit_case (Or.inr (Or.inl ⟨rfl, rfl⟩)) hop hbM hdrop hns hty_sc htys_opq hrun henv henvLe hEnds
          (fun hru hrel hle hne => hih_same hru hrel hle hpath hpathLe hne)
      | xor =>
        rw [hop] at hrun; dsimp only at hrun; rw [← hop] at hrun
        exact run_total_bin_bit_case (Or.inr (Or.inr ⟨rfl, rfl⟩)) hop hbM hdrop hns hty_sc htys_opq hrun henv henvLe hEnds
          (fun hru hrel hle hne => hih_same hru hrel hle hpath hpathLe hne)
      | not =>
        rw [hop] at hrun; dsimp only at hrun; rw [← hop] at hrun
        exact run_total_un_case (Or.inl rfl) hop hbM hdrop hns hty_sc htys_opq
          (fun hk h3264 hra => by rcases h3264 with rfl | rfl | rfl <;> exact total_not_sound hk (by simp) hra) hrun henv henvLe hEnds
          (fun hru hrel hle hne => hih_same hru hrel hle hpath hpathLe hne)
      | clz =>
        rw [hop] at hrun; dsimp only at hrun; rw [← hop] at hrun
        exact run_total_un_case (Or.inr (Or.inl rfl)) hop hbM hdrop hns hty_sc htys_opq
          (fun hk h3264 hra => by rcases h3264 with rfl | rfl | rfl <;> exact total_clz_sound hk (by simp) hra) hrun henv henvLe hEnds
          (fun hru hrel hle hne => hih_same hru hrel hle hpath hpathLe hne)
      | reverseBits =>
        rw [hop] at hrun; dsimp only at hrun; rw [← hop] at hrun
        exact run_total_un_case (Or.inr (Or.inr rfl)) hop hbM hdrop hns hty_sc htys_opq
          (fun hk h3264 hra => by rcases h3264 with rfl | rfl | rfl <;> exact total_rbit_sound hk (by simp) hra) hrun henv henvLe hEnds
          (fun hru hrel hle hne => hih_same hru hrel hle hpath hpathLe hne)
      | shlWrap =>
        rw [hop] at hrun; dsimp only at hrun; rw [← hop] at hrun
        exact run_total_shift_case (Or.inl rfl) hop hbM hdrop hns hty_sc htys_opq hrun henv henvLe hEnds
          (fun hru hrel hle hne => hih_same hru hrel hle hpath hpathLe hne)
      | shrWrap =>
        rw [hop] at hrun; dsimp only at hrun
        cases hwd : isWd32Or64 (inst.ty.map M.tab.types.key) with
        | false => rw [hwd] at hrun; simp at hrun
        | true =>
          rw [hwd] at hrun; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hrun
          unfold isWd32Or64 at hwd
          cases hty : inst.ty with
          | none => rw [hty] at hrun; cases hrun
          | some ty =>
            rw [hty] at hwd hrun hty_sc; dsimp only [Option.map] at hwd hrun
            obtain ⟨s, bw, hk, h3264⟩ := isWd32Or64_spec hwd
            have htopq := key_opaque_false_of_scalar hty_sc
            cases h0 : inst.args[0]? with
            | none => rw [h0] at hrun; cases hrun
            | some o0 =>
              cases ha : irOpndSym M symEnv o0 with
              | none => rw [h0] at hrun; dsimp only at hrun; rw [ha] at hrun; cases hrun
              | some a =>
                cases h1 : inst.args[1]? with
                | none => rw [h0] at hrun; dsimp only at hrun; rw [ha, h1] at hrun; cases hrun
                | some o1 =>
                  cases hb : irOpndSym M symEnv o1 with
                  | none => rw [h0] at hrun; dsimp only at hrun; rw [ha, h1] at hrun; dsimp only at hrun; rw [hb] at hrun; cases hrun
                  | some b_ =>
                    rw [h0] at hrun; dsimp only at hrun; rw [ha, h1] at hrun; dsimp only at hrun; rw [hb] at hrun; dsimp only at hrun
                    by_cases hm : (!argMatchesTy M.tab.types ty a || !argIsIntOrLit64 M.tab.types b_) = true
                    · rw [if_pos hm] at hrun; cases hrun
                    · rw [if_neg hm] at hrun
                      have ⟨hma, hmb⟩ : argMatchesTy M.tab.types ty a = true ∧ argIsIntOrLit64 M.tab.types b_ = true := by
                        cases h1' : argMatchesTy M.tab.types ty a <;> cases h2' : argIsIntOrLit64 M.tab.types b_ <;> simp_all
                      have hra := argMatchesTy_sound (irOpndSym_sound_find (F := W.toFixed) henv ha) hma
                      have hrb := irOpndSym_sound_find (F := W.toFixed) henv hb
                      obtain ⟨ar, har⟩ := args_get_two h0 h1
                      obtain ⟨n1, hn1, hnext⟩ := irEndsInitN_step_next hEnds (fun ch => by
                        rw [step_inst_eq hbM hdrop hns, hop, hty]; simp only [Ir.stepAct, har, List.map_cons]
                        rw [act_total_bin_exact htopq htys_opq (by simp)])
                      have hvr := (total_shift_sound hk h3264 hra hrb hmb).2
                      simp only [Option.map_some, hk] at hrun
                      have hcanLe : ∀ sop, exprMemLe memId (canonizeIrInt (some (M.tab.types.key ty)) (.bin sop (match bw with | .w32 => .w | _ => .x) a.expr b_.expr)) :=
                        fun sop => canonizeIrInt_memLe _ (exprMemLe_bin _ _ (irOpndSym_memLe henvLe ha) (irOpndSym_memLe henvLe hb))
                      cases s with
                      | false =>
                        rcases h3264 with rfl | rfl | rfl <;> (
                          have ⟨hrel', hle'⟩ := bind_ir_res_step hty henv henvLe hvr (hcanLe .lsr)
                          simp only [hty, hk] at hrel' hle'
                          exact hih_same hrun hrel' hle' hpath hpathLe (by subst hn1; simpa [Ir.Frame.after] using hnext))
                      | true =>
                        rcases h3264 with rfl | rfl | rfl <;> (
                          have ⟨hrel', hle'⟩ := bind_ir_res_step hty henv henvLe hvr (hcanLe .asr)
                          simp only [hty, hk] at hrel' hle'
                          exact hih_same hrun hrel' hle' hpath hpathLe (by subst hn1; simpa [Ir.Frame.after] using hnext))
      | rotr =>
        rw [hop] at hrun; dsimp only at hrun; rw [← hop] at hrun
        exact run_total_shift_case (Or.inr (Or.inr rfl)) hop hbM hdrop hns hty_sc htys_opq hrun henv henvLe hEnds
          (fun hru hrel hle hne => hih_same hru hrel hle hpath hpathLe hne)
      | bswap =>
        rw [hop] at hrun; dsimp only at hrun
        cases hty : inst.ty with
        | none => rw [hty] at hrun; cases hrun
        | some ty =>
          rw [hty] at hrun hty_sc; dsimp only [Option.map] at hrun
          have htopq := key_opaque_false_of_scalar hty_sc
          cases hk : M.tab.types.key ty with
          | int s bw =>
            rw [hk] at hrun
            cases h0 : inst.args[0]? with
            | none => rw [h0] at hrun; cases bw <;> simp at hrun
            | some o0 =>
              cases ha : irOpndSym M symEnv o0 with
              | none => rw [h0] at hrun; dsimp only at hrun; rw [ha] at hrun; cases bw <;> simp at hrun
              | some a =>
                rw [h0] at hrun; dsimp only at hrun; rw [ha] at hrun
                have hbs : ∀ (h3264 : bw = .w32 ∨ bw = .w64 ∨ bw = .size),
                    (if !argMatchesTy M.tab.types ty a then Except.error (Refusal.unsupportedIrOp blk pos (.total .bswap))
                      else runIrInsts M f blk blocks nonNegVars rest (pos + 1)
                        (match inst.res, some ty with
                          | some v, some ty' => (v, ty', simpConst (canonizeIrInt (some (Ir.Key.int s bw))
                              (.un (match bw with | .w32 => .rev32 | _ => .rev64)
                                (match bw with | .w32 => .w | _ => .x) a.expr))) :: symEnv
                          | _, _ => symEnv)
                        path writes reads memId) = .ok outs →
                    ∃ io ∈ outs, IrSymRunRes W M f L c aTpl ρ memId n endOut io := by
                  intro h3264 hru
                  by_cases hm : (!argMatchesTy M.tab.types ty a) = true
                  · rw [if_pos hm] at hru; cases hru
                  · rw [if_neg hm] at hru
                    have hma : argMatchesTy M.tab.types ty a = true := by
                      cases h : argMatchesTy M.tab.types ty a with
                      | true => rfl
                      | false => exfalso; exact hm (by simp [h])
                    have hra := argMatchesTy_sound (irOpndSym_sound_find (F := W.toFixed) henv ha) hma
                    have hvr := total_bswap_sound hk h3264 hra
                    cases har : inst.args with
                    | nil => simp [har] at h0
                    | cons x xs =>
                      simp [har] at h0; subst h0
                      obtain ⟨n1, hn1, hnext⟩ := irEndsInitN_step_next hEnds (fun ch => by
                        rw [step_inst_eq hbM hdrop hns, hop, hty]; simp only [Ir.stepAct, har, List.map_cons]
                        rw [act_total_un_exact htopq htys_opq (by simp)])
                      have hcanLe : exprMemLe memId (canonizeIrInt (some (M.tab.types.key ty))
                          (.un (match bw with | .w32 => .rev32 | _ => .rev64) (match bw with | .w32 => .w | _ => .x) a.expr)) :=
                        canonizeIrInt_memLe (some (M.tab.types.key ty)) (exprMemLe_un _ _ (irOpndSym_memLe henvLe ha))
                      rcases h3264 with rfl | rfl | rfl <;> (
                        have ⟨hrel', hle'⟩ := bind_ir_res_step hty henv henvLe hvr hcanLe
                        simp only [hty, hk] at hrel' hle'
                        exact hih_same hru hrel' hle' hpath hpathLe (by subst hn1; simpa [Ir.Frame.after] using hnext))
                cases bw with
                | w32 => exact hbs (Or.inl rfl) hrun
                | w64 => exact hbs (Or.inr (Or.inl rfl)) hrun
                | size => exact hbs (Or.inr (Or.inr rfl)) hrun
                | _ => simp at hrun
          | _ => rw [hk] at hrun; simp at hrun
      | eq =>
        rw [hop] at hrun; dsimp only at hrun; rw [← hop] at hrun
        exact run_total_cmp_case (by simp) hop hbM hdrop hns hty_sc htys_opq hrun henv henvLe hEnds
          (fun hru hrel hle hne => hih_same hru hrel hle hpath hpathLe hne)
      | ne =>
        rw [hop] at hrun; dsimp only at hrun; rw [← hop] at hrun
        exact run_total_cmp_case (by simp) hop hbM hdrop hns hty_sc htys_opq hrun henv henvLe hEnds
          (fun hru hrel hle hne => hih_same hru hrel hle hpath hpathLe hne)
      | lt =>
        rw [hop] at hrun; dsimp only at hrun; rw [← hop] at hrun
        exact run_total_cmp_case (by simp) hop hbM hdrop hns hty_sc htys_opq hrun henv henvLe hEnds
          (fun hru hrel hle hne => hih_same hru hrel hle hpath hpathLe hne)
      | le =>
        rw [hop] at hrun; dsimp only at hrun; rw [← hop] at hrun
        exact run_total_cmp_case (by simp) hop hbM hdrop hns hty_sc htys_opq hrun henv henvLe hEnds
          (fun hru hrel hle hne => hih_same hru hrel hle hpath hpathLe hne)
      | gt =>
        rw [hop] at hrun; dsimp only at hrun; rw [← hop] at hrun
        exact run_total_cmp_case (by simp) hop hbM hdrop hns hty_sc htys_opq hrun henv henvLe hEnds
          (fun hru hrel hle hne => hih_same hru hrel hle hpath hpathLe hne)
      | ge =>
        rw [hop] at hrun; dsimp only at hrun; rw [← hop] at hrun
        exact run_total_cmp_case (by simp) hop hbM hdrop hns hty_sc htys_opq hrun henv henvLe hEnds
          (fun hru hrel hle hne => hih_same hru hrel hle hpath hpathLe hne)
      | mulWide => exact absurd hop hmw
      | _ => rw [hop] at hrun; cases hrun
    | arith aop =>
      cases aop with
      | add =>
        rw [hop] at hrun; dsimp only at hrun
        cases hwd : isWd32Or64 (inst.ty.map M.tab.types.key) with
        | false => rw [hwd] at hrun; simp at hrun
        | true =>
          rw [hwd] at hrun; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hrun
          unfold isWd32Or64 at hwd
          cases hty : inst.ty with
          | none => rw [hty] at hrun; cases hrun
          | some ty =>
            rw [hty] at hwd hrun hty_sc; dsimp only [Option.map] at hwd hrun
            obtain ⟨s, bw, hk, h3264⟩ := isWd32Or64_spec hwd
            have htopq := key_opaque_false_of_scalar hty_sc
            have hp_ir := param_false_of_irTy_list (T := M.tab.types) (Or.inr (Or.inl ⟨.add, rfl⟩)) htopq htys_opq
            cases h0 : inst.args[0]? with
            | none => rw [h0] at hrun; cases hrun
            | some o0 =>
              cases ha : irOpndSym M symEnv o0 with
              | none => rw [h0] at hrun; dsimp only at hrun; rw [ha] at hrun; cases hrun
              | some a =>
                cases h1 : inst.args[1]? with
                | none => rw [h0] at hrun; dsimp only at hrun; rw [ha] at hrun; rw [h1] at hrun; cases hrun
                | some o1 =>
                  cases hb : irOpndSym M symEnv o1 with
                  | none => rw [h0] at hrun; dsimp only at hrun; rw [ha, h1] at hrun; dsimp only at hrun; rw [hb] at hrun; cases hrun
                  | some b_ =>
                    rw [h0] at hrun; dsimp only at hrun; rw [ha] at hrun; rw [h1] at hrun; dsimp only at hrun; rw [hb] at hrun; dsimp only at hrun
                    split at hrun
                    · cases hrun
                    · rename_i hm
                      have ⟨hma, hmb⟩ : argMatchesTy M.tab.types ty a = true ∧ argMatchesTy M.tab.types ty b_ = true := by
                        cases h1' : argMatchesTy M.tab.types ty a <;> cases h2' : argMatchesTy M.tab.types ty b_ <;> simp_all
                      have hra := argMatchesTy_sound (irOpndSym_sound_find (F := W.toFixed) henv ha) hma
                      have hrb := argMatchesTy_sound (irOpndSym_sound_find (F := W.toFixed) henv hb) hmb
                      have ⟨hov_eq, hfit_vr⟩ := arith_add_ov_iff hk h3264 hra hrb
                      have haLe := irOpndSym_memLe henvLe ha
                      have hbLe := irOpndSym_memLe henvLe hb
                      simp only [Option.map_some, hk] at hrun
                      cases hrest : runIrInsts M f blk blocks nonNegVars rest (pos + 1) _ _ writes reads memId with
                      | error e => rw [hrest] at hrun; simp [bind, Except.bind] at hrun
                      | ok okOuts =>
                        rw [hrest] at hrun; simp only [bind, Except.bind, Except.ok.injEq] at hrun; subst hrun
                        obtain ⟨ar, har⟩ := args_get_two h0 h1
                        by_cases hfit : (Ir.IT.mk s bw.bits).fits ((Ir.opnd W.toFixed M.tab irEnv o0).toInt + (Ir.opnd W.toFixed M.tab irEnv o1).toInt) = true
                        · have hov_f : evalSymCond ρ (if s then SymCond.addOv (match bw with | .w32 => .w | _ => .x) a.expr b_.expr
                              else SymCond.addCarry (match bw with | .w32 => .w | _ => .x) a.expr b_.expr) = false := by
                            rcases h3264 with rfl | rfl | rfl <;> (rw [hov_eq, hfit]; rfl)
                          obtain ⟨n1, hn1, hnext⟩ := irEndsInitN_step_next hEnds (fun ch => by
                            rw [step_inst_eq hbM hdrop hns, hop, hty]
                            dsimp only [Ir.stepAct, Ir.act]
                            rw [if_neg (by intro hp; simp only [Option.getD_some] at hp; exact absurd (hp_ir.symm.trans hp) Bool.false_ne_true)]
                            simp only [Option.getD_some, har, List.map_cons,
                              List.getD_cons_zero, List.getD_cons_succ, Ir.Arith.run, Ir.IT.keep, hk, Ir.Key.it, hfit, ite_true]; rfl)
                          have hok_cond : evalSymCond ρ (normCond (simpAnd path (simpNot
                              (match some (Ir.Key.int s bw) with | some (.int true _) => SymCond.addOv (match bw with | .w32 => .w | _ => .x) a.expr b_.expr | _ => SymCond.addCarry (match bw with | .w32 => .w | _ => .x) a.expr b_.expr)))) = true := by
                            rw [eval_normCond, eval_simpAnd, eval_simpNot, hpath]
                            rcases h3264 with rfl | rfl | rfl <;> cases s <;>
                              (simp only [Bool.false_eq_true, ite_false, ite_true] at hov_f ⊢; rw [hov_f]; rfl)
                          have hok_le : condMemLe memId (normCond (simpAnd path (simpNot
                              (match some (Ir.Key.int s bw) with | some (.int true _) => SymCond.addOv (match bw with | .w32 => .w | _ => .x) a.expr b_.expr | _ => SymCond.addCarry (match bw with | .w32 => .w | _ => .x) a.expr b_.expr)))) := by
                            apply normCond_memLe; apply simpAnd_memLe hpathLe; apply simpNot_memLe
                            cases s
                            · exact condMemLe_addCarry _ haLe hbLe
                            · exact condMemLe_addOv _ haLe hbLe
                          have hvr := hfit_vr hfit
                          have hcanLe : exprMemLe memId (canonizeIrInt (some (M.tab.types.key ty)) (.bin .add (match bw with | .w32 => .w | _ => .x) a.expr b_.expr)) :=
                            canonizeIrInt_memLe _ (exprMemLe_bin _ _ haLe hbLe)
                          rcases h3264 with rfl | rfl | rfl
                          · have ⟨hrel', hle'⟩ := bind_ir_res_step hty henv henvLe hvr hcanLe
                            simp only [hty, hk] at hrel' hle'
                            obtain ⟨io, hio, hres⟩ := hih_sub hrest hrel' hle' hok_cond hok_le (by subst hn1; simpa [Ir.Frame.after] using hnext)
                            exact ⟨io, List.mem_cons_of_mem _ hio, hres⟩
                          · have ⟨hrel', hle'⟩ := bind_ir_res_step hty henv henvLe hvr hcanLe
                            simp only [hty, hk] at hrel' hle'
                            obtain ⟨io, hio, hres⟩ := hih_sub hrest hrel' hle' hok_cond hok_le (by subst hn1; simpa [Ir.Frame.after] using hnext)
                            exact ⟨io, List.mem_cons_of_mem _ hio, hres⟩
                          · have ⟨hrel', hle'⟩ := bind_ir_res_step hty henv henvLe hvr hcanLe
                            simp only [hty, hk] at hrel' hle'
                            obtain ⟨io, hio, hres⟩ := hih_sub hrest hrel' hle' hok_cond hok_le (by subst hn1; simpa [Ir.Frame.after] using hnext)
                            exact ⟨io, List.mem_cons_of_mem _ hio, hres⟩
                        · have hfit_f : (Ir.IT.mk s bw.bits).fits ((Ir.opnd W.toFixed M.tab irEnv o0).toInt + (Ir.opnd W.toFixed M.tab irEnv o1).toInt) = false := by
                            cases h : (Ir.IT.mk s bw.bits).fits _ <;> simp_all
                          have hov_t : evalSymCond ρ (if s then SymCond.addOv (match bw with | .w32 => .w | _ => .x) a.expr b_.expr
                              else SymCond.addCarry (match bw with | .w32 => .w | _ => .x) a.expr b_.expr) = true := by
                            rcases h3264 with rfl | rfl | rfl <;> (rw [hov_eq, hfit_f]; rfl)
                          have heq := irEndsInitN_step_fin hEnds (fun ch => by
                            rw [step_inst_eq hbM hdrop hns, hop, hty]
                            dsimp only [Ir.stepAct, Ir.act]
                            rw [if_neg (by intro hp; simp only [Option.getD_some] at hp; exact absurd (hp_ir.symm.trans hp) Bool.false_ne_true)]
                            simp only [Option.getD_some, har, List.map_cons,
                              List.getD_cons_zero, List.getD_cons_succ, Ir.Arith.run, Ir.IT.keep, hk, Ir.Key.it, hfit_f]; rfl)
                          let awd := match bw with | .w32 => A64.Width.w | _ => A64.Width.x
                          let aov := if s then SymCond.addOv awd a.expr b_.expr else SymCond.addCarry awd a.expr b_.expr
                          have htc : evalSymCond ρ (normCond (simpAnd path aov)) = true := by
                            rw [eval_normCond, eval_simpAnd, hpath, Bool.true_and]
                            rcases h3264 with rfl | rfl | rfl <;> exact hov_t
                          refine ⟨{ cond := normCond (simpAnd path aov), writes := writes, reads := reads, end_ := .trap .overflow inst.site },
                            ?_, .trap ρ .overflow inst.site m rfl rfl (fun _ _ => rfl)
                            htc rfl heq hstep (fun w hw => (hwOk.2 w hw).1) hcd hrd (by rw [hwOk.symWriteIr_eq]) hmOk hdisj hcmt (by rwa [hwOk.1])⟩
                          rcases h3264 with rfl | rfl | rfl <;> cases s <;> exact List.mem_cons_self
      | sub =>
        rw [hop] at hrun; dsimp only at hrun
        cases hwd : isWd32Or64 (inst.ty.map M.tab.types.key) with
        | false => rw [hwd] at hrun; simp at hrun
        | true =>
          rw [hwd] at hrun; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hrun
          unfold isWd32Or64 at hwd
          cases hty : inst.ty with
          | none => rw [hty] at hrun; cases hrun
          | some ty =>
            rw [hty] at hwd hrun hty_sc; dsimp only [Option.map] at hwd hrun
            obtain ⟨s, bw, hk, h3264⟩ := isWd32Or64_spec hwd
            have htopq := key_opaque_false_of_scalar hty_sc
            have hp_ir := param_false_of_irTy_list (T := M.tab.types) (Or.inr (Or.inl ⟨.sub, rfl⟩)) htopq htys_opq
            cases h0 : inst.args[0]? with
            | none => rw [h0] at hrun; cases hrun
            | some o0 =>
              cases ha : irOpndSym M symEnv o0 with
              | none => rw [h0] at hrun; dsimp only at hrun; rw [ha] at hrun; cases hrun
              | some a =>
                cases h1 : inst.args[1]? with
                | none => rw [h0] at hrun; dsimp only at hrun; rw [ha] at hrun; rw [h1] at hrun; cases hrun
                | some o1 =>
                  cases hb : irOpndSym M symEnv o1 with
                  | none => rw [h0] at hrun; dsimp only at hrun; rw [ha, h1] at hrun; dsimp only at hrun; rw [hb] at hrun; cases hrun
                  | some b_ =>
                    rw [h0] at hrun; dsimp only at hrun; rw [ha] at hrun; rw [h1] at hrun; dsimp only at hrun; rw [hb] at hrun; dsimp only at hrun
                    split at hrun
                    · cases hrun
                    · rename_i hm
                      have ⟨hma, hmb⟩ : argMatchesTy M.tab.types ty a = true ∧ argMatchesTy M.tab.types ty b_ = true := by
                        cases h1' : argMatchesTy M.tab.types ty a <;> cases h2' : argMatchesTy M.tab.types ty b_ <;> simp_all
                      have hra := argMatchesTy_sound (irOpndSym_sound_find (F := W.toFixed) henv ha) hma
                      have hrb := argMatchesTy_sound (irOpndSym_sound_find (F := W.toFixed) henv hb) hmb
                      have ⟨hov_eq, hfit_vr⟩ := arith_sub_ov_iff hk h3264 hra hrb
                      have haLe := irOpndSym_memLe henvLe ha
                      have hbLe := irOpndSym_memLe henvLe hb
                      simp only [Option.map_some, hk] at hrun
                      cases hrest : runIrInsts M f blk blocks nonNegVars rest (pos + 1) _ _ writes reads memId with
                      | error e => rw [hrest] at hrun; simp [bind, Except.bind] at hrun
                      | ok okOuts =>
                        rw [hrest] at hrun; simp only [bind, Except.bind, Except.ok.injEq] at hrun; subst hrun
                        obtain ⟨ar, har⟩ := args_get_two h0 h1
                        by_cases hfit : (Ir.IT.mk s bw.bits).fits ((Ir.opnd W.toFixed M.tab irEnv o0).toInt - (Ir.opnd W.toFixed M.tab irEnv o1).toInt) = true
                        · have hov_f : evalSymCond ρ (if s then SymCond.subOv (match bw with | .w32 => .w | _ => .x) a.expr b_.expr
                              else SymCond.not (.subNoBorrow (match bw with | .w32 => .w | _ => .x) a.expr b_.expr)) = false := by
                            rcases h3264 with rfl | rfl | rfl <;> (rw [hov_eq, hfit]; rfl)
                          obtain ⟨n1, hn1, hnext⟩ := irEndsInitN_step_next hEnds (fun ch => by
                            rw [step_inst_eq hbM hdrop hns, hop, hty]
                            dsimp only [Ir.stepAct, Ir.act]
                            rw [if_neg (by intro hp; simp only [Option.getD_some] at hp; exact absurd (hp_ir.symm.trans hp) Bool.false_ne_true)]
                            simp only [Option.getD_some, har, List.map_cons,
                              List.getD_cons_zero, List.getD_cons_succ, Ir.Arith.run, Ir.IT.keep, hk, Ir.Key.it, hfit, ite_true]; rfl)
                          let swd := match bw with | .w32 => A64.Width.w | _ => A64.Width.x
                          let sov := if s then SymCond.subOv swd a.expr b_.expr else SymCond.not (.subNoBorrow swd a.expr b_.expr)
                          have hok_cond : evalSymCond ρ (normCond (simpAnd path (simpNot sov))) = true := by
                            rw [eval_normCond, eval_simpAnd, eval_simpNot, hpath, Bool.true_and]
                            have : evalSymCond ρ sov = false := by
                              rcases h3264 with rfl | rfl | rfl <;> exact hov_f
                            rw [this]; rfl
                          have hok_le : condMemLe memId (normCond (simpAnd path (simpNot sov))) := by
                            apply normCond_memLe; apply simpAnd_memLe hpathLe; apply simpNot_memLe
                            cases s
                            · exact condMemLe_not (condMemLe_subNoBorrow swd haLe hbLe)
                            · exact condMemLe_subOv swd haLe hbLe
                          have hvr := hfit_vr hfit
                          have hcanLe : exprMemLe memId (canonizeIrInt (some (M.tab.types.key ty)) (.bin .sub (match bw with | .w32 => .w | _ => .x) a.expr b_.expr)) :=
                            canonizeIrInt_memLe _ (exprMemLe_bin _ _ haLe hbLe)
                          rcases h3264 with rfl | rfl | rfl
                          · have ⟨hrel', hle'⟩ := bind_ir_res_step hty henv henvLe hvr hcanLe
                            have hrel'' : IrEnvFindRel M.tab.types ρ (irEnv.set inst.res (some ((Ir.Key.int s .w32).val ((Ir.opnd W.toFixed M.tab irEnv o0).toInt - (Ir.opnd W.toFixed M.tab irEnv o1).toInt))))
                                (match inst.res, some ty with | some v, some ty' => (v, ty', simpConst (canonizeIrInt (some (Ir.Key.int s .w32)) (.bin .sub .w a.expr b_.expr))) :: symEnv | _, _ => symEnv) := by
                              rw [hty] at hrel'
                              cases hri : inst.res with
                              | none => rw [hri] at hrel'; exact hrel'
                              | some v =>
                                rw [hri] at hrel'
                                dsimp only at hrel' ⊢
                                rw [show M.tab.types.key ty = _ from hk] at hrel'
                                exact hrel'
                            have hle'' : IrEnvMemLe memId
                                (match inst.res, some ty with | some v, some ty' => (v, ty', simpConst (canonizeIrInt (some (Ir.Key.int s .w32)) (.bin .sub .w a.expr b_.expr))) :: symEnv | _, _ => symEnv) := by
                              rw [hty] at hle'
                              cases hri : inst.res with
                              | none => rw [hri] at hle'; exact hle'
                              | some v =>
                                rw [hri] at hle'
                                dsimp only at hle' ⊢
                                rw [show M.tab.types.key ty = _ from hk] at hle'
                                exact hle'
                            obtain ⟨io, hio, hres⟩ := hih_sub (by cases s <;> exact hrest) hrel'' hle'' hok_cond hok_le (by subst hn1; simpa [Ir.Frame.after] using hnext)
                            exact ⟨io, List.mem_cons_of_mem _ hio, hres⟩
                          · have ⟨hrel', hle'⟩ := bind_ir_res_step hty henv henvLe hvr hcanLe
                            have hrel'' : IrEnvFindRel M.tab.types ρ (irEnv.set inst.res (some ((Ir.Key.int s .w64).val ((Ir.opnd W.toFixed M.tab irEnv o0).toInt - (Ir.opnd W.toFixed M.tab irEnv o1).toInt))))
                                (match inst.res, some ty with | some v, some ty' => (v, ty', simpConst (canonizeIrInt (some (Ir.Key.int s .w64)) (.bin .sub .x a.expr b_.expr))) :: symEnv | _, _ => symEnv) := by
                              rw [hty] at hrel'
                              cases hri : inst.res with
                              | none => rw [hri] at hrel'; exact hrel'
                              | some v =>
                                rw [hri] at hrel'
                                dsimp only at hrel' ⊢
                                rw [show M.tab.types.key ty = _ from hk] at hrel'
                                exact hrel'
                            have hle'' : IrEnvMemLe memId
                                (match inst.res, some ty with | some v, some ty' => (v, ty', simpConst (canonizeIrInt (some (Ir.Key.int s .w64)) (.bin .sub .x a.expr b_.expr))) :: symEnv | _, _ => symEnv) := by
                              rw [hty] at hle'
                              cases hri : inst.res with
                              | none => rw [hri] at hle'; exact hle'
                              | some v =>
                                rw [hri] at hle'
                                dsimp only at hle' ⊢
                                rw [show M.tab.types.key ty = _ from hk] at hle'
                                exact hle'
                            obtain ⟨io, hio, hres⟩ := hih_sub (by cases s <;> exact hrest) hrel'' hle'' hok_cond hok_le (by subst hn1; simpa [Ir.Frame.after] using hnext)
                            exact ⟨io, List.mem_cons_of_mem _ hio, hres⟩
                          · have ⟨hrel', hle'⟩ := bind_ir_res_step hty henv henvLe hvr hcanLe
                            have hrel'' : IrEnvFindRel M.tab.types ρ (irEnv.set inst.res (some ((Ir.Key.int s .size).val ((Ir.opnd W.toFixed M.tab irEnv o0).toInt - (Ir.opnd W.toFixed M.tab irEnv o1).toInt))))
                                (match inst.res, some ty with | some v, some ty' => (v, ty', simpConst (canonizeIrInt (some (Ir.Key.int s .size)) (.bin .sub .x a.expr b_.expr))) :: symEnv | _, _ => symEnv) := by
                              rw [hty] at hrel'
                              cases hri : inst.res with
                              | none => rw [hri] at hrel'; exact hrel'
                              | some v =>
                                rw [hri] at hrel'
                                dsimp only at hrel' ⊢
                                rw [show M.tab.types.key ty = _ from hk] at hrel'
                                exact hrel'
                            have hle'' : IrEnvMemLe memId
                                (match inst.res, some ty with | some v, some ty' => (v, ty', simpConst (canonizeIrInt (some (Ir.Key.int s .size)) (.bin .sub .x a.expr b_.expr))) :: symEnv | _, _ => symEnv) := by
                              rw [hty] at hle'
                              cases hri : inst.res with
                              | none => rw [hri] at hle'; exact hle'
                              | some v =>
                                rw [hri] at hle'
                                dsimp only at hle' ⊢
                                rw [show M.tab.types.key ty = _ from hk] at hle'
                                exact hle'
                            obtain ⟨io, hio, hres⟩ := hih_sub (by cases s <;> exact hrest) hrel'' hle'' hok_cond hok_le (by subst hn1; simpa [Ir.Frame.after] using hnext)
                            exact ⟨io, List.mem_cons_of_mem _ hio, hres⟩
                        · have hfit_f : (Ir.IT.mk s bw.bits).fits ((Ir.opnd W.toFixed M.tab irEnv o0).toInt - (Ir.opnd W.toFixed M.tab irEnv o1).toInt) = false := by
                            cases h : (Ir.IT.mk s bw.bits).fits _ <;> simp_all
                          have hov_t : evalSymCond ρ (if s then SymCond.subOv (match bw with | .w32 => .w | _ => .x) a.expr b_.expr
                              else SymCond.not (.subNoBorrow (match bw with | .w32 => .w | _ => .x) a.expr b_.expr)) = true := by
                            rcases h3264 with rfl | rfl | rfl <;> (rw [hov_eq, hfit_f]; rfl)
                          have heq := irEndsInitN_step_fin hEnds (fun ch => by
                            rw [step_inst_eq hbM hdrop hns, hop, hty]
                            dsimp only [Ir.stepAct, Ir.act]
                            rw [if_neg (by intro hp; simp only [Option.getD_some] at hp; exact absurd (hp_ir.symm.trans hp) Bool.false_ne_true)]
                            simp only [Option.getD_some, har, List.map_cons,
                              List.getD_cons_zero, List.getD_cons_succ, Ir.Arith.run, Ir.IT.keep, hk, Ir.Key.it, hfit_f]; rfl)
                          let swd := match bw with | .w32 => A64.Width.w | _ => A64.Width.x
                          let sov := if s then SymCond.subOv swd a.expr b_.expr else SymCond.not (.subNoBorrow swd a.expr b_.expr)
                          have htc : evalSymCond ρ (normCond (simpAnd path sov)) = true := by
                            rw [eval_normCond, eval_simpAnd, hpath, Bool.true_and]
                            rcases h3264 with rfl | rfl | rfl <;> exact hov_t
                          refine ⟨{ cond := normCond (simpAnd path sov), writes := writes, reads := reads, end_ := .trap .overflow inst.site },
                            ?_, .trap ρ .overflow inst.site m rfl rfl (fun _ _ => rfl)
                            htc rfl heq hstep (fun w hw => (hwOk.2 w hw).1) hcd hrd (by rw [hwOk.symWriteIr_eq]) hmOk hdisj hcmt (by rwa [hwOk.1])⟩
                          rcases h3264 with rfl | rfl | rfl <;> cases s <;> exact List.mem_cons_self
      | div =>
        rw [hop] at hrun; dsimp only at hrun
        cases hwd : isWd32Or64 (inst.ty.map M.tab.types.key) with
        | false => rw [hwd] at hrun; simp at hrun
        | true =>
          rw [hwd] at hrun; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hrun
          unfold isWd32Or64 at hwd
          cases hty : inst.ty with
          | none => rw [hty] at hrun; cases hrun
          | some ty =>
            rw [hty] at hwd hrun hty_sc; dsimp only [Option.map] at hwd hrun
            obtain ⟨s, bw, hk, h3264⟩ := isWd32Or64_spec hwd
            have htopq := key_opaque_false_of_scalar hty_sc
            have hp_ir := param_false_of_irTy_list (T := M.tab.types) (Or.inr (Or.inl ⟨.div, rfl⟩)) htopq htys_opq
            cases h0 : inst.args[0]? with
            | none => rw [h0] at hrun; cases hrun
            | some o0 =>
              cases ha : irOpndSym M symEnv o0 with
              | none => rw [h0] at hrun; dsimp only at hrun; rw [ha] at hrun; cases hrun
              | some a =>
                cases h1 : inst.args[1]? with
                | none => rw [h0] at hrun; dsimp only at hrun; rw [ha] at hrun; rw [h1] at hrun; cases hrun
                | some o1 =>
                  cases hb : irOpndSym M symEnv o1 with
                  | none => rw [h0] at hrun; dsimp only at hrun; rw [ha, h1] at hrun; dsimp only at hrun; rw [hb] at hrun; cases hrun
                  | some b_ =>
                    rw [h0] at hrun; dsimp only at hrun; rw [ha] at hrun; rw [h1] at hrun; dsimp only at hrun; rw [hb] at hrun; dsimp only at hrun
                    split at hrun
                    · cases hrun
                    · rename_i hm
                      have ⟨hma, hmb⟩ : argMatchesTy M.tab.types ty a = true ∧ argMatchesTy M.tab.types ty b_ = true := by
                        cases h1' : argMatchesTy M.tab.types ty a <;> cases h2' : argMatchesTy M.tab.types ty b_ <;> simp_all
                      have hra := argMatchesTy_sound (irOpndSym_sound_find (F := W.toFixed) henv ha) hma
                      have hrb := argMatchesTy_sound (irOpndSym_sound_find (F := W.toFixed) henv hb) hmb
                      have hdiv := arith_div_sound hk h3264 hra hrb
                      have haLe := irOpndSym_memLe henvLe ha
                      have hbLe := irOpndSym_memLe henvLe hb
                      simp only [Option.map_some, hk] at hrun
                      obtain ⟨ar, har⟩ := args_get_two h0 h1
                      cases s with
                      | false =>
                        dsimp only at hrun
                        cases hrest : runIrInsts M f blk blocks nonNegVars rest (pos + 1) _ _ writes reads memId with
                        | error e => rw [hrest] at hrun; simp [bind, Except.bind] at hrun
                        | ok okOuts =>
                          rw [hrest] at hrun; simp only [bind, Except.bind, Except.ok.injEq] at hrun; subst hrun
                          by_cases hbz : (Ir.opnd W.toFixed M.tab irEnv o1).toInt = 0
                          · have heq := irEndsInitN_step_fin hEnds (fun ch => by
                              rw [step_inst_eq hbM hdrop hns, hop, hty]
                              dsimp only [Ir.stepAct, Ir.act]
                              rw [if_neg (by intro hp; simp only [Option.getD_some] at hp; exact absurd (hp_ir.symm.trans hp) Bool.false_ne_true)]
                              simp only [Option.getD_some, har, List.map_cons,
                                List.getD_cons_zero, List.getD_cons_succ, Ir.Arith.run, hk, Ir.Key.it, hbz, ite_true]; rfl)
                            let dzwd := match bw with | .w32 => A64.Width.w | _ => A64.Width.x
                            let dzcond := normCond (simpAnd path (.cmp .eq dzwd b_.expr (.const 0#64)))
                            have hdz : evalSymCond ρ dzcond = true := by
                              rw [show dzcond = normCond (simpAnd path (.cmp .eq dzwd b_.expr (.const 0#64))) from rfl,
                                eval_normCond, eval_simpAnd, hpath, Bool.true_and]
                              rcases h3264 with rfl | rfl | rfl <;> (rw [hdiv.1, decide_eq_true hbz])
                            exact ⟨{ cond := dzcond, writes := writes, reads := reads, end_ := .trap .divByZero inst.site },
                              by rcases h3264 with rfl | rfl | rfl <;> exact List.mem_cons_self,
                              .trap ρ .divByZero inst.site m rfl rfl (fun _ _ => rfl)
                              hdz rfl heq hstep (fun w hw => (hwOk.2 w hw).1) hcd hrd (by rw [hwOk.symWriteIr_eq]) hmOk hdisj hcmt (by rwa [hwOk.1])⟩
                          · have hfit_u : (Ir.IT.mk false bw.bits).fits
                                ((Ir.opnd W.toFixed M.tab irEnv o0).toInt.tdiv (Ir.opnd W.toFixed M.tab irEnv o1).toInt) = true := by
                              obtain ⟨za, hza_eq, hfa, _⟩ := valRep_int_unfold hk hra
                              obtain ⟨zb, hzb_eq, hfb, _⟩ := valRep_int_unfold hk hrb
                              rw [hza_eq, hzb_eq]; rw [hzb_eq] at hbz
                              simp only [Ir.Val.toInt] at hbz ⊢
                              unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi at hfa hfb ⊢
                              simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, ite_false] at hfa hfb ⊢
                              have hpos_b : 0 < zb := by omega
                              have htd : za.tdiv zb = za / zb := Int.tdiv_eq_ediv_of_nonneg hfa.1
                              rw [htd]
                              exact ⟨Int.ediv_nonneg hfa.1 (by omega),
                                Int.le_trans (Int.ediv_le_self zb hfa.1) hfa.2⟩
                            obtain ⟨n1, hn1, hnext⟩ := irEndsInitN_step_next hEnds (fun ch => by
                              rw [step_inst_eq hbM hdrop hns, hop, hty]
                              dsimp only [Ir.stepAct, Ir.act]
                              rw [if_neg (by intro hp; simp only [Option.getD_some] at hp; exact absurd (hp_ir.symm.trans hp) Bool.false_ne_true)]
                              simp only [Option.getD_some, har, List.map_cons,
                                List.getD_cons_zero, List.getD_cons_succ, Ir.Arith.run, Ir.IT.keep, hk, Ir.Key.it, hbz, ite_false, hfit_u, ite_true]; rfl)
                            have hok_c : evalSymCond ρ (normCond (simpAnd path (simpNot (SymCond.cmp SymCmp.eq
                                (match some (Ir.Key.int false bw) with
                                | some (.int _ .w64) | some (.int _ .size) | some (.ref _ _) | some (.ptr _ _) => A64.Width.x
                                | _ => A64.Width.w)
                                b_.expr (.const 0#64))))) = true := by
                              rw [eval_normCond, eval_simpAnd, eval_simpNot, hpath, Bool.true_and]
                              rcases h3264 with rfl | rfl | rfl <;> (rw [hdiv.1, decide_eq_false hbz]; rfl)
                            rcases h3264 with rfl | rfl | rfl
                            · have hok_le := normCond_memLe (simpAnd_memLe hpathLe (simpNot_memLe (condMemLe_cmp SymCmp.eq .w hbLe (exprMemLe_const 0#64))))
                              have hvr' : ValRep M.tab.types ty
                                  ((Ir.Key.int false .w32).val ((Ir.opnd W.toFixed M.tab irEnv o0).toInt.tdiv (Ir.opnd W.toFixed M.tab irEnv o1).toInt))
                                  (evalSymExpr ρ (canonizeIrInt (some (Ir.Key.int false .w32)) (SymExpr.bin SymBin.udiv A64.Width.w a.expr b_.expr))) := by
                                have h := hdiv.2.2 hbz hfit_u
                                simp only [Bool.false_eq_true, ite_false] at h
                                rw [hk] at h; exact h
                              have hcanLe := canonizeIrInt_memLe (some (Ir.Key.int false .w32)) (exprMemLe_bin SymBin.udiv .w haLe hbLe)
                              have ⟨hrel', hle'⟩ := bind_ir_res_step hty henv henvLe hvr' hcanLe
                              rw [hty] at hrel' hle'
                              obtain ⟨io, hio, hres⟩ := hih_sub hrest hrel' hle' hok_c hok_le (by subst hn1; simpa [Ir.Frame.after] using hnext)
                              exact ⟨io, List.mem_cons_of_mem _ hio, hres⟩
                            · have hok_le := normCond_memLe (simpAnd_memLe hpathLe (simpNot_memLe (condMemLe_cmp SymCmp.eq .x hbLe (exprMemLe_const 0#64))))
                              have hvr' : ValRep M.tab.types ty
                                  ((Ir.Key.int false .w64).val ((Ir.opnd W.toFixed M.tab irEnv o0).toInt.tdiv (Ir.opnd W.toFixed M.tab irEnv o1).toInt))
                                  (evalSymExpr ρ (canonizeIrInt (some (Ir.Key.int false .w64)) (SymExpr.bin SymBin.udiv A64.Width.x a.expr b_.expr))) := by
                                have h := hdiv.2.2 hbz hfit_u
                                simp only [Bool.false_eq_true, ite_false] at h
                                rw [hk] at h; exact h
                              have hcanLe := canonizeIrInt_memLe (some (Ir.Key.int false .w64)) (exprMemLe_bin SymBin.udiv .x haLe hbLe)
                              have ⟨hrel', hle'⟩ := bind_ir_res_step hty henv henvLe hvr' hcanLe
                              rw [hty] at hrel' hle'
                              obtain ⟨io, hio, hres⟩ := hih_sub hrest hrel' hle' hok_c hok_le (by subst hn1; simpa [Ir.Frame.after] using hnext)
                              exact ⟨io, List.mem_cons_of_mem _ hio, hres⟩
                            · have hok_le := normCond_memLe (simpAnd_memLe hpathLe (simpNot_memLe (condMemLe_cmp SymCmp.eq .x hbLe (exprMemLe_const 0#64))))
                              have hvr' : ValRep M.tab.types ty
                                  ((Ir.Key.int false .size).val ((Ir.opnd W.toFixed M.tab irEnv o0).toInt.tdiv (Ir.opnd W.toFixed M.tab irEnv o1).toInt))
                                  (evalSymExpr ρ (canonizeIrInt (some (Ir.Key.int false .size)) (SymExpr.bin SymBin.udiv A64.Width.x a.expr b_.expr))) := by
                                have h := hdiv.2.2 hbz hfit_u
                                simp only [Bool.false_eq_true, ite_false] at h
                                rw [hk] at h; exact h
                              have hcanLe := canonizeIrInt_memLe (some (Ir.Key.int false .size)) (exprMemLe_bin SymBin.udiv .x haLe hbLe)
                              have ⟨hrel', hle'⟩ := bind_ir_res_step hty henv henvLe hvr' hcanLe
                              rw [hty] at hrel' hle'
                              obtain ⟨io, hio, hres⟩ := hih_sub hrest hrel' hle' hok_c hok_le (by subst hn1; simpa [Ir.Frame.after] using hnext)
                              exact ⟨io, List.mem_cons_of_mem _ hio, hres⟩
                      | true =>
                        dsimp only at hrun
                        cases hrest : runIrInsts M f blk blocks nonNegVars rest (pos + 1) _ _ writes reads memId with
                        | error e => rw [hrest] at hrun; simp [bind, Except.bind] at hrun
                        | ok okOuts =>
                          rw [hrest] at hrun; simp only [bind, Except.bind, Except.ok.injEq] at hrun; subst hrun
                          by_cases hbz : (Ir.opnd W.toFixed M.tab irEnv o1).toInt = 0
                          · have heq := irEndsInitN_step_fin hEnds (fun ch => by
                              rw [step_inst_eq hbM hdrop hns, hop, hty]
                              dsimp only [Ir.stepAct, Ir.act]
                              rw [if_neg (by intro hp; simp only [Option.getD_some] at hp; exact absurd (hp_ir.symm.trans hp) Bool.false_ne_true)]
                              simp only [Option.getD_some, har, List.map_cons,
                                List.getD_cons_zero, List.getD_cons_succ, Ir.Arith.run, hk, Ir.Key.it, hbz, ite_true]; rfl)
                            let dzwd := match bw with | .w32 => A64.Width.w | _ => A64.Width.x
                            let dzcond := normCond (simpAnd path (.cmp .eq dzwd b_.expr (.const 0#64)))
                            have hdz : evalSymCond ρ dzcond = true := by
                              rw [show dzcond = normCond (simpAnd path (.cmp .eq dzwd b_.expr (.const 0#64))) from rfl,
                                eval_normCond, eval_simpAnd, hpath, Bool.true_and]
                              rcases h3264 with rfl | rfl | rfl <;> (rw [hdiv.1, decide_eq_true hbz])
                            exact ⟨{ cond := dzcond, writes := writes, reads := reads, end_ := .trap .divByZero inst.site },
                              by rcases h3264 with rfl | rfl | rfl <;> exact List.mem_cons_self,
                              .trap ρ .divByZero inst.site m rfl rfl (fun _ _ => rfl)
                              hdz rfl heq hstep (fun w hw => (hwOk.2 w hw).1) hcd hrd (by rw [hwOk.symWriteIr_eq]) hmOk hdisj hcmt (by rwa [hwOk.1])⟩
                          · have hdz_f : evalSymCond ρ (.cmp .eq (match bw with | .w32 => .w | _ => .x) b_.expr (.const 0#64)) = false := by
                              rcases h3264 with rfl | rfl | rfl <;> (rw [hdiv.1, decide_eq_false hbz])
                            by_cases hfit : (Ir.IT.mk true bw.bits).fits
                                ((Ir.opnd W.toFixed M.tab irEnv o0).toInt.tdiv (Ir.opnd W.toFixed M.tab irEnv o1).toInt) = true
                            · obtain ⟨n1, hn1, hnext⟩ := irEndsInitN_step_next hEnds (fun ch => by
                                rw [step_inst_eq hbM hdrop hns, hop, hty]
                                dsimp only [Ir.stepAct, Ir.act]
                                rw [if_neg (by intro hp; simp only [Option.getD_some] at hp; exact absurd (hp_ir.symm.trans hp) Bool.false_ne_true)]
                                simp only [Option.getD_some, har, List.map_cons,
                                  List.getD_cons_zero, List.getD_cons_succ, Ir.Arith.run, Ir.IT.keep, hk, Ir.Key.it, hbz, ite_false, hfit, ite_true]; rfl)
                              have hov_f := (hdiv.2.1 rfl hbz).trans (by rw [hfit])
                              rcases h3264 with rfl | rfl | rfl
                              · have hok_c : evalSymCond ρ (normCond (simpAnd (simpAnd path (simpNot (SymCond.cmp SymCmp.eq .w b_.expr (.const 0#64))))
                                    (simpNot (SymCond.and (SymCond.cmp SymCmp.eq .w a.expr (.const 0x8000_0000#64)) (SymCond.cmp SymCmp.eq .w b_.expr (.const 0xffff_ffff#64)))))) = true := by
                                  rw [eval_normCond, eval_simpAnd, eval_simpAnd, eval_simpNot, eval_simpNot, hpath, hdz_f, hov_f]; rfl
                                have hok_le := normCond_memLe (simpAnd_memLe
                                  (simpAnd_memLe hpathLe (simpNot_memLe (condMemLe_cmp SymCmp.eq .w hbLe (exprMemLe_const 0#64))))
                                  (simpNot_memLe (condMemLe_and (condMemLe_cmp SymCmp.eq .w haLe (exprMemLe_const 0x8000_0000#64)) (condMemLe_cmp SymCmp.eq .w hbLe (exprMemLe_const 0xffff_ffff#64)))))
                                have hvr' : ValRep M.tab.types ty
                                    ((Ir.Key.int true .w32).val ((Ir.opnd W.toFixed M.tab irEnv o0).toInt.tdiv (Ir.opnd W.toFixed M.tab irEnv o1).toInt))
                                    (evalSymExpr ρ (canonizeIrInt (some (Ir.Key.int true .w32)) (SymExpr.bin SymBin.sdiv .w a.expr b_.expr))) := by
                                  have h := hdiv.2.2 hbz hfit
                                  simp only [ite_true] at h
                                  rw [hk] at h; exact h
                                have hcanLe := canonizeIrInt_memLe (some (Ir.Key.int true .w32)) (exprMemLe_bin SymBin.sdiv .w haLe hbLe)
                                have ⟨hrel', hle'⟩ := bind_ir_res_step hty henv henvLe hvr' hcanLe
                                rw [hty] at hrel' hle'
                                obtain ⟨io, hio, hres⟩ := hih_sub hrest hrel' hle' hok_c hok_le (by subst hn1; simpa [Ir.Frame.after] using hnext)
                                exact ⟨io, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hio), hres⟩
                              · have hok_c : evalSymCond ρ (normCond (simpAnd (simpAnd path (simpNot (SymCond.cmp SymCmp.eq .x b_.expr (.const 0#64))))
                                    (simpNot (SymCond.and (SymCond.cmp SymCmp.eq .x a.expr (.const 0x8000_0000_0000_0000#64)) (SymCond.cmp SymCmp.eq .x b_.expr (.const 0xffff_ffff_ffff_ffff#64)))))) = true := by
                                  rw [eval_normCond, eval_simpAnd, eval_simpAnd, eval_simpNot, eval_simpNot, hpath, hdz_f, hov_f]; rfl
                                have hok_le := normCond_memLe (simpAnd_memLe
                                  (simpAnd_memLe hpathLe (simpNot_memLe (condMemLe_cmp SymCmp.eq .x hbLe (exprMemLe_const 0#64))))
                                  (simpNot_memLe (condMemLe_and (condMemLe_cmp SymCmp.eq .x haLe (exprMemLe_const 0x8000_0000_0000_0000#64)) (condMemLe_cmp SymCmp.eq .x hbLe (exprMemLe_const 0xffff_ffff_ffff_ffff#64)))))
                                have hvr' : ValRep M.tab.types ty
                                    ((Ir.Key.int true .w64).val ((Ir.opnd W.toFixed M.tab irEnv o0).toInt.tdiv (Ir.opnd W.toFixed M.tab irEnv o1).toInt))
                                    (evalSymExpr ρ (canonizeIrInt (some (Ir.Key.int true .w64)) (SymExpr.bin SymBin.sdiv .x a.expr b_.expr))) := by
                                  have h := hdiv.2.2 hbz hfit
                                  simp only [ite_true] at h
                                  rw [hk] at h; exact h
                                have hcanLe := canonizeIrInt_memLe (some (Ir.Key.int true .w64)) (exprMemLe_bin SymBin.sdiv .x haLe hbLe)
                                have ⟨hrel', hle'⟩ := bind_ir_res_step hty henv henvLe hvr' hcanLe
                                rw [hty] at hrel' hle'
                                obtain ⟨io, hio, hres⟩ := hih_sub hrest hrel' hle' hok_c hok_le (by subst hn1; simpa [Ir.Frame.after] using hnext)
                                exact ⟨io, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hio), hres⟩
                              · have hok_c : evalSymCond ρ (normCond (simpAnd (simpAnd path (simpNot (SymCond.cmp SymCmp.eq .x b_.expr (.const 0#64))))
                                    (simpNot (SymCond.and (SymCond.cmp SymCmp.eq .x a.expr (.const 0x8000_0000_0000_0000#64)) (SymCond.cmp SymCmp.eq .x b_.expr (.const 0xffff_ffff_ffff_ffff#64)))))) = true := by
                                  rw [eval_normCond, eval_simpAnd, eval_simpAnd, eval_simpNot, eval_simpNot, hpath, hdz_f, hov_f]; rfl
                                have hok_le := normCond_memLe (simpAnd_memLe
                                  (simpAnd_memLe hpathLe (simpNot_memLe (condMemLe_cmp SymCmp.eq .x hbLe (exprMemLe_const 0#64))))
                                  (simpNot_memLe (condMemLe_and (condMemLe_cmp SymCmp.eq .x haLe (exprMemLe_const 0x8000_0000_0000_0000#64)) (condMemLe_cmp SymCmp.eq .x hbLe (exprMemLe_const 0xffff_ffff_ffff_ffff#64)))))
                                have hvr' : ValRep M.tab.types ty
                                    ((Ir.Key.int true .size).val ((Ir.opnd W.toFixed M.tab irEnv o0).toInt.tdiv (Ir.opnd W.toFixed M.tab irEnv o1).toInt))
                                    (evalSymExpr ρ (canonizeIrInt (some (Ir.Key.int true .size)) (SymExpr.bin SymBin.sdiv .x a.expr b_.expr))) := by
                                  have h := hdiv.2.2 hbz hfit
                                  simp only [ite_true] at h
                                  rw [hk] at h; exact h
                                have hcanLe := canonizeIrInt_memLe (some (Ir.Key.int true .size)) (exprMemLe_bin SymBin.sdiv .x haLe hbLe)
                                have ⟨hrel', hle'⟩ := bind_ir_res_step hty henv henvLe hvr' hcanLe
                                rw [hty] at hrel' hle'
                                obtain ⟨io, hio, hres⟩ := hih_sub hrest hrel' hle' hok_c hok_le (by subst hn1; simpa [Ir.Frame.after] using hnext)
                                exact ⟨io, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hio), hres⟩
                            · have hfit_f : (Ir.IT.mk true bw.bits).fits
                                  ((Ir.opnd W.toFixed M.tab irEnv o0).toInt.tdiv (Ir.opnd W.toFixed M.tab irEnv o1).toInt) = false := by
                                cases h : (Ir.IT.mk true bw.bits).fits _ with
                                | false => rfl
                                | true => exact absurd h hfit
                              have hov_t := (hdiv.2.1 rfl hbz).trans (by rw [hfit_f])
                              have heq := irEndsInitN_step_fin hEnds (fun ch => by
                                rw [step_inst_eq hbM hdrop hns, hop, hty]
                                dsimp only [Ir.stepAct, Ir.act]
                                rw [if_neg (by intro hp; simp only [Option.getD_some] at hp; exact absurd (hp_ir.symm.trans hp) Bool.false_ne_true)]
                                simp only [Option.getD_some, har, List.map_cons,
                                  List.getD_cons_zero, List.getD_cons_succ, Ir.Arith.run, Ir.IT.keep, hk, Ir.Key.it, hbz, ite_false, hfit_f]; rfl)
                              let dwd := match bw with | .w32 => A64.Width.w | _ => A64.Width.x
                              let dmin : BitVec 64 := match dwd with | .w => 0x8000_0000#64 | .x => 0x8000_0000_0000_0000#64
                              let dneg1 : BitVec 64 := match dwd with | .w => 0xffff_ffff#64 | .x => 0xffff_ffff_ffff_ffff#64
                              let dzc := SymCond.cmp .eq dwd b_.expr (.const 0#64)
                              let dovc := SymCond.and (SymCond.cmp .eq dwd a.expr (.const dmin)) (SymCond.cmp .eq dwd b_.expr (.const dneg1))
                              have hov_c : evalSymCond ρ (normCond (simpAnd (simpAnd path (simpNot dzc)) dovc)) = true := by
                                rw [eval_normCond, eval_simpAnd, eval_simpAnd, eval_simpNot, hpath, Bool.true_and]
                                have hdz_f' : evalSymCond ρ dzc = false := by
                                  rcases h3264 with rfl | rfl | rfl <;> exact hdz_f
                                have hov_t' : evalSymCond ρ dovc = true := by
                                  rcases h3264 with rfl | rfl | rfl <;> exact hov_t
                                rw [hdz_f', hov_t']; rfl
                              exact ⟨{ cond := normCond (simpAnd (simpAnd path (simpNot dzc)) dovc), writes := writes, reads := reads, end_ := .trap .overflow inst.site },
                                by rcases h3264 with rfl | rfl | rfl <;> exact List.mem_cons_of_mem _ List.mem_cons_self,
                                .trap ρ .overflow inst.site m rfl rfl (fun _ _ => rfl)
                                hov_c rfl heq hstep (fun w hw => (hwOk.2 w hw).1) hcd hrd (by rw [hwOk.symWriteIr_eq]) hmOk hdisj hcmt (by rwa [hwOk.1])⟩
      | neg =>
        simp only [hop] at hrun
        cases hwd : isWd32Or64 (inst.ty.map M.tab.types.key) with
        | false => rw [hwd] at hrun; simp at hrun
        | true =>
          rw [hwd] at hrun; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hrun
          unfold isWd32Or64 at hwd
          cases hty : inst.ty with
          | none => rw [hty] at hrun; cases hrun
          | some ty =>
            rw [hty] at hwd hrun hty_sc; dsimp only [Option.map] at hwd hrun
            obtain ⟨s, bw, hk, h3264⟩ := isWd32Or64_spec hwd
            have htopq := key_opaque_false_of_scalar hty_sc
            have hp_ir := param_false_of_irTy_list (T := M.tab.types) (Or.inr (Or.inl ⟨.neg, rfl⟩)) htopq htys_opq
            cases h0 : inst.args[0]? with
            | none => rw [h0] at hrun; cases hrun
            | some o0 =>
              cases ha : irOpndSym M symEnv o0 with
              | none => rw [h0] at hrun; dsimp only at hrun; rw [ha] at hrun; cases hrun
              | some a =>
                rw [h0] at hrun; dsimp only at hrun; rw [ha] at hrun; dsimp only at hrun
                split at hrun
                · cases hrun
                · rename_i hm
                  have hma : argMatchesTy M.tab.types ty a = true := by
                    cases h : argMatchesTy M.tab.types ty a with
                    | true => rfl
                    | false => exfalso; exact hm (by simp [h])
                  have hra := argMatchesTy_sound (irOpndSym_sound_find (F := W.toFixed) henv ha) hma
                  have ⟨hov_eq, hfit_vr⟩ := arith_neg_sound hk h3264 hra
                  have haLe := irOpndSym_memLe henvLe ha
                  let wd := match bw with | .w32 => A64.Width.w | _ => A64.Width.x
                  let minBv : BitVec 64 := match wd with | .w => 0x8000_0000#64 | .x => 0x8000_0000_0000_0000#64
                  let ov := if s then SymCond.cmp .eq wd a.expr (.const minBv) else SymCond.cmp .ne wd a.expr (.const 0#64)
                  simp only [hk] at hrun
                  cases hrest : runIrInsts M f blk blocks nonNegVars rest (pos + 1) _ _ writes reads memId with
                  | error e => rw [hrest] at hrun; simp [bind, Except.bind] at hrun
                  | ok okOuts =>
                    rw [hrest] at hrun; simp only [bind, Except.bind, Except.ok.injEq] at hrun; subst hrun
                    cases har : inst.args with
                    | nil => simp [har] at h0
                    | cons x xs =>
                      simp [har] at h0; subst h0
                      have hmin_eq : (match wd with | .w => 0x8000_0000#64 | .x => 0x8000_0000_0000_0000#64) = minBv := rfl
                      by_cases hfit : (Ir.IT.mk s bw.bits).fits (-(Ir.opnd W.toFixed M.tab irEnv x).toInt) = true
                      · have hov_f : evalSymCond ρ ov = false := by
                          rcases h3264 with rfl | rfl | rfl <;> (dsimp only [ov, wd, minBv]; rw [hov_eq, hfit]; rfl)
                        obtain ⟨n1, hn1, hnext⟩ := irEndsInitN_step_next hEnds (fun ch => by
                          rw [step_inst_eq hbM hdrop hns, hop, hty]
                          dsimp only [Ir.stepAct, Ir.act]
                          rw [ite_eq_right (by intro hp; simp only [Option.getD_some] at hp; exact absurd (hp_ir.symm.trans hp) Bool.false_ne_true)]
                          simp only [Option.getD_some, har, List.map_cons,
                            List.getD_cons_zero,
                            Ir.Arith.run, Ir.IT.keep, hk, Ir.Key.it, hfit, ite_true]; rfl)
                        have hok_c : evalSymCond ρ (normCond (simpAnd path (simpNot ov))) = true := by
                          rw [eval_normCond, eval_simpAnd, eval_simpNot, hpath, hov_f]; rfl
                        have hok_le : condMemLe memId (normCond (simpAnd path (simpNot ov))) := by
                          apply normCond_memLe; apply simpAnd_memLe hpathLe; apply simpNot_memLe
                          cases s
                          · exact condMemLe_cmp .ne wd haLe (exprMemLe_const 0#64)
                          · exact condMemLe_cmp .eq wd haLe (exprMemLe_const minBv)
                        have hvr' : ValRep M.tab.types ty
                            ((Ir.Key.int s bw).val (-(Ir.opnd W.toFixed M.tab irEnv x).toInt))
                            (evalSymExpr ρ (canonizeIrInt (some (M.tab.types.key ty)) (.un .neg wd a.expr))) := by
                          rcases h3264 with rfl | rfl | rfl <;> exact hfit_vr hfit
                        have hcanLe : exprMemLe memId (canonizeIrInt (some (M.tab.types.key ty)) (.un .neg wd a.expr)) := by
                          rw [hk]; exact canonizeIrInt_memLe (some (Ir.Key.int s bw)) (exprMemLe_un .neg wd haLe)
                        have ⟨hrel', hle'⟩ := bind_ir_res_step hty henv henvLe hvr' hcanLe
                        rw [hty] at hrel' hle'
                        have hrest' : runIrInsts M f blk blocks nonNegVars rest (pos + 1)
                            (match inst.res, some ty with
                              | some v, some ty_1 => (v, ty_1, simpConst (canonizeIrInt (some (M.tab.types.key ty)) (.un .neg wd a.expr))) :: symEnv
                              | _, _ => symEnv)
                            (normCond (simpAnd path (simpNot ov))) writes reads memId = .ok okOuts := by
                          rcases h3264 with rfl | rfl | rfl <;> cases s <;> cases hri : inst.res <;> simpa [ov, wd, minBv, hk, hri] using hrest
                        obtain ⟨io, hio, hres⟩ := hih_sub hrest' hrel' hle' hok_c hok_le (by subst hn1; simpa [Ir.Frame.after] using hnext)
                        exact ⟨io, List.mem_cons_of_mem _ hio, hres⟩
                      · have hfit_f : (Ir.IT.mk s bw.bits).fits (-(Ir.opnd W.toFixed M.tab irEnv x).toInt) = false := by
                          cases h : (Ir.IT.mk s bw.bits).fits (-(Ir.opnd W.toFixed M.tab irEnv x).toInt)
                          · rfl
                          · exact absurd h hfit
                        have hov_t : evalSymCond ρ ov = true := by
                          rcases h3264 with rfl | rfl | rfl <;> (dsimp only [ov, wd, minBv]; rw [hov_eq, hfit_f]; rfl)
                        have heq := irEndsInitN_step_fin hEnds (fun ch => by
                          rw [step_inst_eq hbM hdrop hns, hop, hty]
                          dsimp only [Ir.stepAct, Ir.act]
                          rw [ite_eq_right (by intro hp; simp only [Option.getD_some] at hp; exact absurd (hp_ir.symm.trans hp) Bool.false_ne_true)]
                          simp only [Option.getD_some, har, List.map_cons,
                            List.getD_cons_zero,
                            Ir.Arith.run, Ir.IT.keep, hk, Ir.Key.it, hfit_f]; rfl)
                        have hov_c : evalSymCond ρ (normCond (simpAnd path ov)) = true := by
                          rw [eval_normCond, eval_simpAnd, hpath, hov_t]; rfl
                        refine ⟨{ cond := normCond (simpAnd path ov), writes := writes, reads := reads, end_ := .trap .overflow inst.site },
                          ?_, .trap ρ .overflow inst.site m rfl rfl (fun _ _ => rfl)
                          hov_c rfl heq hstep (fun w hw => (hwOk.2 w hw).1) hcd hrd (by rw [hwOk.symWriteIr_eq]) hmOk hdisj hcmt (by rwa [hwOk.1])⟩
                        rcases h3264 with rfl | rfl | rfl <;> cases s <;> exact List.mem_cons_self
      | _ => simp only [hop] at hrun; cases hrun
    | select =>
      exact runIrInsts_sound_select hbM hdrop hns htys_opq hop hrun0 henv henvLe hpath hpathLe hEnds hih_same
    | cast cop =>
      rw [hop] at hrun; dsimp only at hrun
      have hc_opt : cop = .exact ∨ cop = .wrap := by
        cases cop <;> first | exact Or.inl rfl | exact Or.inr rfl | cases hrun
      cases h0 : inst.args[0]? with
      | none => rw [h0] at hrun; rcases hc_opt with rfl | rfl <;> simp at hrun
      | some o0 =>
        cases ha : irOpndSym M symEnv o0 with
        | none => rw [h0] at hrun; dsimp only at hrun; rw [ha] at hrun; rcases hc_opt with rfl | rfl <;> simp at hrun
        | some a =>
          rw [h0] at hrun; dsimp only at hrun; rw [ha] at hrun
          have hstep_cast : ∀ (ty : Ir.Ty) (e : SymExpr),
              inst.ty = some ty →
              (M.tab.types.key ty).opaque = false →
              ValRep M.tab.types ty (cop.run M.tab.types ty (Ir.opnd W.toFixed M.tab irEnv o0)) (evalSymExpr ρ e) →
              exprMemLe memId e →
              runIrInsts M f blk blocks nonNegVars rest (pos + 1)
                (match inst.res, some ty with | some v, some ty' => (v, ty', simpConst e) :: symEnv | _, _ => symEnv)
                path writes reads memId = .ok outs →
              ∃ io ∈ outs, IrSymRunRes W M f L c aTpl ρ memId n endOut io := by
            intro ty e hty htopq hvr heLe hru
            have hp_ir := param_false_of_irTy_list (T := M.tab.types) (op := .cast cop)
              (by rcases hc_opt with rfl | rfl
                  · exact Or.inr (Or.inr (Or.inl rfl))
                  · exact Or.inr (Or.inr (Or.inr rfl)))
              htopq htys_opq
            cases har : inst.args with
            | nil => simp [har] at h0
            | cons x xs =>
              simp [har] at h0; subst h0
              obtain ⟨n1, hn1, hnext⟩ := irEndsInitN_step_next hEnds (fun ch => by
                rw [step_inst_eq hbM hdrop hns, hop, hty]
                dsimp only [Ir.stepAct, Ir.act]
                rw [ite_eq_right (by intro hp; simp only [Option.getD_some] at hp; exact absurd (hp_ir.symm.trans hp) Bool.false_ne_true)])
              simp only [har, List.map_cons, List.getD_cons_zero, Ir.Frame.after] at hnext
              have ⟨hrel', hle'⟩ := bind_ir_res_step hty henv henvLe hvr heLe
              exact hih_same hru (by simpa [hty] using hrel') (by simpa [hty] using hle') hpath hpathLe (by subst hn1; simpa [Ir.Frame.after] using hnext)
          have hdo : ∀ (ty : Ir.Ty), inst.ty = some ty → isScalarTy M.tab.types ty = true →
              argIsScalarOrLit64 M.tab.types a = true →
              (match some (M.tab.types.key ty) with
                | some (.int true bw) =>
                  runIrInsts M f blk blocks nonNegVars rest (pos + 1)
                    (match inst.res, some ty with | some v, some ty' => (v, ty', simpConst (if bw.bits < 64 then .un (.sext bw.bits) .x a.expr else a.expr)) :: symEnv | _, _ => symEnv)
                    path writes reads memId
                | some (.int false bw) =>
                  runIrInsts M f blk blocks nonNegVars rest (pos + 1)
                    (match inst.res, some ty with | some v, some ty' => (v, ty', simpConst (if bw.bits < 64 then .un (.zext bw.bits) .x a.expr else a.expr)) :: symEnv | _, _ => symEnv)
                    path writes reads memId
                | some .bool =>
                  runIrInsts M f blk blocks nonNegVars rest (pos + 1)
                    (match inst.res, some ty with | some v, some ty' => (v, ty', simpConst (.un (.zext 1) .x a.expr)) :: symEnv | _, _ => symEnv)
                    path writes reads memId
                | some .char =>
                  runIrInsts M f blk blocks nonNegVars rest (pos + 1)
                    (match inst.res, some ty with | some v, some ty' => (v, ty', simpConst (.un (.zext 32) .x a.expr)) :: symEnv | _, _ => symEnv)
                    path writes reads memId
                | some (.ref _ u) | some (.ptr _ u) =>
                  if !M.tab.types.wide u then
                    runIrInsts M f blk blocks nonNegVars rest (pos + 1)
                      (match inst.res, some ty with | some v, some ty' => (v, ty', simpConst a.expr) :: symEnv | _, _ => symEnv)
                      path writes reads memId
                  else .error (.unsupportedIrOp blk pos (.cast cop))
                | _ => .error (.unsupportedIrOp blk pos (.cast cop))) = .ok outs →
              ∃ io ∈ outs, IrSymRunRes W M f L c aTpl ρ memId n endOut io := by
            intro ty hty hsc_t hsc hru
            have htopq := key_opaque_false_of_scalar hsc_t
            have hra := irOpndSym_sound_find (F := W.toFixed) henv ha
            have hcs := cast_exact_wrap_sound (ty := ty) hc_opt hra hsc
            have haLe := irOpndSym_memLe henvLe ha
            cases hk : M.tab.types.key ty with
            | int s bw =>
              rw [hk] at hru hcs
              have hle_i : exprMemLe memId (if bw.bits < 64 then .un (if s then .sext bw.bits else .zext bw.bits) .x a.expr else a.expr) := by
                split <;> first | exact exprMemLe_un _ _ haLe | exact haLe
              cases s with
              | false => exact hstep_cast ty _ hty htopq hcs (by simpa using hle_i) hru
              | true => exact hstep_cast ty _ hty htopq hcs (by simpa using hle_i) hru
            | bool =>
              rw [hk] at hru hcs
              exact hstep_cast ty _ hty htopq hcs (exprMemLe_un (.zext 1) .x haLe) hru
            | char =>
              rw [hk] at hru hcs
              exact hstep_cast ty _ hty htopq hcs (exprMemLe_un (.zext 32) .x haLe) hru
            | ref _ u =>
              rw [hk] at hru hcs
              cases hwu : M.tab.types.wide u with
              | true => simp [hwu] at hru
              | false =>
                simp only [hwu, Bool.not_false, ite_true] at hru
                exact hstep_cast ty _ hty htopq (hcs hwu) haLe hru
            | ptr _ u =>
              rw [hk] at hru hcs
              cases hwu : M.tab.types.wide u with
              | true => simp [hwu] at hru
              | false =>
                simp only [hwu, Bool.not_false, ite_true] at hru
                exact hstep_cast ty _ hty htopq (hcs hwu) haLe hru
            | _ => rw [hk] at hru; simp at hru
          rcases hc_opt with rfl | rfl <;> (
            dsimp only at hrun
            cases hsc_b : argIsScalarOrLit64 M.tab.types a with
            | false => rw [hsc_b] at hrun; cases hrun
            | true =>
              rw [hsc_b] at hrun; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hrun
              cases hty : inst.ty with
              | none => rw [hty] at hrun; simp at hrun
              | some ty =>
                rw [hty] at hrun hty_sc; dsimp only [Option.map] at hrun
                exact hdo ty hty hty_sc hsc_b hrun)
    | checkBounds =>
      exact runIrInsts_sound_checkBounds hbM hdrop hdrop' hns hop hrun0 henv henvLe hnnOk hpath hpathLe
        hwOk hrOk hstep hcd hrd hmOk hdisj hcmt hagree hEnds hnotWrong
        (fun p ie mm se rr pp ws rs mi os => ih p ie mm se rr pp ws rs mi n.pred os)
    | panic k =>
      exact runIrInsts_sound_panic hbM hdrop hns hop hrun0 hpath hwOk hstep hcd hrd hmOk hdisj hcmt hagree hEnds
    | load =>
      exact runIrInsts_sound_load hbM hdrop hdrop' hns hop hrun0 henv henvLe hnnOk hpath hpathLe
        hwOk hrOk hstep hcd hrd hmOk hdisj hcmt hagree hEnds hnotWrong
        (fun p ie mm se rr pp ws rs mi os => ih p ie mm se rr pp ws rs mi n.pred os)
    | store =>
      exact runIrInsts_sound_store hLOk hbM hdrop hdrop' hns hop hrun0 henv henvLe hnnOk hpath hpathLe
        hwOk hrOk hstep hcd hrd hmOk hdisj hcmt hagree hEnds hnotWrong
        (fun p ie mm se rr pp ws rs mi os => ih p ie mm se rr pp ws rs mi n.pred os)
    | addrField i =>
      exact runIrInsts_sound_addrOff (v := 0) (i := i) hbM hdrop hdrop' hns (Or.inl hop) hrun0 henv henvLe hnnOk hpath hpathLe
        hwOk hrOk hstep hcd hrd hmOk hdisj hcmt hagree hEnds
        (fun p ie mm se rr pp ws rs mi os => ih p ie mm se rr pp ws rs mi n.pred os)
    | addrEnumField v i =>
      exact runIrInsts_sound_addrOff (v := v) (i := i) hbM hdrop hdrop' hns (Or.inr hop) hrun0 henv henvLe hnnOk hpath hpathLe
        hwOk hrOk hstep hcd hrd hmOk hdisj hcmt hagree hEnds
        (fun p ie mm se rr pp ws rs mi os => ih p ie mm se rr pp ws rs mi n.pred os)
    | addrElem =>
      exact runIrInsts_sound_addrElem hbM hdrop hdrop' hns hop hrun0 henv henvLe hnnOk hpath hpathLe
        hwOk hrOk hstep hcd hrd hmOk hdisj hcmt hagree hEnds hnotWrong
        (fun p ie mm se rr pp ws rs mi os => ih p ie mm se rr pp ws rs mi n.pred os)
    | threadBlock =>
      exact runIrInsts_sound_thread hbM hdrop hdrop' hns hop hrun0 henv henvLe hnnOk hpath hpathLe
        hwOk hrOk hstep hhv hcd hrd hmOk hdisj hcmt hagree hEnds hnotWrong
        (fun p ie mm se rr pp ws rs mi os => ih p ie mm se rr pp ws rs mi n.pred os)
    | _ => rw [hop] at hrun; cases hrun

end A64Leaf
