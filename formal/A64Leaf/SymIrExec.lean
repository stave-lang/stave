import A64Leaf.SymIrArith
import Ir.Sim

set_option autoImplicit false

namespace A64Leaf

def extendMem (ρ : SymEnv) (memId : Nat) (mNext : BitVec 64 → Option (BitVec 8)) : SymEnv :=
  ⟨ρ.vars, fun k => if k ≤ memId then ρ.memAt k else mNext, ρ.initSp⟩

theorem extendMem_memAt_le (ρ : SymEnv) (memId : Nat) (mNext : BitVec 64 → Option (BitVec 8))
    {k : Nat} (hk : k ≤ memId) : (extendMem ρ memId mNext).memAt k = ρ.memAt k := by
  simp [extendMem, hk]

theorem extendMem_memAt_succ (ρ : SymEnv) (memId : Nat) (mNext : BitVec 64 → Option (BitVec 8)) :
    (extendMem ρ memId mNext).memAt (memId + 1) = mNext := by
  simp [extendMem, show ¬(memId + 1 ≤ memId) by omega]

theorem evalSymExpr_extendMem {ρ : SymEnv} {memId : Nat} {mNext : BitVec 64 → Option (BitVec 8)}
    {e : SymExpr} (h : exprMemLe memId e) :
    evalSymExpr (extendMem ρ memId mNext) e = evalSymExpr ρ e :=
  evalSymExpr_congr_memLe (ρ1 := extendMem ρ memId mNext) (ρ2 := ρ) rfl
    (fun _ hk => extendMem_memAt_le ρ memId mNext hk) h

theorem evalSymCond_extendMem {ρ : SymEnv} {memId : Nat} {mNext : BitVec 64 → Option (BitVec 8)}
    {c : SymCond} (h : condMemLe memId c) :
    evalSymCond (extendMem ρ memId mNext) c = evalSymCond ρ c :=
  evalSymCond_congr_memLe (ρ1 := extendMem ρ memId mNext) (ρ2 := ρ) rfl
    (fun _ hk => extendMem_memAt_le ρ memId mNext hk) h

def IrEnvFindRel (T : Ir.Types) (ρ : SymEnv) (irEnv : Ir.Env)
    (symEnv : List (Ir.Vid × Ir.Ty × SymExpr)) : Prop :=
  ∀ (vid : Ir.Vid) (p : Ir.Vid × Ir.Ty × SymExpr),
    symEnv.find? (fun q => q.1 == vid) = some p →
    ∃ v : Ir.Val, irEnv[vid]? = some v ∧ ValRep T p.2.1 v (evalSymExpr ρ p.2.2)

theorem irEnvFindRel_of_irEnvRel {T : Ir.Types} {ρ : SymEnv} {irEnv : Ir.Env}
    {symEnv : List (Ir.Vid × Ir.Ty × SymExpr)}
    (h : IrEnvRel T ρ irEnv symEnv) : IrEnvFindRel T ρ irEnv symEnv := by
  intro vid p hf
  have hmem := List.mem_of_find?_eq_some hf
  have heq : p.1 = vid := eq_of_beq (by simpa using List.find?_some hf)
  obtain ⟨v, hg, hv⟩ := h p hmem
  exact ⟨v, by rwa [← heq], hv⟩

def IrEnvMemLe (bound : Nat) (env : List (Ir.Vid × Ir.Ty × SymExpr)) : Prop :=
  ∀ p ∈ env, exprMemLe bound p.2.2

theorem IrEnvMemLe.mono {b1 b2 : Nat} (hle : b1 ≤ b2) {env : List (Ir.Vid × Ir.Ty × SymExpr)}
    (h : IrEnvMemLe b1 env) : IrEnvMemLe b2 env :=
  fun p hp => exprMemLe_mono hle (h p hp)

theorem IrEnvMemLe.extendMem {ρ : SymEnv} {T : Ir.Types} {irEnv : Ir.Env}
    {env : List (Ir.Vid × Ir.Ty × SymExpr)} {memId : Nat}
    {mNext : BitVec 64 → Option (BitVec 8)}
    (henv : IrEnvFindRel T ρ irEnv env) (hml : IrEnvMemLe memId env) :
    IrEnvFindRel T (A64Leaf.extendMem ρ memId mNext) irEnv env := by
  intro vid p hf
  obtain ⟨v, hg, hv⟩ := henv vid p hf
  refine ⟨v, hg, ?_⟩
  rw [evalSymExpr_extendMem (hml p (List.mem_of_find?_eq_some hf))]
  exact hv

theorem irEnvFindRel_bind_res {T : Ir.Types} {ρ : SymEnv} {irEnv : Ir.Env}
    {symEnv : List (Ir.Vid × Ir.Ty × SymExpr)} {res : Option Ir.Vid} {ty : Ir.Ty}
    {v : Ir.Val} {e : SymExpr}
    (henv : IrEnvFindRel T ρ irEnv symEnv)
    (hv : ValRep T ty v (evalSymExpr ρ e)) :
    IrEnvFindRel T ρ (irEnv.set res (some v))
      (match res with | some rv => (rv, ty, simpConst e) :: symEnv | none => symEnv) := by
  cases res with
  | none => exact henv
  | some rv =>
    intro vid p hf
    simp only [List.find?_cons] at hf
    by_cases heq : (rv == vid) = true
    · rw [heq] at hf; simp only [Option.some.injEq] at hf; subst hf
      have hvid : rv = vid := eq_of_beq heq
      subst hvid
      refine ⟨v, ?_, ?_⟩
      · simp [Ir.Env.set]
      · rw [eval_simpConst]; exact hv
    · have hf_false : (rv == vid) = false := by cases h : (rv == vid) <;> simp_all
      rw [hf_false] at hf
      have hne : rv ≠ vid := fun he => by subst he; simp at hf_false
      obtain ⟨u, hu, hvu⟩ := henv vid p hf
      refine ⟨u, ?_, hvu⟩
      simp [Ir.Env.set, Std.TreeMap.getElem?_insert, hne, hu]

theorem irEnvMemLe_bind_res {bound : Nat} {symEnv : List (Ir.Vid × Ir.Ty × SymExpr)}
    {res : Option Ir.Vid} {tyOpt : Option Ir.Ty} {e : SymExpr}
    (hml : IrEnvMemLe bound symEnv) (he : exprMemLe bound e) :
    IrEnvMemLe bound (match res, tyOpt with | some rv, some ty => (rv, ty, simpConst e) :: symEnv | _, _ => symEnv) := by
  cases res with
  | none => exact hml
  | some rv =>
    cases tyOpt with
    | none => exact hml
    | some ty =>
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact exprMemLe_simpConst he
      · exact hml p hp'

theorem irOpndSym_sound_find {F : Ir.Fixed} {M : Ir.Module} {ρ : SymEnv} {irEnv : Ir.Env}
    {symEnv : List (Ir.Vid × Ir.Ty × SymExpr)} {o : Ir.Opnd} {arg : IrSymArg}
    (henv : IrEnvFindRel M.tab.types ρ irEnv symEnv)
    (hsym : irOpndSym M symEnv o = some arg) :
    IrArgRel M.tab.types ρ arg (Ir.opnd F M.tab irEnv o) := by
  cases o with
  | val vid =>
    unfold irOpndSym at hsym
    simp only [Option.map_eq_some_iff] at hsym
    obtain ⟨p, hf, hpeq⟩ := hsym
    subst hpeq
    obtain ⟨v, hget, hv⟩ := henv vid p hf
    have hval : Ir.opnd F M.tab irEnv (.val vid) = v := by
      unfold Ir.opnd Ir.Env.val
      simp [Std.TreeMap.getD_eq_getD_getElem?, hget]
    rw [hval]
    exact .typed hv
  | int z tyOpt =>
    cases tyOpt with
    | none =>
      unfold irOpndSym at hsym
      by_cases hb : (decide (-(2 ^ 63 : Int) ≤ z) && decide (z < 2 ^ 64)) = true
      · simp only [hb, ite_true, Option.some.injEq] at hsym; cases hsym
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        exact .lit hb.1 hb.2
      · simp only [hb, Bool.false_eq_true, ite_false] at hsym; cases hsym
    | some ty =>
      unfold irOpndSym at hsym
      cases hk : M.tab.types.key ty with
      | int s bw =>
        simp only [hk] at hsym
        by_cases hfit : (Ir.IT.mk s bw.bits).fits z = true
        · simp only [ite_eq_left hfit, Option.some.injEq] at hsym; cases hsym
          apply IrArgRel.typed; unfold ValRep; rw [hk]
          simp only [Ir.opnd, hk, Ir.Key.val]
          exact ⟨hfit, rfl⟩
        · simp only [ite_eq_right hfit] at hsym; cases hsym
      | bool =>
        simp only [hk] at hsym; cases hsym
        apply IrArgRel.typed; unfold ValRep; rw [hk]
        simp only [Ir.opnd, hk, Ir.Key.val, evalSymExpr]
      | char =>
        simp only [hk] at hsym
        by_cases hb : (decide (0 ≤ z) && decide (z < 2 ^ 32)) = true
        · simp only [ite_eq_left hb, Option.some.injEq] at hsym; cases hsym
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
          apply IrArgRel.typed; unfold ValRep; rw [hk]
          simp only [Ir.opnd, hk, Ir.Key.val]
          exact ⟨hb.1, hb.2, rfl⟩
        · simp only [ite_eq_right hb] at hsym; cases hsym
      | ref _ u =>
        simp only [hk] at hsym
        by_cases hnw : M.tab.types.wide u = true
        · simp [hnw] at hsym
        · simp only [hnw, Bool.not_false, ite_true, Option.some.injEq] at hsym; cases hsym
          apply IrArgRel.typed; unfold ValRep; rw [hk]
          simp only [Ir.opnd, hk, Ir.Key.val]
          exact ⟨by cases h : M.tab.types.wide u <;> simp_all, rfl⟩
      | ptr _ u =>
        simp only [hk] at hsym
        by_cases hnw : M.tab.types.wide u = true
        · simp [hnw] at hsym
        · simp only [hnw, Bool.not_false, ite_true, Option.some.injEq] at hsym; cases hsym
          apply IrArgRel.typed; unfold ValRep; rw [hk]
          simp only [Ir.opnd, hk, Ir.Key.val]
          exact ⟨by cases h : M.tab.types.wide u <;> simp_all, rfl⟩
      | _ => simp only [hk] at hsym; cases hsym
  | _ => cases hsym

theorem goJumpArgs_sound_find {F : Ir.Fixed} {M : Ir.Module} {blk : Ir.Bid} {term : Ir.Term}
    {ρ : SymEnv} {irEnv : Ir.Env} {symEnv : List (Ir.Vid × Ir.Ty × SymExpr)}
    {params : List (Ir.Vid × Ir.Ty)} {args : List Ir.Opnd}
    {out : List (Ir.Vid × Ir.Ty × SymExpr)}
    (henv : IrEnvFindRel M.tab.types ρ irEnv symEnv)
    (hlen : params.length = args.length)
    (hnodup : (params.map (·.1)).Nodup)
    (hgo : goJumpArgs M blk term symEnv (params.zip args) = .ok out) :
    out.map (·.1) = params.map (·.1) ∧
    ∀ p ∈ out, ∃ v : Ir.Val,
      (Ir.bind params (args.map (Ir.opnd F M.tab irEnv)) irEnv)[p.1]? = some v ∧
      ValRep M.tab.types p.2.1 v (evalSymExpr ρ p.2.2) := by
  have hnotin_fold : ∀ (qs : List ((Ir.Vid × Ir.Ty) × Ir.Val)) (m : Ir.Env) (k : Ir.Vid),
      k ∉ qs.map (fun q => q.1.1) →
      (qs.foldl (fun acc q => acc.insert q.1.1 q.2) m)[k]? = m[k]? := by
    intro qs
    induction qs with
    | nil => intro _ _ _; rfl
    | cons q qr ihq =>
      intro m k hnk
      simp only [List.map_cons, List.mem_cons, not_or] at hnk
      rw [List.foldl_cons, ihq _ _ hnk.2, Std.TreeMap.getElem?_insert]
      simp [show q.1.1 ≠ k from Ne.symm hnk.1]
  have hzip_mem : ∀ (l1 : List (Ir.Vid × Ir.Ty)) (l2 : List Ir.Val) (x : Ir.Vid),
      x ∈ (l1.zip l2).map (fun q => q.1.1) → x ∈ l1.map (·.1) := by
    intro l1
    induction l1 with
    | nil => intro _ _ hx; simp at hx
    | cons u us ih1 =>
      intro l2 x hx
      cases l2 with
      | nil => simp at hx
      | cons b bs =>
        simp only [List.zip_cons_cons, List.map_cons, List.mem_cons] at hx ⊢
        rcases hx with rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (ih1 bs x hx')
  have haux : ∀ (ps : List (Ir.Vid × Ir.Ty)) (as : List Ir.Opnd) (e0 : Ir.Env)
      (res : List (Ir.Vid × Ir.Ty × SymExpr)),
      ps.length = as.length →
      (ps.map (·.1)).Nodup →
      goJumpArgs M blk term symEnv (ps.zip as) = .ok res →
      res.map (·.1) = ps.map (·.1) ∧
      ∀ p ∈ res, ∃ v : Ir.Val,
        (Ir.bind ps (as.map (Ir.opnd F M.tab irEnv)) e0)[p.1]? = some v ∧
        ValRep M.tab.types p.2.1 v (evalSymExpr ρ p.2.2) := by
    intro ps
    induction ps with
    | nil =>
      intro as e0 res hlen' _ hgo'
      cases as <;> simp at hlen'
      simp [goJumpArgs] at hgo'; subst hgo'
      exact ⟨rfl, fun _ h => by cases h⟩
    | cons hd tl ih =>
      intro as e0 res hlen' hnd hgo'
      cases as with
      | nil => simp at hlen'
      | cons a0 ar =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen'
        simp only [List.map_cons, List.nodup_cons] at hnd
        simp only [List.zip_cons_cons, goJumpArgs] at hgo'
        cases ho : irOpndSym M symEnv a0 with
        | none => rw [ho] at hgo'; cases hgo'
        | some sarg =>
          rw [ho] at hgo'; dsimp only at hgo'
          by_cases hm : argMatchesTy M.tab.types hd.2 sarg = true
          · rw [show (!argMatchesTy M.tab.types hd.2 sarg) = false by rw [hm]; rfl] at hgo'
            simp only [Bool.false_eq_true, ite_false] at hgo'
            cases ht : goJumpArgs M blk term symEnv (tl.zip ar) with
            | error _ => rw [ht] at hgo'; cases hgo'
            | ok xs =>
              rw [ht] at hgo'; simp only [Except.map, Except.ok.injEq] at hgo'; subst hgo'
              have hv0 := argMatchesTy_sound (irOpndSym_sound_find (F := F) henv ho) hm
              have ⟨hmap, hih⟩ := ih ar (e0.insert hd.1 (Ir.opnd F M.tab irEnv a0)) xs hlen' hnd.2 ht
              refine ⟨by simp [hmap], ?_⟩
              intro p hp
              rcases List.mem_cons.mp hp with rfl | hp'
              · change ∃ v, (Ir.bind tl (ar.map (Ir.opnd F M.tab irEnv)) (e0.insert hd.1 (Ir.opnd F M.tab irEnv a0)))[hd.1]? = some v ∧ _
                unfold Ir.bind
                rw [hnotin_fold (tl.zip (ar.map (Ir.opnd F M.tab irEnv))) _ hd.1 (fun hm' => hnd.1 (hzip_mem _ _ _ hm'))]
                rw [Std.TreeMap.getElem?_insert]
                simp [eval_simpConst, hv0]
              · exact hih p hp'
          · rw [show (!argMatchesTy M.tab.types hd.2 sarg) = true by
              cases h : argMatchesTy M.tab.types hd.2 sarg <;> simp_all] at hgo'
            simp only [ite_true] at hgo'; cases hgo'
  exact haux params args irEnv out hlen hnodup hgo

def IrWritesOk (bound : Nat) (writes : List SymWrite) : Prop :=
  writes.length = bound ∧
  (∀ w ∈ writes, w.space = .irMem ∧ w.id < bound ∧ exprMemLe w.id w.addr ∧ exprMemLe w.id w.val)

def IrReadsOk (bound : Nat) (reads : List SymRead) : Prop :=
  ∀ r ∈ reads, r.memId ≤ bound ∧ exprMemLe r.memId r.addr

def IrWritesCodeDisj (c : Code) (ρ : SymEnv) (writes : List SymWrite) : Prop :=
  ∀ w ∈ writes, ∀ j : Nat, j < w.mw.bytes → ∀ i : Nat, i < c.size →
    c.base + BitVec.ofNat 64 i ≠ evalSymExpr ρ w.addr + BitVec.ofNat 64 j

def IrReadsFrameDisj (L : Layout) (ρ : SymEnv) (reads : List SymRead) : Prop :=
  ∀ r ∈ reads, ∀ j : Nat, j < r.mw.bytes →
    L.frameSpan.contains (evalSymExpr ρ r.addr + BitVec.ofNat 64 j) 1 = false

theorem IrWritesOk.symWriteIr_eq {bound : Nat} {writes : List SymWrite}
    (h : IrWritesOk bound writes) : SymWriteIr writes = writes := by
  unfold SymWriteIr
  exact List.filter_eq_self.mpr (fun w hw => by simp [(h.2 w hw).1])

theorem IrWritesOk.cons {bound : Nat} {writes : List SymWrite} {w : SymWrite}
    (h : IrWritesOk bound writes)
    (hs : w.space = .irMem) (hid : w.id = bound)
    (ha : exprMemLe bound w.addr) (hv : exprMemLe bound w.val) :
    IrWritesOk (bound + 1) (w :: writes) := by
  refine ⟨by simp [h.1], ?_⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact ⟨hs, by omega, by rwa [hid], by rwa [hid]⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h.2 x hx'
    exact ⟨h1, by omega, h3, h4⟩

theorem IrReadsOk.mono {b1 b2 : Nat} (hle : b1 ≤ b2) {reads : List SymRead}
    (h : IrReadsOk b1 reads) : IrReadsOk b2 reads :=
  fun r hr => ⟨Nat.le_trans (h r hr).1 hle, (h r hr).2⟩

theorem IrReadsOk.cons {bound : Nat} {reads : List SymRead} {r : SymRead}
    (h : IrReadsOk bound reads) (hid : r.memId = bound) (ha : exprMemLe bound r.addr) :
    IrReadsOk bound (r :: reads) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact ⟨by omega, by rwa [hid]⟩
  · exact h x hx'

theorem memIrStepOk_extendMem {L : Layout} {ρ : SymEnv} {memId : Nat}
    {mNext : BitVec 64 → Option (BitVec 8)}
    {writes : List SymWrite} {reads : List SymRead}
    (hstep : MemIrStepOk L ρ writes reads)
    (hwOk : IrWritesOk memId writes)
    (hrOk : IrReadsOk memId reads) :
    MemIrStepOk L (extendMem ρ memId mNext) writes reads := by
  have hmem_k : ∀ k, k ≤ memId → (extendMem ρ memId mNext).memAt k = ρ.memAt k :=
    fun _ hk => extendMem_memAt_le ρ memId mNext hk
  have hw_eval : ∀ k (hk : k < writes.length),
      evalSymExpr (extendMem ρ memId mNext) writes[writes.length - 1 - k].addr =
        evalSymExpr ρ writes[writes.length - 1 - k].addr ∧
      evalSymExpr (extendMem ρ memId mNext) writes[writes.length - 1 - k].val =
        evalSymExpr ρ writes[writes.length - 1 - k].val := by
    intro k hk
    have hmem := List.getElem_mem (show writes.length - 1 - k < writes.length by omega)
    have hinfo := hwOk.2 _ hmem
    exact ⟨evalSymExpr_extendMem (exprMemLe_mono (by omega) hinfo.2.2.1),
           evalSymExpr_extendMem (exprMemLe_mono (by omega) hinfo.2.2.2)⟩
  refine ⟨?_, ?_, ?_, ?_, hstep.2.2.2.2⟩
  · intro k hk
    have hkl : k < memId := by rw [← hwOk.1]; exact hk
    have he := hw_eval k hk
    show (extendMem ρ memId mNext).memAt (k + 1) =
      applyMemWrite ((extendMem ρ memId mNext).memAt k) writes[writes.length - 1 - k].mw
        (evalSymExpr (extendMem ρ memId mNext) writes[writes.length - 1 - k].addr)
        (evalSymExpr (extendMem ρ memId mNext) writes[writes.length - 1 - k].val)
    rw [hmem_k (k + 1) (by omega), hmem_k k (by omega), he.1, he.2]
    exact hstep.1 k hk
  · intro k hk j hj
    show L.frameSpan.contains
      (evalSymExpr (extendMem ρ memId mNext) writes[writes.length - 1 - k].addr + BitVec.ofNat 64 j) 1 = false
    rw [(hw_eval k hk).1]
    exact hstep.2.1 k hk j hj
  · intro k hk j hj
    have hkl : k < memId := by rw [← hwOk.1]; exact hk
    show ∃ b, (extendMem ρ memId mNext).memAt k
      (evalSymExpr (extendMem ρ memId mNext) writes[writes.length - 1 - k].addr + BitVec.ofNat 64 j) = some b
    rw [hmem_k k (by omega), (hw_eval k hk).1]
    exact hstep.2.2.1 k hk j hj
  · intro r hr j hj
    have hi := hrOk r hr
    rw [hmem_k r.memId hi.1, evalSymExpr_extendMem (exprMemLe_mono hi.1 hi.2)]
    exact hstep.2.2.2.1 r hr j hj

private theorem getElem_cons_rev_last {α : Type} (w : α) (ws : List α) (k : Nat) (hk : k = ws.length) :
    (w :: ws)[(w :: ws).length - 1 - k]'(by simp; omega) = w := by
  have hi : (w :: ws).length - 1 - k = 0 := by simp [hk]
  simp only [hi, List.getElem_cons_zero]

private theorem getElem_cons_rev_lt {α : Type} (w : α) (ws : List α) (k : Nat) (hk : k < ws.length) :
    (w :: ws)[(w :: ws).length - 1 - k]'(by simp; omega) = ws[ws.length - 1 - k]'(by omega) := by
  have hi : (w :: ws).length - 1 - k = (ws.length - 1 - k) + 1 := by simp; omega
  simp only [hi, List.getElem_cons_succ]

theorem memIrStepOk_cons_store {L : Layout} {ρ : SymEnv} {memId : Nat}
    {writes : List SymWrite} {reads : List SymRead} {w : SymWrite}
    (hstep : MemIrStepOk L ρ writes reads)
    (hwOk : IrWritesOk memId writes)
    (hrOk : IrReadsOk memId reads)
    (hwa : exprMemLe memId w.addr)
    (hwv : exprMemLe memId w.val)
    (hdisj_f : ∀ j, j < w.mw.bytes →
      L.frameSpan.contains (evalSymExpr ρ w.addr + BitVec.ofNat 64 j) 1 = false)
    (hinit : ∀ j, j < w.mw.bytes →
      ∃ b : BitVec 8, ρ.memAt memId (evalSymExpr ρ w.addr + BitVec.ofNat 64 j) = some b) :
    let mNext := applyMemWrite (ρ.memAt memId) w.mw (evalSymExpr ρ w.addr) (evalSymExpr ρ w.val)
    MemIrStepOk L (extendMem ρ memId mNext) (w :: writes) reads := by
  intro mNext
  let ρ1 := extendMem ρ memId mNext
  have hprev := memIrStepOk_extendMem (mNext := mNext) hstep hwOk hrOk
  have he_a : evalSymExpr ρ1 w.addr = evalSymExpr ρ w.addr := evalSymExpr_extendMem hwa
  have he_v : evalSymExpr ρ1 w.val = evalSymExpr ρ w.val := evalSymExpr_extendMem hwv
  refine ⟨?_, ?_, ?_, hprev.2.2.2⟩
  · intro k hk
    by_cases hlast : k = writes.length
    · rw [getElem_cons_rev_last w writes k hlast, hlast, hwOk.1]
      dsimp only
      rw [extendMem_memAt_succ, extendMem_memAt_le ρ memId mNext (Nat.le_refl _), he_a, he_v]
    · have hklt : k < writes.length := by simp at hk; omega
      rw [getElem_cons_rev_lt w writes k hklt]
      exact hprev.1 k hklt
  · intro k hk j hj
    by_cases hlast : k = writes.length
    · rw [getElem_cons_rev_last w writes k hlast] at hj ⊢
      rw [he_a]
      exact hdisj_f j hj
    · have hklt : k < writes.length := by simp at hk; omega
      rw [getElem_cons_rev_lt w writes k hklt] at hj ⊢
      exact hprev.2.1 k hklt j hj
  · intro k hk j hj
    by_cases hlast : k = writes.length
    · rw [getElem_cons_rev_last w writes k hlast] at hj ⊢
      rw [hlast, hwOk.1, extendMem_memAt_le ρ memId mNext (Nat.le_refl _), he_a]
      exact hinit j hj
    · have hklt : k < writes.length := by simp at hk; omega
      rw [getElem_cons_rev_lt w writes k hklt] at hj ⊢
      exact hprev.2.2.1 k hklt j hj

theorem irWritesCodeDisj_extendMem {c : Code} {ρ : SymEnv} {memId : Nat}
    {mNext : BitVec 64 → Option (BitVec 8)} {writes : List SymWrite}
    (hwOk : IrWritesOk memId writes)
    (hd : IrWritesCodeDisj c ρ writes) :
    IrWritesCodeDisj c (extendMem ρ memId mNext) writes := by
  intro w hw j hj i hi
  have hinfo := hwOk.2 w hw
  rw [evalSymExpr_extendMem (exprMemLe_mono (by omega) hinfo.2.2.1)]
  exact hd w hw j hj i hi

theorem irWritesCodeDisj_cons {c : Code} {ρ : SymEnv} {memId : Nat}
    {mNext : BitVec 64 → Option (BitVec 8)} {writes : List SymWrite} {w : SymWrite}
    (hwOk : IrWritesOk memId writes)
    (hd : IrWritesCodeDisj c ρ writes)
    (hwa : exprMemLe memId w.addr)
    (hw_disj : ∀ j, j < w.mw.bytes → ∀ i, i < c.size →
      c.base + BitVec.ofNat 64 i ≠ evalSymExpr ρ w.addr + BitVec.ofNat 64 j) :
    IrWritesCodeDisj c (extendMem ρ memId mNext) (w :: writes) := by
  intro x hx j hj i hi
  rcases List.mem_cons.mp hx with rfl | hx'
  · rw [evalSymExpr_extendMem hwa]
    exact hw_disj j hj i hi
  · exact irWritesCodeDisj_extendMem hwOk hd x hx' j hj i hi

theorem irReadsFrameDisj_extendMem {L : Layout} {ρ : SymEnv} {memId : Nat}
    {mNext : BitVec 64 → Option (BitVec 8)} {reads : List SymRead}
    (hrOk : IrReadsOk memId reads)
    (hd : IrReadsFrameDisj L ρ reads) :
    IrReadsFrameDisj L (extendMem ρ memId mNext) reads := by
  intro r hr j hj
  have hinfo := hrOk r hr
  rw [evalSymExpr_extendMem (exprMemLe_mono hinfo.1 hinfo.2)]
  exact hd r hr j hj

theorem irOpndSym_memLe {M : Ir.Module} {bound : Nat}
    {symEnv : List (Ir.Vid × Ir.Ty × SymExpr)} {o : Ir.Opnd} {arg : IrSymArg}
    (hml : IrEnvMemLe bound symEnv)
    (hsym : irOpndSym M symEnv o = some arg) :
    exprMemLe bound arg.expr := by
  cases o with
  | val vid =>
    unfold irOpndSym at hsym
    simp only [Option.map_eq_some_iff] at hsym
    obtain ⟨p, hf, rfl⟩ := hsym
    exact hml p (List.mem_of_find?_eq_some hf)
  | int z tyOpt =>
    cases tyOpt with
    | none =>
      unfold irOpndSym at hsym
      by_cases hb : (decide (-(2 ^ 63 : Int) ≤ z) && decide (z < 2 ^ 64)) = true
      · simp only [hb, ite_true, Option.some.injEq] at hsym; cases hsym; exact exprMemLe_const _
      · simp only [hb, Bool.false_eq_true, ite_false] at hsym; cases hsym
    | some ty =>
      unfold irOpndSym at hsym
      cases hk : M.tab.types.key ty with
      | int s bw =>
        simp only [hk] at hsym
        by_cases hfit : (Ir.IT.mk s bw.bits).fits z = true
        · simp only [ite_eq_left hfit, Option.some.injEq] at hsym; cases hsym; exact exprMemLe_const _
        · simp only [ite_eq_right hfit] at hsym; cases hsym
      | bool =>
        simp only [hk] at hsym; cases hsym; exact exprMemLe_const _
      | char =>
        simp only [hk] at hsym
        by_cases hb : (decide (0 ≤ z) && decide (z < 2 ^ 32)) = true
        · simp only [ite_eq_left hb, Option.some.injEq] at hsym; cases hsym; exact exprMemLe_const _
        · simp only [ite_eq_right hb] at hsym; cases hsym
      | ref _ u =>
        simp only [hk] at hsym
        by_cases hw : (!M.tab.types.wide u) = true
        · simp only [ite_eq_left hw, Option.some.injEq] at hsym; cases hsym; exact exprMemLe_const _
        · simp only [ite_eq_right hw] at hsym; cases hsym
      | ptr _ u =>
        simp only [hk] at hsym
        by_cases hw : (!M.tab.types.wide u) = true
        · simp only [ite_eq_left hw, Option.some.injEq] at hsym; cases hsym; exact exprMemLe_const _
        · simp only [ite_eq_right hw] at hsym; cases hsym
      | _ => simp only [hk] at hsym; cases hsym
  | _ => cases hsym

theorem canonizeIrInt_memLe {bound : Nat} (tyKey : Option Ir.Key) {e : SymExpr}
    (he : exprMemLe bound e) : exprMemLe bound (canonizeIrInt tyKey e) := by
  unfold canonizeIrInt
  cases tyKey with
  | none => exact he
  | some k =>
    cases k with
    | int s bw =>
      cases s <;> (simp only; split <;> first | exact exprMemLe_un _ _ he | exact he)
    | bool => exact exprMemLe_un _ _ he
    | _ => exact he

theorem symAddrOffset_memLe {bound : Nat} {a : SymExpr} (off : BitVec 64)
    (ha : exprMemLe bound a) : exprMemLe bound (symAddrOffset a off) :=
  exprMemLe_simpConst (exprMemLe_bin .add .x ha (exprMemLe_const _))

theorem goJumpArgs_memLe {M : Ir.Module} {blk : Ir.Bid} {term : Ir.Term}
    {bound : Nat} {symEnv : List (Ir.Vid × Ir.Ty × SymExpr)}
    {ps : List ((Ir.Vid × Ir.Ty) × Ir.Opnd)}
    {out : List (Ir.Vid × Ir.Ty × SymExpr)}
    (hml : IrEnvMemLe bound symEnv)
    (hgo : goJumpArgs M blk term symEnv ps = .ok out) :
    ∀ p ∈ out, exprMemLe bound p.2.2 := by
  induction ps generalizing out with
  | nil =>
    simp [goJumpArgs] at hgo; subst hgo; intro _ h; cases h
  | cons hd tl ih =>
    obtain ⟨⟨vid, ty⟩, o⟩ := hd
    unfold goJumpArgs at hgo
    cases ho : irOpndSym M symEnv o with
    | none => rw [ho] at hgo; cases hgo
    | some arg =>
      rw [ho] at hgo; dsimp only at hgo
      split at hgo
      · cases hgo
      · cases ht : goJumpArgs M blk term symEnv tl with
        | error _ => rw [ht] at hgo; cases hgo
        | ok xs =>
          rw [ht] at hgo; simp only [Except.map, Except.ok.injEq] at hgo; subst hgo
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact exprMemLe_simpConst (irOpndSym_memLe hml ho)
          · exact ih ht p hp'

theorem region_has_contains {r : Ir.Region} {a : BitVec 64} {n j : Nat}
    (hfit : r.base.toNat + r.size ≤ 2 ^ 64)
    (hhas : r.has a n = true) (hj : j < n) :
    (regionSpan r).contains (a + BitVec.ofNat 64 j) 1 = true := by
  unfold Ir.Region.has at hhas
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hhas
  have hlo : r.base.toNat ≤ a.toNat := hhas.1
  have hhi : a.toNat + n ≤ r.base.toNat + r.size := hhas.2
  have hadd : (a + BitVec.ofNat 64 j).toNat = a.toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  unfold Span.contains regionSpan
  simp only [Bool.and_eq_true, decide_eq_true_eq, hadd]
  exact ⟨⟨by omega, by omega⟩, by omega, rfl⟩

theorem reach_none_props {L : Layout} {m : Ir.Mem} {a : BitVec 64} {sz : Nat} {wr : Bool}
    (hmOk : m.Ok) (hpos : 0 < sz) (hdisj : DisjointMem L m) (hr : m.reach a sz wr = none) :
    ∃ r ∈ m.live,
      (∀ j : Nat, j < sz → (regionSpan r).contains (a + BitVec.ofNat 64 j) 1 = true) ∧
      (∀ j : Nat, j < sz → L.frameSpan.contains (a + BitVec.ofNat 64 j) 1 = false) ∧
      (wr = true → r.kind ≠ .text) ∧
      (wr = true → ∀ j : Nat, j < sz → L.codeSpan.contains (a + BitVec.ofNat 64 j) 1 = false) := by
  unfold Ir.Mem.reach at hr
  have hnz : ¬ (sz = 0) := by omega
  rw [ite_eq_right hnz] at hr
  by_cases hany : (m.live.any fun r => r.has a sz && (!wr || r.kind != .text)) = true
  · rw [List.any_eq_true] at hany
    obtain ⟨r, hrm, hcond⟩ := hany
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hcond
    have hnot_text : wr = true → r.kind ≠ .text := by
      intro hwr
      rcases hcond.2 with h1 | h2
      · rw [hwr] at h1; cases h1
      · exact h2
    have hcont : ∀ j : Nat, j < sz → (regionSpan r).contains (a + BitVec.ofNat 64 j) 1 = true :=
      fun j hj => region_has_contains (hmOk.fits r hrm) hcond.1 hj
    have hrf := hdisj r hrm
    have hdisj_f : ∀ j : Nat, j < sz → L.frameSpan.contains (a + BitVec.ofNat 64 j) 1 = false := by
      intro j hj
      by_cases hc : L.frameSpan.contains (a + BitVec.ofNat 64 j) 1 = true
      · exact absurd rfl (span_disjoint_ne hrf.1 (hcont j hj) hc)
      · cases h : L.frameSpan.contains (a + BitVec.ofNat 64 j) 1 <;> simp_all
    have hdisj_c : wr = true → ∀ j : Nat, j < sz →
        L.codeSpan.contains (a + BitVec.ofNat 64 j) 1 = false := by
      intro hwr j hj
      by_cases hc : L.codeSpan.contains (a + BitVec.ofNat 64 j) 1 = true
      · exact absurd rfl (span_disjoint_ne (hrf.2.2 (hnot_text hwr)) (hcont j hj) hc)
      · cases h : L.codeSpan.contains (a + BitVec.ofNat 64 j) 1 <;> simp_all
    exact ⟨r, hrm, hcont, hdisj_f, hnot_text, hdisj_c⟩
  · rw [ite_eq_right hany] at hr
    split at hr <;> cases hr

theorem span_contains_code_byte {L : Layout} {c : Code} (hLOk : L.CodeOk c)
    {i : Nat} (hi : i < c.size) :
    L.codeSpan.contains (c.base + BitVec.ofNat 64 i) 1 = true := by
  have hcs := hLOk.1
  have hfit := hLOk.2
  rw [hcs] at hfit ⊢
  unfold Span.fits64 at hfit
  simp only [decide_eq_true_eq] at hfit
  unfold Span.contains
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  have hadd : (c.base + BitVec.ofNat 64 i).toNat = c.base.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  exact ⟨by omega, by omega, rfl⟩

theorem memAgree_reach_bytes {m : Ir.Mem} {memFn : BitVec 64 → Option (BitVec 8)}
    {aTpl : A64.State} {a : BitVec 64} {sz : Nat} {r : Ir.Region}
    (hMA : MemAgree m { aTpl with mem := memFn })
    (hrm : r ∈ m.live)
    (hcont : ∀ j : Nat, j < sz → (regionSpan r).contains (a + BitVec.ofNat 64 j) 1 = true) :
    ∀ j : Nat, j < sz → ∃ b : BitVec 8, memFn (a + BitVec.ofNat 64 j) = some b := by
  intro j hj
  have hc := hcont j hj
  unfold Span.contains regionSpan at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  have hlo := hc.1.1; have hhi := hc.1.2
  let idx := (a + BitVec.ofNat 64 j).toNat - r.base.toNat
  have hidx_lt : idx < r.size := by omega
  have haddr : r.base + BitVec.ofNat 64 idx = a + BitVec.ofNat 64 j := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hlt := (a + BitVec.ofNat 64 j).isLt
    omega
  have := (hMA r hrm idx hidx_lt).1
  rwa [haddr] at this

theorem memAgree_reach_init {m : Ir.Mem} {memFn : BitVec 64 → Option (BitVec 8)}
    {aTpl : A64.State} {a : BitVec 64} {sz : Nat} {r : Ir.Region}
    (hMA : MemAgree m { aTpl with mem := memFn })
    (hrm : r ∈ m.live)
    (hcont : ∀ j : Nat, j < sz → (regionSpan r).contains (a + BitVec.ofNat 64 j) 1 = true)
    (hinit : ∀ j : Nat, j < sz → (m.byte (a + BitVec.ofNat 64 j)).isSome = true) :
    ∀ j : Nat, j < sz → ∃ b : UInt8, m.byte (a + BitVec.ofNat 64 j) = some b ∧
      memFn (a + BitVec.ofNat 64 j) = some (u8ToBv b) := by
  intro j hj
  have hi := hinit j hj
  cases hb : m.byte (a + BitVec.ofNat 64 j) with
  | none => rw [hb] at hi; cases hi
  | some b =>
    have hc := hcont j hj
    unfold Span.contains regionSpan at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hlo := hc.1.1; have hhi := hc.1.2
    let idx := (a + BitVec.ofNat 64 j).toNat - r.base.toNat
    have hidx_lt : idx < r.size := by omega
    have haddr : r.base + BitVec.ofNat 64 idx = a + BitVec.ofNat 64 j := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have hlt := (a + BitVec.ofNat 64 j).isLt
      omega
    have := (hMA r hrm idx hidx_lt).2 b (by rwa [haddr])
    rw [haddr] at this
    exact ⟨b, rfl, this⟩

theorem irOpnd_fixed_irrel {F1 F2 : Ir.Fixed} {M : Ir.Module} {irEnv : Ir.Env}
    {symEnv : List (Ir.Vid × Ir.Ty × SymExpr)} {o : Ir.Opnd} {arg : IrSymArg}
    (hsym : irOpndSym M symEnv o = some arg) :
    Ir.opnd F1 M.tab irEnv o = Ir.opnd F2 M.tab irEnv o := by
  cases o with
  | val _ => rfl
  | int _ _ => rfl
  | _ => cases hsym

inductive IrRunsInitN (W : Ir.World) (M : Ir.Module) : Nat → Ir.State → Ir.State → Prop where
  | zero (s : Ir.State) : IrRunsInitN W M 0 s s
  | succ {n : Nat} {s s' s'' : Ir.State} :
      IrStepInit W M s s' → IrRunsInitN W M n s' s'' → IrRunsInitN W M (n + 1) s s''

inductive RunLen where
  | fin (n : Nat)
  | inf
  | after (s : Ir.State) (k : Nat)

namespace RunLen

def le : RunLen → RunLen → Prop
  | .fin a, .fin b => a ≤ b
  | .inf, .inf => True
  | .after s a, .after t b => s = t ∧ b ≤ a
  | _, _ => False

def lt : RunLen → RunLen → Prop
  | .fin a, .fin b => a < b
  | .inf, .inf => True
  | .after s a, .after t b => s = t ∧ b < a
  | _, _ => False

instance : LE RunLen := ⟨le⟩
instance : LT RunLen := ⟨lt⟩

def pred : RunLen → RunLen
  | .fin a => .fin (a - 1)
  | .inf => .inf
  | .after s a => .after s (a + 1)

theorem pred_le (n : RunLen) : n.pred ≤ n := by
  cases n with
  | fin a => exact Nat.sub_le a 1
  | inf => trivial
  | after s a => exact ⟨rfl, Nat.le_succ a⟩

theorem lt_of_lt_of_le {a b c : RunLen} (h : a < b) (k : b ≤ c) : a < c := by
  cases a <;> cases b <;> try exact h.elim
  all_goals cases c <;> try exact k.elim
  · exact Nat.lt_of_lt_of_le (m := _) h k
  · trivial
  · exact ⟨h.1.trans k.1, Nat.lt_of_le_of_lt k.2 h.2⟩

theorem lt_fin {a : RunLen} {n : Nat} (h : a < .fin n) : ∃ m, a = .fin m ∧ m < n := by
  cases a with
  | fin m => exact ⟨m, rfl, h⟩
  | inf => exact h.elim
  | after _ _ => exact h.elim

theorem lt_inf {a : RunLen} (h : a < .inf) : a = .inf := by
  cases a with
  | inf => rfl
  | fin _ => exact h.elim
  | after _ _ => exact h.elim

theorem lt_after {a : RunLen} {s : Ir.State} {k : Nat} (h : a < .after s k) :
    ∃ j, a = .after s j ∧ k < j := by
  cases a with
  | after t j => obtain ⟨rfl, h⟩ := h; exact ⟨j, rfl, h⟩
  | fin _ => exact h.elim
  | inf => exact h.elim

end RunLen

def IrForeverInit (W : Ir.World) (M : Ir.Module) (s : Ir.State) : Prop :=
  ∃ g : Nat → Ir.State, g 0 = s ∧ ∀ i, IrStepInit W M (g i) (g (i + 1))

def IrNotOneStep (W : Ir.World) (M : Ir.Module) (s : Ir.State) : Prop :=
  (∃ c c', Ir.step W.toFixed M c s ≠ Ir.step W.toFixed M c' s) ∨
  ∃ c, (∀ s', Ir.step W.toFixed M c s ≠ .next s') ∧ ∀ e, Ir.step W.toFixed M c s ≠ .fin e

inductive IrAfter (W : Ir.World) (M : Ir.Module) (s0 : Ir.State) : Nat → Ir.State → Prop where
  | here : IrAfter W M s0 0 s0
  | next {k : Nat} {s s' : Ir.State} {c : Ir.Choice} :
      IrAfter W M s0 k s → Ir.step W.toFixed M c s = .next s' → IrAfter W M s0 (k + 1) s'

theorem IrAfter.runs {W : Ir.World} {M : Ir.Module} {s0 s : Ir.State} {k : Nat}
    (h : IrAfter W M s0 k s) : Ir.Runs W M s0 [] s := by
  induction h with
  | here => exact .here _
  | next _ hs ih => exact ih.silent (.one (.silent hs))

def IrEndsInitN (W : Ir.World) (M : Ir.Module) (n : RunLen) (s : Ir.State) (E : Ir.End → Prop) : Prop :=
  match n with
  | .fin k => ∃ s', IrRunsInitN W M k s s' ∧ AllLoadedBytesInit M s' ∧
      ((∃ c e, Ir.step W.toFixed M c s' = .fin e ∧ E e) ∨ IrNotOneStep W M s')
  | .inf => IrForeverInit W M s
  | .after s0 k => IrAfter W M s0 k s ∧ ∀ e, Ir.Ends W M s0 [] e → E e

theorem irRunsInit_to_N {W : Ir.World} {M : Ir.Module} {a b : Ir.State}
    (h : IrRunsInit W M a b) : ∃ n, IrRunsInitN W M n a b := by
  induction h with
  | here x => exact ⟨0, .zero x⟩
  | more hs _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .succ hs hn⟩

theorem irEndsInit_to_N {W : Ir.World} {M : Ir.Module} {s : Ir.State} {e : Ir.End}
    (h : IrEndsInit W M s e) : ∃ n, IrEndsInitN W M (.fin n) s (· = e) := by
  obtain ⟨sf, cf, hruns, hall, hfin⟩ := h
  obtain ⟨n, hn⟩ := irRunsInit_to_N hruns
  exact ⟨n, sf, hn, hall, .inl ⟨cf, e, hfin, rfl⟩⟩

theorem irForeverInit_tail {W : Ir.World} {M : Ir.Module} {s : Ir.State}
    (h : IrForeverInit W M s) : ∃ s1, IrStepInit W M s s1 ∧ IrForeverInit W M s1 := by
  obtain ⟨g, h0, hg⟩ := h
  exact ⟨g 1, h0 ▸ hg 0, fun i => g (i + 1), rfl, fun i => hg (i + 1)⟩

theorem irEndsInitN_step {W : Ir.World} {M : Ir.Module} {n : RunLen} {s : Ir.State}
    {fnext : Ir.Raw → Ir.State} {endOut : Ir.End → Prop}
    (hEnds : IrEndsInitN W M n s endOut) (fill : Ir.Raw)
    (hdet : ∀ c, Ir.step W.toFixed M c s = .next (fnext c.fill))
    (huniq : AllLoadedBytesInit M s → ∀ fill', fnext fill' = fnext fill) :
    n.pred < n ∧ IrEndsInitN W M n.pred (fnext fill) endOut := by
  cases n with
  | fin k =>
    obtain ⟨sf, hruns, hall, hfin⟩ := hEnds
    cases hruns with
    | zero =>
      rcases hfin with ⟨cf, _, hfin, _⟩ | ⟨c1, c2, hne⟩ | ⟨c1, hno, _⟩
      · rw [hdet cf] at hfin; cases hfin
      · exact absurd (by rw [hdet c1, hdet c2, huniq hall c1.fill, huniq hall c2.fill]) hne
      · exact absurd (hdet c1) (hno _)
    | succ hstep htail =>
      obtain ⟨ha, c0, hs0⟩ := hstep
      rw [hdet c0] at hs0
      cases hs0
      rw [huniq ha c0.fill] at htail
      exact ⟨Nat.lt_succ_self _, sf, htail, hall, hfin⟩
  | inf =>
    obtain ⟨s1, ⟨ha, c0, hs0⟩, htail⟩ := irForeverInit_tail hEnds
    rw [hdet c0] at hs0
    cases hs0
    rw [huniq ha c0.fill] at htail
    exact ⟨trivial, htail⟩
  | after s0 k =>
    exact ⟨⟨rfl, Nat.lt_succ_self k⟩, hEnds.1.next (hdet ⟨false, [], fill⟩), hEnds.2⟩

theorem irEndsInitN_step_load {W : Ir.World} {M : Ir.Module} {n : RunLen} {s : Ir.State}
    {fnext : Ir.Raw → Ir.State} {endOut : Ir.End → Prop}
    (hEnds : IrEndsInitN W M n s endOut) (fill : Ir.Raw)
    (hdet : ∀ c, Ir.step W.toFixed M c s = .next (fnext c.fill))
    (huniq : AllLoadedBytesInit M s → ∀ fill', fnext fill' = fnext fill) :
    ∃ n', n' = n.pred ∧ IrEndsInitN W M n' (fnext fill) endOut :=
  ⟨_, rfl, (irEndsInitN_step hEnds fill hdet huniq).2⟩

theorem irEndsInitN_step_next {W : Ir.World} {M : Ir.Module} {n : RunLen} {s s1 : Ir.State}
    {endOut : Ir.End → Prop}
    (hEnds : IrEndsInitN W M n s endOut)
    (hdet : ∀ c, Ir.step W.toFixed M c s = .next s1) :
    ∃ n', n' = n.pred ∧ IrEndsInitN W M n' s1 endOut :=
  irEndsInitN_step_load (fnext := fun _ => s1) hEnds (fun _ => 0) hdet (fun _ _ => rfl)

theorem irEndsInitN_step_jump {W : Ir.World} {M : Ir.Module} {n : RunLen} {s s1 : Ir.State}
    {endOut : Ir.End → Prop}
    (hEnds : IrEndsInitN W M n s endOut)
    (hdet : ∀ c, Ir.step W.toFixed M c s = .next s1) :
    ∃ n', n' < n ∧ IrEndsInitN W M n' s1 endOut :=
  ⟨_, irEndsInitN_step (fnext := fun _ => s1) hEnds (fun _ => 0) hdet (fun _ _ => rfl)⟩

theorem irEndsInitN_step_fin {W : Ir.World} {M : Ir.Module} {n : RunLen} {s : Ir.State} {e : Ir.End}
    {endOut : Ir.End → Prop}
    (hEnds : IrEndsInitN W M n s endOut)
    (hdet : ∀ c, Ir.step W.toFixed M c s = .fin e) :
    endOut e := by
  cases n with
  | fin k =>
    obtain ⟨sf, hruns, _, hfin⟩ := hEnds
    cases hruns with
    | zero =>
      rcases hfin with ⟨cf, _, hfin, he⟩ | ⟨c1, c2, hne⟩ | ⟨c1, _, hno⟩
      · rw [hdet cf] at hfin; cases hfin; exact he
      · exact absurd (by rw [hdet c1, hdet c2]) hne
      · exact absurd (hdet c1) (hno _)
    | succ hstep _ =>
      obtain ⟨_, c0, hs0⟩ := hstep
      rw [hdet c0] at hs0; cases hs0
  | inf =>
    obtain ⟨_, ⟨_, c0, hs0⟩, _⟩ := irForeverInit_tail hEnds
    rw [hdet c0] at hs0; cases hs0
  | after s0 k =>
    exact hEnds.2 e ⟨s, ⟨false, [], fun _ => 0⟩, hEnds.1.runs, hdet _⟩

theorem memAgree_reach_filled {m : Ir.Mem} {memFn : BitVec 64 → Option (BitVec 8)}
    {aTpl : A64.State} {a : BitVec 64} {sz : Nat} {r : Ir.Region}
    (hMA : MemAgree m { aTpl with mem := memFn })
    (hrm : r ∈ m.live)
    (hcont : ∀ j : Nat, j < sz → (regionSpan r).contains (a + BitVec.ofNat 64 j) 1 = true) :
    ∀ j : Nat, j < sz → memFn (a + BitVec.ofNat 64 j) =
      some (u8ToBv (m.raw a (fun i => match memFn (a + BitVec.ofNat 64 i) with
        | some b => UInt8.ofNat b.toNat
        | none => 0) j)) := by
  intro j hj
  have hc := hcont j hj
  unfold Span.contains regionSpan at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  have hlo := hc.1.1; have hhi := hc.1.2
  let idx := (a + BitVec.ofNat 64 j).toNat - r.base.toNat
  have hidx_lt : idx < r.size := by omega
  have haddr : r.base + BitVec.ofNat 64 idx = a + BitVec.ofNat 64 j := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hlt := (a + BitVec.ofNat 64 j).isLt
    omega
  have h := hMA r hrm idx hidx_lt
  dsimp only at h
  rw [haddr] at h
  obtain ⟨⟨b, hb⟩, hsome⟩ := h
  unfold Ir.Mem.raw
  cases hm : m.byte (a + BitVec.ofNat 64 j) with
  | some u => exact hsome u hm
  | none =>
    simp only [hb, Option.getD_none, u8ToBv, Option.some.injEq]
    apply BitVec.eq_of_toNat_eq
    have := b.isLt
    simp

theorem irEndsInit_step_next {W : Ir.World} {M : Ir.Module} {s s1 : Ir.State} {endOut : Ir.End}
    (hEnds : IrEndsInit W M s endOut)
    (hdet : ∀ c, Ir.step W.toFixed M c s = .next s1) :
    IrEndsInit W M s1 endOut := by
  obtain ⟨sf, cf, hruns, hall, hfin⟩ := hEnds
  cases hruns with
  | here =>
    rw [hdet cf] at hfin; cases hfin
  | more hstep htail =>
    obtain ⟨_, c0, hs0⟩ := hstep
    rw [hdet c0] at hs0
    cases hs0
    exact ⟨sf, cf, htail, hall, hfin⟩

theorem irEndsInit_step_next_init {W : Ir.World} {M : Ir.Module} {s : Ir.State}
    {fnext : Ir.Raw → Ir.State} {endOut : Ir.End}
    (hEnds : IrEndsInit W M s endOut)
    (hdet : ∀ c, AllLoadedBytesInit M s → Ir.step W.toFixed M c s = .next (fnext c.fill))
    (huniq : ∀ fill1 fill2, AllLoadedBytesInit M s → fnext fill1 = fnext fill2) :
    IrEndsInit W M (fnext (fun _ => 0)) endOut := by
  obtain ⟨sf, cf, hruns, hall, hfin⟩ := hEnds
  cases hruns with
  | here =>
    rw [hdet cf hall] at hfin; cases hfin
  | more hstep htail =>
    obtain ⟨ha, c0, hs0⟩ := hstep
    rw [hdet c0 ha] at hs0
    cases hs0
    rw [huniq c0.fill (fun _ => 0) ha] at htail
    exact ⟨sf, cf, htail, hall, hfin⟩

theorem irEndsInit_step_fin {W : Ir.World} {M : Ir.Module} {s : Ir.State} {e endOut : Ir.End}
    (hEnds : IrEndsInit W M s endOut)
    (hdet : ∀ c, Ir.step W.toFixed M c s = .fin e) :
    endOut = e := by
  obtain ⟨sf, cf, hruns, _, hfin⟩ := hEnds
  cases hruns with
  | here =>
    rw [hdet cf] at hfin; cases hfin; rfl
  | more hstep _ =>
    obtain ⟨_, c0, hs0⟩ := hstep
    rw [hdet c0] at hs0; cases hs0

theorem step_inst_eq {F : Ir.Fixed} {M : Ir.Module} {c : Ir.Choice}
    {f : Ir.FnId} {blk pos : Nat} {irEnv : Ir.Env} {m : Ir.Mem}
    {b : Ir.Block} {inst : Ir.Inst} {rest : List Ir.Inst}
    (hb : M.block? f blk = some b)
    (hdrop : b.insts.toList.drop pos = inst :: rest)
    (hnslot : inst.op ≠ .slot) :
    Ir.step F M c ⟨[⟨f, blk, pos, irEnv, [], .none⟩], m⟩ =
      Ir.stepAct M c ⟨f, blk, pos, irEnv, [], .none⟩ [] m inst
        (Ir.act F M.tab m c.fill inst.op inst.ty inst.tys (inst.args.map (Ir.opnd F M.tab irEnv))) := by
  have hget : b.insts[pos]? = some inst := by
    have hlt : pos < b.insts.toList.length := by
      cases hle : decide (b.insts.toList.length ≤ pos) with
      | true =>
        have : b.insts.toList.length ≤ pos := of_decide_eq_true hle
        rw [List.drop_eq_nil_of_le this] at hdrop; cases hdrop
      | false =>
        exact Nat.lt_of_not_ge (of_decide_eq_false hle)
    rw [List.drop_eq_getElem_cons hlt] at hdrop
    have heq := (List.cons.inj hdrop).1
    have hlt' : pos < b.insts.size := by simpa using hlt
    rw [Array.getElem?_eq_getElem hlt']; exact congrArg some (by simpa using heq)
  unfold Ir.step
  dsimp only
  rw [hb]
  simp only [hget, Ir.stepInst, hnslot, ite_false]

theorem step_term_eq {F : Ir.Fixed} {M : Ir.Module} {c : Ir.Choice}
    {f : Ir.FnId} {blk pos : Nat} {irEnv : Ir.Env} {m : Ir.Mem}
    {b : Ir.Block}
    (hb : M.block? f blk = some b)
    (hdrop : b.insts.toList.drop pos = []) :
    Ir.step F M c ⟨[⟨f, blk, pos, irEnv, [], .none⟩], m⟩ =
      Ir.stepTerm F M ⟨f, blk, pos, irEnv, [], .none⟩ [] m b.term := by
  have hlen : b.insts.size ≤ pos := by
    have h1 := List.drop_eq_nil_iff.mp hdrop
    simpa using h1
  have hget : b.insts[pos]? = none := Array.getElem?_eq_none hlen
  unfold Ir.step
  dsimp only
  rw [hb]
  simp only [hget]

theorem key_opaque_false_of_scalar {T : Ir.Types} {t : Ir.Ty} (h : isScalarTy T t = true) :
    (T.key t).opaque = false := by
  unfold isScalarTy at h
  cases hk : T.key t <;> simp [hk, Ir.Key.opaque] at h ⊢

theorem op_not_param_arith_total {T : Ir.Types} {op : Ir.Op} {t : Ir.Ty} {ks : List Ir.Key}
    (hop : (∃ o, op = .total o) ∨ (∃ o, op = .arith o) ∨ (op = .cast .exact) ∨ (op = .cast .wrap))
    (ht : (T.key t).opaque = false)
    (hks : ∀ k ∈ ks, k.opaque = false) :
    T.param op t ks = false := by
  unfold Ir.Types.param
  have hl : op.lanewise = false := by
    rcases hop with ⟨o, rfl⟩ | ⟨o, rfl⟩ | rfl | rfl <;> rfl
  have hne_sel : op ≠ .select := by
    rcases hop with ⟨o, rfl⟩ | ⟨o, rfl⟩ | rfl | rfl <;> intro h <;> cases h
  have hne_try : op ≠ .cast .try := by
    rcases hop with ⟨o, rfl⟩ | ⟨o, rfl⟩ | rfl | rfl <;> intro h <;> cases h
  rw [hl, Bool.false_or]
  have hs : op.scalar = true := by
    rcases hop with ⟨o, rfl⟩ | ⟨o, rfl⟩ | rfl | rfl <;> rfl
  rw [hs, Bool.true_and, ite_eq_right (by simpa using hne_sel), ht, Bool.false_or]
  have hany : ks.any Ir.Key.opaque = false := by
    rw [List.any_eq_false]; intro k hk; simp [hks k hk]
  rw [hany, Bool.false_or]
  simp [hne_try]

theorem op_not_param_non_scalar {T : Ir.Types} {op : Ir.Op} {t : Ir.Ty} {ks : List Ir.Key}
    (hop : op = .load ∨ op = .store ∨ (∃ i, op = .addrField i) ∨
      (∃ v i, op = .addrEnumField v i) ∨ op = .addrElem ∨ op = .checkBounds ∨
      (∃ k, op = .panic k)) :
    T.param op t ks = false := by
  unfold Ir.Types.param
  rcases hop with rfl | rfl | ⟨i, rfl⟩ | ⟨v, i, rfl⟩ | rfl | rfl | ⟨k, rfl⟩ <;> rfl

theorem param_false_of_irTy_list {T : Ir.Types} {op : Ir.Op} {ty : Ir.Ty}
    {tys : List (Option Ir.Ty)}
    (hop : (∃ o, op = .total o) ∨ (∃ o, op = .arith o) ∨ (op = .cast .exact) ∨ (op = .cast .wrap))
    (ht : (T.key ty).opaque = false)
    (htys : ∀ u ∈ tys, match u with | some t => (T.key t).opaque = false | none => True) :
    T.param op ty (tys.map fun u => match u with | some u => T.key u | none => .int true .w64) = false := by
  apply op_not_param_arith_total hop ht
  intro k hk
  rw [List.mem_map] at hk
  obtain ⟨u, hu, rfl⟩ := hk
  cases u with
  | none => rfl
  | some t => exact htys (some t) hu

theorem key_opaque_false_of_int {T : Ir.Types} {t : Ir.Ty} {s : Bool} {bw : Ir.IntW}
    (hk : T.key t = .int s bw) : (T.key t).opaque = false := by
  rw [hk]; rfl

private theorem forIn_list_except_yield {α ε : Type} (xs : List α)
    (body : α → Except ε Unit)
    (h : forIn (m := Except ε) xs () (fun x _ => do
      let _ ← body x
      pure (ForInStep.yield ())) = .ok ()) :
    ∀ x ∈ xs, body x = .ok () := by
  induction xs with
  | nil => intro _ hx; cases hx
  | cons a ar ih =>
    intro x hx
    rw [List.forIn_cons] at h
    cases hb : body a with
    | error e => simp [hb, Bind.bind, Except.bind] at h
    | ok u =>
      cases u
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hb
      · simp only [hb, Bind.bind, Except.bind, pure, Except.pure] at h
        exact ih h x hx'

theorem forIn_list_except_ok {α ε : Type} (xs : List α)
    (body : α → Except ε (ForInStep Unit))
    (hyield : ∀ x ∈ xs, ∀ st, body x = .ok st → st = .yield ())
    (h : forIn (m := Except ε) xs () (fun x _ => body x) = .ok ()) :
    ∀ x ∈ xs, body x = .ok (.yield ()) := by
  induction xs with
  | nil => intro _ hx; cases hx
  | cons a ar ih =>
    intro x hx
    rw [List.forIn_cons] at h
    cases hb : body a with
    | error e => simp [hb, Bind.bind, Except.bind] at h
    | ok st =>
      have hst := hyield a (List.mem_cons_self ..) st hb
      subst hst
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hb
      · simp only [hb, Bind.bind, Except.bind] at h
        exact ih (fun y hy => hyield y (List.mem_cons_of_mem _ hy)) h x hx'

theorem forIn_range_except_ok {ε : Type} (n : Nat)
    (body : Nat → Except ε (ForInStep Unit))
    (hyield : ∀ i < n, ∀ st, body i = .ok st → st = .yield ())
    (h : forIn (m := Except ε) [:n] () (fun i _ => body i) = .ok ()) :
    ∀ i < n, body i = .ok (.yield ()) := by
  intro i hi
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
  have hmem : i ∈ List.range' 0 n 1 := by
    rw [List.mem_range']; exact ⟨i, hi, by omega⟩
  have h' : forIn (m := Except ε) (List.range' 0 n 1) () (fun i _ => body i) = .ok () := by
    simpa [Std.Legacy.Range.size] using h
  exact forIn_list_except_ok (List.range' 0 n 1) body
    (fun x hx => by
      have ⟨j, hj, hx'⟩ := List.mem_range'.mp hx
      have hxj : x = j := by omega
      rw [hxj]; exact hyield j hj)
    h' i hmem

theorem checkLeafBodyOps_block_props {M : Ir.Module} {blocks : Array Ir.Block}
    (hbo : checkLeafBodyOps M blocks = .ok ()) :
    (∀ (bi : Nat) (b : Ir.Block), blocks[bi]? = some b →
      (b.params.map Prod.fst).Nodup ∧
      (∀ p ∈ b.params, isScalarTy M.tab.types p.2 = true) ∧
      (∀ inst ∈ b.insts.toList,
        inst.op ≠ .slot ∧
        (inst.op ≠ .total .mulWide → match inst.ty with | some t => isScalarTy M.tab.types t = true | none => True) ∧
        (∀ u ∈ inst.tys, match u with | some t => (M.tab.types.key t).opaque = false | none => True))) := by
  have hnodup_of : ∀ (vs : List Ir.Vid), hasDupVid vs = false → vs.Nodup := by
    intro vs
    induction vs with
    | nil => intro _; exact List.nodup_nil
    | cons v vr ih =>
      intro h
      unfold hasDupVid at h
      simp only [Bool.or_eq_false_iff, List.contains_eq_mem, decide_eq_false_iff_not] at h
      exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
  have hfr_tys : ∀ (tys : List (Option Ir.Ty)) (u : PUnit),
      forIn (m := Except Refusal) tys PUnit.unit (fun tyOpt _ =>
        match tyOpt with
        | some t =>
          if (M.tab.types.key t).opaque = true then Except.error (Refusal.unsupportedIrType t)
          else Except.ok (ForInStep.yield PUnit.unit)
        | none => Except.ok (ForInStep.yield PUnit.unit)) = Except.ok u →
      ∀ u' ∈ tys, match u' with | some t => (M.tab.types.key t).opaque = false | none => True := by
    intro tys u hfor tyOpt htm
    have hto := forIn_list_except_ok tys _
      (fun x _ st0 hst0 => by
        cases x with
        | none => cases hst0; rfl
        | some t =>
          dsimp only at hst0
          cases hopq : (M.tab.types.key t).opaque with
          | true => rw [hopq] at hst0; cases hst0
          | false => rw [hopq] at hst0; cases hst0; rfl)
      hfor tyOpt htm
    cases tyOpt with
    | none => trivial
    | some t =>
      dsimp only at hto
      cases h : (M.tab.types.key t).opaque with
      | false => exact h
      | true => rw [h] at hto; cases hto
  intro bi b hbi
  have hlt : bi < blocks.size := by
    cases hle : decide (blocks.size ≤ bi) with
    | true => rw [Array.getElem?_eq_none (of_decide_eq_true hle)] at hbi; cases hbi
    | false => exact Nat.lt_of_not_ge (of_decide_eq_false hle)
  unfold checkLeafBodyOps at hbo
  simp only [Bind.bind, Except.bind, pure, Except.pure] at hbo
  by_cases hsized : (!loadsSized M.tab.types blocks) = true
  · rw [ite_eq_left hsized] at hbo; cases hbo
  rw [ite_eq_right hsized] at hbo
  cases hf : forIn (m := Except Refusal) [:blocks.size] () _ with
  | error e => rw [hf] at hbo; cases hbo
  | ok u =>
    have hbi_st := forIn_range_except_ok blocks.size _
      (fun j _ st hst => by
        cases hbj : blocks[j]? with
        | none => simp [hbj] at hst
        | some bj =>
          simp only [hbj] at hst
          split at hst
          · cases hst
          · cases h1 : forIn (m := Except Refusal) bj.params () _ with
            | error _ => rw [h1] at hst; cases hst
            | ok _ =>
              rw [h1] at hst; dsimp only at hst
              cases h2 : forIn (m := Except Refusal) [:bj.insts.size] () _ with
              | error _ => rw [h2] at hst; cases hst
              | ok _ =>
                rw [h2] at hst; dsimp only at hst
                cases htm : bj.term <;> (simp only [htm, Except.ok.injEq] at hst; exact hst.symm))
      hf bi hlt
    rw [hbi] at hbi_st; dsimp only at hbi_st
    split at hbi_st
    · cases hbi_st
    rename_i hnd_f
    have hnd : (b.params.map Prod.fst).Nodup := hnodup_of _ (by
      cases h : hasDupVid (b.params.map Prod.fst) with
      | false => rfl
      | true => rw [h] at hnd_f; exact absurd rfl hnd_f)
    cases hp : forIn (m := Except Refusal) b.params () _ with
    | error _ => rw [hp] at hbi_st; cases hbi_st
    | ok _ =>
      rw [hp] at hbi_st; dsimp only at hbi_st
      have hp_sc : ∀ p ∈ b.params, isScalarTy M.tab.types p.2 = true := by
        intro p hpm
        have hps := forIn_list_except_ok b.params _
          (fun x _ st hst => by
            cases x with | mk _ ty =>
            dsimp only at hst
            by_cases hsc : (!isScalarTy M.tab.types ty) = true
            · simp only [hsc, ite_true] at hst; cases hst
            · simp only [hsc, Bool.false_eq_true, ite_false, Except.ok.injEq] at hst; exact hst.symm)
          hp p hpm
        cases p with | mk _ ty =>
        dsimp only at hps
        cases h : isScalarTy M.tab.types ty with
        | true => rfl
        | false => rw [h] at hps; cases hps
      cases hi : forIn (m := Except Refusal) [:b.insts.size] () _ with
      | error _ => rw [hi] at hbi_st; cases hbi_st
      | ok _ =>
        refine ⟨hnd, hp_sc, ?_⟩
        intro inst hmem
        have hidx : ∃ pi, pi < b.insts.size ∧ b.insts[pi]? = some inst := by
          rw [List.mem_iff_getElem] at hmem
          obtain ⟨pi, hpi, rfl⟩ := hmem
          have hpi' : pi < b.insts.size := by simpa using hpi
          exact ⟨pi, hpi', by rw [Array.getElem?_eq_getElem hpi']; rfl⟩
        obtain ⟨pi, hpi, hget⟩ := hidx
        have hpis := forIn_range_except_ok b.insts.size _
          (fun j _ st hst => by
            cases hgj : b.insts[j]? with
            | none => simp [hgj] at hst
            | some ij =>
              simp only [hgj] at hst
              cases hop : ij.op with
              | call _ => rw [hop] at hst; cases hst
              | callInd => rw [hop] at hst; cases hst
              | cpuInit => rw [hop] at hst; cases hst
              | callOnStack => rw [hop] at hst; cases hst
              | slot => rw [hop] at hst; cases hst
              | _ =>
                rw [hop] at hst; dsimp only at hst
                split at hst
                · cases hst
                · cases hty : ij.ty with
                  | none =>
                    rw [hty] at hst; dsimp only at hst
                    split at hst
                    · cases hst
                    · cases hst; rfl
                  | some t =>
                    rw [hty] at hst; dsimp only at hst
                    split at hst
                    · cases hst
                    · split at hst
                      · cases hst
                      · cases hst; rfl)
          hi pi hpi
        rw [hget] at hpis; dsimp only at hpis
        cases hop : inst.op with
        | call _ => rw [hop] at hpis; cases hpis
        | callInd => rw [hop] at hpis; cases hpis
        | cpuInit => rw [hop] at hpis; cases hpis
        | callOnStack => rw [hop] at hpis; cases hpis
        | slot => rw [hop] at hpis; cases hpis
        | _ =>
          rw [hop] at hpis; dsimp only at hpis
          split at hpis
          · cases hpis
          · cases hty : inst.ty with
            | none =>
              rw [hty] at hpis; dsimp only at hpis
              cases hfr : forIn (m := Except Refusal) inst.tys PUnit.unit _ with
              | error e => rw [hfr] at hpis; cases hpis
              | ok u =>
                exact ⟨(by intro h; cases h), fun _ => trivial, hfr_tys inst.tys u hfr⟩
            | some t =>
              rw [hty] at hpis; dsimp only at hpis
              split at hpis
              · cases hpis
              · rename_i hsc
                cases hfr : forIn (m := Except Refusal) inst.tys PUnit.unit _ with
                | error e => rw [hfr] at hpis; cases hpis
                | ok u =>
                  refine ⟨(by intro h; cases h), fun hne => ?_, hfr_tys inst.tys u hfr⟩
                  cases h1 : isScalarTy M.tab.types t with
                  | true => exact h1
                  | false =>
                    rw [h1] at hsc
                    simp only [Bool.false_or, Bool.not_eq_true', Bool.not_eq_false, beq_iff_eq] at hsc
                    exact absurd hsc hne

theorem val_toInt_word_of_int_or_lit {T : Ir.Types} {ρ : SymEnv} {arg : IrSymArg} {v : Ir.Val}
    (hrel : IrArgRel T ρ arg v) (hint : argIsIntOrLit64 T arg = true) :
    BitVec.ofInt 64 v.toInt = evalSymExpr ρ arg.expr := by
  have hnat : ∀ w : BitVec 64, BitVec.ofInt 64 (w.toNat : Int) = w := fun w => by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofInt]
    have hlt := w.isLt
    have hm : (w.toNat : Int) % ((2 ^ 64 : Nat) : Int) = (w.toNat : Int) :=
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast hlt)
    rw [hm, Int.toNat_natCast]
  cases hrel with
  | typed hv =>
    rename_i ty e
    unfold argIsIntOrLit64 at hint
    have hti := valRep_toInt_eq hv
    cases hk : T.key ty with
    | int s bw =>
      simp only [hk] at hv hti
      cases s
      · rw [hti]; exact hnat (evalSymExpr ρ e)
      · rw [hti]; exact BitVec.ofInt_toInt
    | bool =>
      simp only [hk] at hti; rw [hti]; exact hnat (evalSymExpr ρ e)
    | char =>
      simp only [hk] at hti; rw [hti]; exact hnat (evalSymExpr ρ e)
    | _ => simp [hk] at hint
  | lit _ _ => rfl

theorem bitvec_ofInt_mul_nat (z : Int) (n : Nat) :
    BitVec.ofInt 64 (z * (n : Int)) = BitVec.ofInt 64 z * BitVec.ofNat 64 n := by
  rw [BitVec.ofInt_mul, BitVec.ofInt_natCast]

structure IrJumpLe (io : IrSymOutcome) (args : List (Ir.Vid × Ir.Ty × SymExpr)) : Prop where
  args : IrEnvMemLe io.writes.length args
  cond : condMemLe io.writes.length io.cond
  writes : IrWritesOk io.writes.length io.writes
  reads : IrReadsOk io.writes.length io.reads

theorem irJumpLe_of {memId : Nat} {writes : List SymWrite} {reads : List SymRead} {cond : SymCond} {end_ : IrSymEnd}
    {args : List (Ir.Vid × Ir.Ty × SymExpr)} (hw : IrWritesOk memId writes) (hr : IrReadsOk memId reads)
    (ha : IrEnvMemLe memId args) (hc : condMemLe memId cond) :
    IrJumpLe { cond := cond, writes := writes, reads := reads, end_ := end_ } args := by
  obtain rfl := hw.1
  exact ⟨ha, hc, hw, hr⟩

theorem condMemLe_testZero {bound : Nat} {path : SymCond} {op : SymCmp} {wd : A64.Width} {e : SymExpr} {v : BitVec 64}
    (hp : condMemLe bound path) (he : exprMemLe bound e) :
    condMemLe bound (normCond (simpAnd path (.cmp op wd e (.const v)))) := by
  obtain ⟨e0, h0, he0⟩ := he
  exact normCond_memLe (simpAnd_memLe hp
    ⟨.cmp op wd e0 (.const v), ⟨h0, trivial⟩, fun ρ => by simp only [evalSymCond, he0 ρ]⟩)

inductive IrSymRunRes (W : Ir.World) (M : Ir.Module) (f : Ir.FnId)
    (L : Layout) (c : Code) (aTpl : A64.State)
    (ρ0 : SymEnv) (memId0 : Nat) (n : RunLen) (endOut : Ir.End → Prop) (io : IrSymOutcome) : Prop where
  | ret (ρ' : SymEnv) (val? : Option (Ir.Ty × SymExpr)) (retVal : Option Ir.Val) (m' : Ir.Mem)
      (hvars : ρ'.vars = ρ0.vars) (hsp : ρ'.initSp = ρ0.initSp)
      (hmem_le : ∀ k, k ≤ memId0 → ρ'.memAt k = ρ0.memAt k)
      (hcond : evalSymCond ρ' io.cond = true)
      (hend_io : io.end_ = .ret val?)
      (hend_out : endOut (.ret retVal m'))
      (hret_ty : val?.map Prod.fst = (M.head? f).bind Ir.Head.ret)
      (hret : match val?, retVal with
        | none, none => True
        | some (rty, e), some rv => ValRep M.tab.types rty rv (evalSymExpr ρ' e)
        | _, _ => False)
      (hstep : MemIrStepOk L ρ' io.writes io.reads)
      (hall : ∀ w ∈ io.writes, w.space = .irMem)
      (hcode_disj : IrWritesCodeDisj c ρ' io.writes)
      (hread_disj : IrReadsFrameDisj L ρ' io.reads)
      (hmid : io.writes.length = (SymWriteIr io.writes).length)
      (hmOk : m'.Ok) (hdisj : DisjointMem L m') (hcmt : CodeMatchesText c m')
      (hagree : MemAgree m' { aTpl with mem := ρ'.memAt io.writes.length })
  | jump (ρ' : SymEnv) (tgtBlk : Ir.Bid) (irArgs : List (Ir.Vid × Ir.Ty × SymExpr))
      (irEnv' : Ir.Env) (m' : Ir.Mem)
      (hvars : ρ'.vars = ρ0.vars) (hsp : ρ'.initSp = ρ0.initSp)
      (hmem_le : ∀ k, k ≤ memId0 → ρ'.memAt k = ρ0.memAt k)
      (hcond : evalSymCond ρ' io.cond = true)
      (hend_io : io.end_ = .jump tgtBlk irArgs)
      (hargs : ∀ p ∈ irArgs, ∃ v, irEnv'[p.1]? = some v ∧ ValRep M.tab.types p.2.1 v (evalSymExpr ρ' p.2.2))
      (hruns : ∃ n', n' < n ∧ IrEndsInitN W M n' ⟨[⟨f, tgtBlk, 0, irEnv', [], .none⟩], m'⟩ endOut)
      (hstep : MemIrStepOk L ρ' io.writes io.reads)
      (hall : ∀ w ∈ io.writes, w.space = .irMem)
      (hcode_disj : IrWritesCodeDisj c ρ' io.writes)
      (hread_disj : IrReadsFrameDisj L ρ' io.reads)
      (hmid : io.writes.length = (SymWriteIr io.writes).length)
      (hmOk : m'.Ok) (hdisj : DisjointMem L m') (hcmt : CodeMatchesText c m')
      (hagree : MemAgree m' { aTpl with mem := ρ'.memAt io.writes.length })
      (hle : IrJumpLe io irArgs)
  | trap (ρ' : SymEnv) (kind : Ir.TrapKind) (site : Option Nat) (m' : Ir.Mem)
      (hvars : ρ'.vars = ρ0.vars) (hsp : ρ'.initSp = ρ0.initSp)
      (hmem_le : ∀ k, k ≤ memId0 → ρ'.memAt k = ρ0.memAt k)
      (hcond : evalSymCond ρ' io.cond = true)
      (hend_io : io.end_ = .trap kind site)
      (hend_out : endOut (.trap kind site m'))
      (hstep : MemIrStepOk L ρ' io.writes io.reads)
      (hall : ∀ w ∈ io.writes, w.space = .irMem)
      (hcode_disj : IrWritesCodeDisj c ρ' io.writes)
      (hread_disj : IrReadsFrameDisj L ρ' io.reads)
      (hmid : io.writes.length = (SymWriteIr io.writes).length)
      (hmOk : m'.Ok) (hdisj : DisjointMem L m') (hcmt : CodeMatchesText c m')
      (hagree : MemAgree m' { aTpl with mem := ρ'.memAt io.writes.length })
  | wrong (w : Ir.Wrong) (hend_out : endOut (.wrong w))

theorem IrSymRunRes.mono_mem {W : Ir.World} {M : Ir.Module} {f : Ir.FnId}
    {L : Layout} {c : Code} {aTpl : A64.State}
    {ρ0 ρ1 : SymEnv} {memId0 memId1 : Nat} {n0 n1 : RunLen} {endOut : Ir.End → Prop} {io : IrSymOutcome}
    (hle : memId0 ≤ memId1)
    (hnl : n1 ≤ n0)
    (hvars : ρ1.vars = ρ0.vars) (hsp : ρ1.initSp = ρ0.initSp)
    (hm : ∀ k, k ≤ memId0 → ρ1.memAt k = ρ0.memAt k)
    (hres : IrSymRunRes W M f L c aTpl ρ1 memId1 n1 endOut io) :
    IrSymRunRes W M f L c aTpl ρ0 memId0 n0 endOut io := by
  cases hres with
  | ret ρ' v rv m' hv hs hml hc hi ho hty hr hst hall hcd hrd hmid hmO hd hcm hag =>
    exact .ret ρ' v rv m' (hv.trans hvars) (hs.trans hsp)
      (fun k hk => (hml k (Nat.le_trans hk hle)).trans (hm k hk))
      hc hi ho hty hr hst hall hcd hrd hmid hmO hd hcm hag
  | jump ρ' tb ia ie m' hv hs hml hc hi ha hru hst hall hcd hrd hmid hmO hd hcm hag hle' =>
    obtain ⟨n', hlt, hn'⟩ := hru
    exact .jump ρ' tb ia ie m' (hv.trans hvars) (hs.trans hsp)
      (fun k hk => (hml k (Nat.le_trans hk hle)).trans (hm k hk))
      hc hi ha ⟨n', RunLen.lt_of_lt_of_le hlt hnl, hn'⟩ hst hall hcd hrd hmid hmO hd hcm hag hle'
  | trap ρ' k s m' hv hs hml hc hi ho hst hall hcd hrd hmid hmO hd hcm hag =>
    exact .trap ρ' k s m' (hv.trans hvars) (hs.trans hsp)
      (fun k hk => (hml k (Nat.le_trans hk hle)).trans (hm k hk))
      hc hi ho hst hall hcd hrd hmid hmO hd hcm hag
  | wrong w ho => exact .wrong w ho

theorem isWd32Or64_spec {T : Ir.Types} {ty : Ir.Ty}
    (h : (match some (T.key ty) with
      | some (.int _ .w32) | some (.int _ .w64) | some (.int _ .size) => true
      | _ => false) = true) :
    ∃ s bw, T.key ty = .int s bw ∧ (bw = .w32 ∨ bw = .w64 ∨ bw = .size) := by
  cases hk : T.key ty with
  | int s bw =>
    cases bw <;> simp [hk] at h
    · exact ⟨s, .w32, rfl, Or.inl rfl⟩
    · exact ⟨s, .w64, rfl, Or.inr (Or.inl rfl)⟩
    · exact ⟨s, .size, rfl, Or.inr (Or.inr rfl)⟩
  | _ => simp [hk] at h

theorem isIntOrBool_spec {T : Ir.Types} {ty : Ir.Ty}
    (h : (match some (T.key ty) with
      | some (.int _ _) | some .bool => true
      | _ => false) = true) :
    (T.key ty = .bool) ∨ (∃ s bw, T.key ty = .int s bw) := by
  cases hk : T.key ty with
  | bool => exact Or.inl rfl
  | int s bw => exact Or.inr ⟨s, bw, rfl⟩
  | _ => simp [hk] at h

theorem mem_close_nil (m : Ir.Mem) : m.close [] = m := by
  cases m with
  | mk bytes live thread =>
    change Ir.Mem.mk bytes (live.filter fun x => decide (x ∉ [])) thread = Ir.Mem.mk bytes live thread
    rw [List.filter_eq_self.mpr fun _ _ => decide_eq_true List.not_mem_nil]

def ArithBits (n : Nat) : Prop := n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64

theorem arithBits_of (bw : Ir.IntW) : ArithBits bw.bits := by
  cases bw <;> simp [ArithBits, Ir.IntW.bits]

theorem fits_word_inj {s : Bool} {n : Nat} {x y : Int} (hn : ArithBits n) (hx : (Ir.IT.mk s n).fits x = true)
    (hy : (Ir.IT.mk s n).fits y = true) (h : BitVec.ofInt 64 x = BitVec.ofInt 64 y) : x = y := by
  have := congrArg (fun v : BitVec 64 => (v.toNat : Int)) h
  simp only [BitVec.toNat_ofInt, Nat.reducePow, Int.cast_ofNat_Int] at this
  unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi at hx hy
  rcases hn with rfl | rfl | rfl | rfl <;> cases s <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, Bool.and_eq_true, decide_eq_true_eq, Nat.reduceSub,
      Int.reducePow] at hx hy <;> omega

theorem switchOuts_sound {bound : Nat} {ρ : SymEnv} {mk : Ir.Target → SymCond → Except Refusal IrSymOutcome} {e : SymExpr}
    {d : Ir.Target} {z : Int} :
    ∀ (cs : List (Int × Ir.Target)) (p : SymCond) (outs : List IrSymOutcome), evalSymCond ρ p = true → condMemLe bound p →
      exprMemLe bound e → (∀ q ∈ cs, (evalSymExpr ρ e = BitVec.ofInt 64 q.1) ↔ q.1 = z) →
      switchOuts mk e d p cs = .ok outs →
      ∃ io ∈ outs, ∃ jc, mk (((cs.find? (·.1 == z)).map (·.2)).getD d) jc = .ok io ∧ evalSymCond ρ jc = true ∧
        condMemLe bound jc
  | [], p, outs, hp, hpl, _, _, h => by
    unfold switchOuts at h
    cases hm : mk d p with
    | error e => rw [hm] at h; cases h
    | ok o =>
      rw [hm] at h; simp only [Except.map, Except.ok.injEq] at h; subst h
      exact ⟨o, List.mem_singleton_self _, p, hm, hp, hpl⟩
  | (c, t) :: r, p, outs, hp, hpl, hel, hinj, h => by
    have hc := hinj (c, t) List.mem_cons_self
    unfold switchOuts at h
    cases hm : mk t (normCond (simpAnd p (.cmp .eq .x e (.const (BitVec.ofInt 64 c))))) with
    | error _ => rw [hm] at h; simp [bind, Except.bind] at h
    | ok o =>
      rw [hm] at h
      cases hr : switchOuts mk e d (normCond (simpAnd p (.cmp .ne .x e (.const (BitVec.ofInt 64 c))))) r with
      | error _ => rw [hr] at h; simp [bind, Except.bind] at h
      | ok os =>
        rw [hr] at h; simp only [bind, Except.bind, Except.ok.injEq] at h; subst h
        by_cases hz : c = z
        · refine ⟨o, List.mem_cons_self, normCond (simpAnd p (.cmp .eq .x e (.const (BitVec.ofInt 64 c)))), ?_, ?_,
            condMemLe_testZero hpl hel⟩
          · rw [List.find?_cons_of_pos (by simpa using hz)]; exact hm
          · rw [eval_normCond, eval_simpAnd, hp]
            simp [evalSymCond, evalSymCmp, evalSymExpr, hc.mpr hz]
        · have hne : ¬ evalSymExpr ρ e = BitVec.ofInt 64 c := fun h => hz (hc.mp h)
          obtain ⟨io, hio, jc, hmk, hjc, hjl⟩ := switchOuts_sound r
            (normCond (simpAnd p (.cmp .ne .x e (.const (BitVec.ofInt 64 c))))) os
            (by rw [eval_normCond, eval_simpAnd, hp]; simp [evalSymCond, evalSymCmp, evalSymExpr, hne])
            (condMemLe_testZero hpl hel) hel (fun q hq => hinj q (List.mem_cons_of_mem _ hq)) hr
          refine ⟨io, List.mem_cons_of_mem _ hio, jc, ?_, hjc, hjl⟩
          rw [List.find?_cons_of_neg (by simpa using hz)]; exact hmk

theorem switchFits_sound {T : Ir.Types} {ρ : SymEnv} {arg : IrSymArg} {v : Ir.Val} {cs : List (Int × Ir.Target)}
    (hrel : IrArgRel T ρ arg v) (h : switchFits T arg cs = true) :
    ∀ q ∈ cs, (evalSymExpr ρ arg.expr = BitVec.ofInt 64 q.1) ↔ q.1 = v.toInt := by
  intro q hq
  cases hrel with
  | lit _ _ => cases h
  | typed hv =>
    rename_i ty e
    unfold switchFits at h
    unfold ValRep at hv
    change (evalSymExpr ρ e = BitVec.ofInt 64 q.1) ↔ q.1 = v.toInt
    cases hk : T.key ty <;> simp only [hk, Bool.false_eq_true] at h hv <;> cases v <;> first | exact hv.elim | skip
    · rename_i s bw z
      have hq' := List.all_eq_true.mp h q hq
      obtain ⟨hz, he⟩ := hv
      have hn : ArithBits bw.bits := arithBits_of bw
      rw [he]
      exact ⟨fun h => (fits_word_inj hn hz hq' h).symm, fun h => by rw [h]; rfl⟩
    · rename_i z
      have hq' := List.all_eq_true.mp h q hq
      obtain ⟨h0, h1, he⟩ := hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hq'
      rw [he]
      refine ⟨fun h => ?_, fun h => by rw [h]; rfl⟩
      have := congrArg (fun x : BitVec 64 => (x.toNat : Int)) h
      simp only [BitVec.toNat_ofInt, Nat.reducePow, Int.cast_ofNat_Int, Int.reducePow] at this hq' h1
      simp only [Ir.Val.toInt]
      omega

theorem runIrInsts_sound_term {W : Ir.World} {M : Ir.Module} {f : Ir.FnId} {blk : Ir.Bid}
    {blocks : Array Ir.Block} {L : Layout} {c : Code} {aTpl : A64.State}
    {b : Ir.Block} {pos : Nat} {irEnv : Ir.Env} {m : Ir.Mem}
    {symEnv : List (Ir.Vid × Ir.Ty × SymExpr)} {ρ : SymEnv}
    {path : SymCond} {writes : List SymWrite} {reads : List SymRead} {memId : Nat} {n : RunLen}
    {nonNegVars : List Nat} {outs : List IrSymOutcome} {endOut : Ir.End → Prop}
    (hbo : ∀ (bi : Nat) (b' : Ir.Block), blocks[bi]? = some b' →
      (b'.params.map Prod.fst).Nodup ∧
      (∀ p ∈ b'.params, isScalarTy M.tab.types p.2 = true) ∧
      (∀ inst ∈ b'.insts.toList,
        inst.op ≠ .slot ∧
        (inst.op ≠ .total .mulWide → match inst.ty with | some t => isScalarTy M.tab.types t = true | none => True) ∧
        (∀ u ∈ inst.tys, match u with | some t => (M.tab.types.key t).opaque = false | none => True)))
    (hblocks_eq : ∀ bi, blocks[bi]? = M.block? f bi)
    (hb : blocks[blk]? = some b)
    (hdrop : b.insts.toList.drop pos = [])
    (hrun : runIrInsts M f blk blocks nonNegVars [] pos symEnv path writes reads memId = .ok outs)
    (henv : IrEnvFindRel M.tab.types ρ irEnv symEnv)
    (henvLe : IrEnvMemLe memId symEnv)
    (hpath : evalSymCond ρ path = true)
    (hpathLe : condMemLe memId path)
    (hwOk : IrWritesOk memId writes)
    (hrOk : IrReadsOk memId reads)
    (hstep : MemIrStepOk L ρ writes reads)
    (hcd : IrWritesCodeDisj c ρ writes)
    (hrd : IrReadsFrameDisj L ρ reads)
    (hmOk : m.Ok) (hdisj : DisjointMem L m) (hcmt : CodeMatchesText c m)
    (hagree : MemAgree m { aTpl with mem := ρ.memAt memId })
    (hEnds : IrEndsInitN W M n ⟨[⟨f, blk, pos, irEnv, [], .none⟩], m⟩ endOut) :
    ∃ io ∈ outs, IrSymRunRes W M f L c aTpl ρ memId n endOut io := by
  have hbM : M.block? f blk = some b := by rw [← hblocks_eq]; exact hb
  have hst : ∀ ch, Ir.step W.toFixed M ch ⟨[⟨f, blk, pos, irEnv, [], .none⟩], m⟩ =
      Ir.stepTerm W.toFixed M ⟨f, blk, pos, irEnv, [], .none⟩ [] m b.term :=
    fun ch => step_term_eq hbM hdrop
  unfold runIrInsts at hrun
  simp only [hb, bind, Except.bind] at hrun
  cases ht : b.term with
  | ret oOpt =>
    rw [ht] at hrun
    cases oOpt with
    | none =>
      dsimp only at hrun
      cases hrt : (M.head? f).bind (·.ret) with
      | some _ => rw [hrt] at hrun; cases hrun
      | none =>
        rw [hrt] at hrun
        simp only [Option.isSome_none, Bool.false_eq_true, ite_false, Except.ok.injEq] at hrun; subst hrun
        have heq := irEndsInitN_step_fin hEnds (fun ch => by
          rw [hst ch, ht]; dsimp only [Ir.stepTerm, Option.map])
        have heq' : endOut (.ret none m) := by rwa [mem_close_nil] at heq
        refine ⟨_, List.mem_singleton_self _, .ret ρ none none m rfl rfl (fun _ _ => rfl)
          hpath rfl heq' hrt.symm trivial hstep (fun w hw => (hwOk.2 w hw).1) hcd hrd
          (by rw [hwOk.symWriteIr_eq]) hmOk hdisj hcmt (by rwa [hwOk.1])⟩
    | some o =>
      dsimp only at hrun
      cases hretTy : (M.head? f).bind (·.ret) with
      | none => rw [hretTy] at hrun; cases hrun
      | some rty =>
        rw [hretTy] at hrun
        cases ho : irOpndSym M symEnv o with
        | none => rw [ho] at hrun; cases hrun
        | some arg =>
          rw [ho] at hrun; dsimp only at hrun
          by_cases hm : argMatchesTy M.tab.types rty arg = true
          · rw [show (!argMatchesTy M.tab.types rty arg) = false by rw [hm]; rfl] at hrun
            simp only [Bool.false_eq_true, ite_false, Except.ok.injEq] at hrun; subst hrun
            have heq := irEndsInitN_step_fin hEnds (fun ch => by
              rw [hst ch, ht]; dsimp only [Ir.stepTerm, Option.map])
            have heq' : endOut (.ret (some (Ir.opnd W.toFixed M.tab irEnv o)) m) := by
              rwa [mem_close_nil] at heq
            have hvr := argMatchesTy_sound (irOpndSym_sound_find (F := W.toFixed) henv ho) hm
            refine ⟨_, List.mem_singleton_self _,
              .ret ρ (some (rty, simpConst arg.expr)) (some (Ir.opnd W.toFixed M.tab irEnv o)) m
                rfl rfl (fun _ _ => rfl) hpath rfl heq' hretTy.symm (by dsimp only; rwa [eval_simpConst])
                hstep (fun w hw => (hwOk.2 w hw).1) hcd hrd
                (by rw [hwOk.symWriteIr_eq]) hmOk hdisj hcmt (by rwa [hwOk.1])⟩
          · rw [show (!argMatchesTy M.tab.types rty arg) = true by
              cases h : argMatchesTy M.tab.types rty arg <;> simp_all] at hrun
            simp at hrun
  | br tgt =>
    rw [ht] at hrun; dsimp only at hrun
    cases htb : blocks[tgt.blk]? with
    | none => rw [htb] at hrun; cases hrun
    | some tb =>
      rw [htb] at hrun; dsimp only at hrun
      by_cases hl : (tb.params.length != tgt.args.length) = true
      · rw [ite_eq_left hl] at hrun; cases hrun
      · rw [ite_eq_right hl] at hrun
        have hlen : tb.params.length = tgt.args.length := by
          cases h : (tb.params.length == tgt.args.length)
          · simp [bne, h] at hl
          · exact eq_of_beq h
        rw [← ht] at hrun
        cases hgo : goJumpArgs M blk b.term symEnv (tb.params.zip tgt.args) with
        | error _ => rw [hgo] at hrun; cases hrun
        | ok xs =>
          rw [hgo] at hrun; simp only [Except.ok.injEq] at hrun; subst hrun
          have htbM : M.block? f tgt.blk = some tb := by rw [← hblocks_eq]; exact htb
          have hnd := (hbo tgt.blk tb htb).1
          have ⟨_, hargs⟩ := goJumpArgs_sound_find (F := W.toFixed) henv hlen hnd hgo
          have ⟨n', hn_eq, hnext⟩ := irEndsInitN_step_jump
            (s1 := ⟨[⟨f, tgt.blk, 0, Ir.bind tb.params (tgt.args.map (Ir.opnd W.toFixed M.tab irEnv)) irEnv, [], .none⟩], m⟩)
            hEnds (fun ch => by rw [hst ch, ht]; dsimp only [Ir.stepTerm, Ir.jump]; rw [htbM])
          refine ⟨_, List.mem_singleton_self _,
            .jump ρ tgt.blk xs (Ir.bind tb.params (tgt.args.map (Ir.opnd W.toFixed M.tab irEnv)) irEnv) m
              rfl rfl (fun _ _ => rfl) hpath rfl hargs ⟨n', hn_eq, hnext⟩
              hstep (fun w hw => (hwOk.2 w hw).1) hcd hrd
              (by rw [hwOk.symWriteIr_eq]) hmOk hdisj hcmt (by rwa [hwOk.1])
              (irJumpLe_of hwOk hrOk (goJumpArgs_memLe henvLe hgo) hpathLe)⟩
  | cbr cond t f_ =>
    rw [ht] at hrun; dsimp only at hrun
    cases hc : irOpndSym M symEnv cond with
    | none => rw [hc] at hrun; cases hrun
    | some carg =>
      rw [hc] at hrun; dsimp only at hrun
      split at hrun
      · cases hrun
      · rename_i hsc_not
        have hcond_rel := (irOpndSym_sound_find (F := W.toFixed) henv hc).expr_val_toInt_word
        rw [← ht] at hrun
        have hmk : ∀ (tgt : Ir.Target) (jc : SymCond) (out : IrSymOutcome),
            (match blocks[tgt.blk]? with
              | none => Except.error (Refusal.badBranchTarget blk 0#64 (BitVec.ofNat 64 tgt.blk))
              | some tb =>
                if tb.params.length != tgt.args.length then .error (.unsupportedIrTerm blk b.term)
                else (goJumpArgs M blk b.term symEnv (tb.params.zip tgt.args)).map
                  (fun xs => ({ cond := jc, writes := writes, reads := reads, end_ := .jump tgt.blk xs } : IrSymOutcome))) = .ok out →
            evalSymCond ρ jc = true → condMemLe memId jc →
            (if (Ir.opnd W.toFixed M.tab irEnv cond).isTrue then t else f_) = tgt →
            IrSymRunRes W M f L c aTpl ρ memId n endOut out := by
          intro tgt jc out hmj hjc hjl hbr
          cases htb : blocks[tgt.blk]? with
          | none => rw [htb] at hmj; cases hmj
          | some tb =>
            rw [htb] at hmj; dsimp only at hmj
            by_cases hl : (tb.params.length != tgt.args.length) = true
            · rw [ite_eq_left hl] at hmj; cases hmj
            · rw [ite_eq_right hl] at hmj
              have hlen : tb.params.length = tgt.args.length := by
                cases h : (tb.params.length == tgt.args.length)
                · simp [bne, h] at hl
                · exact eq_of_beq h
              cases hgo : goJumpArgs M blk b.term symEnv (tb.params.zip tgt.args) with
              | error _ => rw [hgo] at hmj; cases hmj
              | ok xs =>
                rw [hgo] at hmj; simp only [Except.map, Except.ok.injEq] at hmj; subst hmj
                have htbM : M.block? f tgt.blk = some tb := by rw [← hblocks_eq]; exact htb
                have hnd := (hbo tgt.blk tb htb).1
                have ⟨_, hargs⟩ := goJumpArgs_sound_find (F := W.toFixed) henv hlen hnd hgo
                have ⟨n', hn_eq, hnext⟩ := irEndsInitN_step_jump
                  (s1 := ⟨[⟨f, tgt.blk, 0, Ir.bind tb.params (tgt.args.map (Ir.opnd W.toFixed M.tab irEnv)) irEnv, [], .none⟩], m⟩)
                  hEnds (fun ch => by
                    rw [hst ch, ht]
                    dsimp only [Ir.stepTerm]
                    rw [hbr]
                    dsimp only [Ir.jump]; rw [htbM])
                exact .jump ρ tgt.blk xs (Ir.bind tb.params (tgt.args.map (Ir.opnd W.toFixed M.tab irEnv)) irEnv) m
                  rfl rfl (fun _ _ => rfl) hjc rfl hargs ⟨n', hn_eq, hnext⟩
                  hstep (fun w hw => (hwOk.2 w hw).1) hcd hrd
                  (by rw [hwOk.symWriteIr_eq]) hmOk hdisj hcmt (by rwa [hwOk.1])
                  (irJumpLe_of hwOk hrOk (goJumpArgs_memLe henvLe hgo) hjl)
        have hunfold_cbr : ∀ {j1r j2r : Except Refusal IrSymOutcome},
            (do let j1 ← j1r; let j2 ← j2r; Except.ok [j1, j2]) = Except.ok outs →
            ∃ j1 j2, j1r = .ok j1 ∧ j2r = .ok j2 ∧ outs = [j1, j2] := by
          intro j1r j2r hh
          cases j1r with
          | error e => simp [bind, Except.bind] at hh
          | ok j1 =>
            cases j2r with
            | error e => simp [bind, Except.bind] at hh
            | ok j2 =>
              simp only [bind, Except.bind, Except.ok.injEq] at hh
              exact ⟨j1, j2, rfl, rfl, hh.symm⟩
        obtain ⟨j1, j2, hj1, hj2, houts⟩ := hunfold_cbr hrun
        subst houts
        by_cases htr : (Ir.opnd W.toFixed M.tab irEnv cond).isTrue = true
        · have hne : evalSymExpr ρ carg.expr ≠ 0#64 := by
            have := hcond_rel.2.symm.trans htr
            simpa [bne] using this
          have hjc : evalSymCond ρ (normCond (simpAnd path (.cmp .ne .x carg.expr (.const 0#64)))) = true := by
            rw [eval_normCond, eval_simpAnd, hpath]
            simp [evalSymCond, evalSymCmp, evalSymExpr, hne]
          exact ⟨j1, by simp, hmk t _ j1 hj1 hjc (condMemLe_testZero hpathLe (irOpndSym_memLe henvLe hc)) (by simp [htr])⟩
        · have hf_is : (Ir.opnd W.toFixed M.tab irEnv cond).isTrue = false := by
            cases h : (Ir.opnd W.toFixed M.tab irEnv cond).isTrue <;> simp_all
          have heq0 : evalSymExpr ρ carg.expr = 0#64 := by
            have := hcond_rel.2.symm.trans hf_is
            simpa [bne] using this
          have hjc : evalSymCond ρ (normCond (simpAnd path (.cmp .eq .x carg.expr (.const 0#64)))) = true := by
            rw [eval_normCond, eval_simpAnd, hpath]
            simp [evalSymCond, evalSymCmp, evalSymExpr, heq0]
          exact ⟨j2, by simp, hmk f_ _ j2 hj2 hjc (condMemLe_testZero hpathLe (irOpndSym_memLe henvLe hc)) (by simp [hf_is])⟩
  | unreachable =>
    rw [ht] at hrun; simp only [Except.ok.injEq] at hrun; subst hrun
    have heq := irEndsInitN_step_fin hEnds (fun ch => by rw [hst ch, ht]; rfl)
    exact ⟨_, List.mem_singleton_self _, .wrong .unreachable heq⟩
  | switch cond cs d =>
    rw [ht] at hrun; dsimp only at hrun
    cases hc : irOpndSym M symEnv cond with
    | none => rw [hc] at hrun; cases hrun
    | some carg =>
      rw [hc] at hrun; dsimp only at hrun
      split at hrun
      rotate_left
      · cases hrun
      rename_i hfit
      obtain ⟨io, hio, jc, hmj, hjc, hjl⟩ := switchOuts_sound cs path outs hpath hpathLe (irOpndSym_memLe henvLe hc)
        (switchFits_sound (irOpndSym_sound_find (F := W.toFixed) henv hc) hfit) hrun
      refine ⟨io, hio, ?_⟩
      generalize hbr : ((cs.find? (·.1 == (Ir.opnd W.toFixed M.tab irEnv cond).toInt)).map (·.2)).getD d = tgt at hmj
      unfold jumpOut at hmj
      cases htb : blocks[tgt.blk]? with
      | none => rw [htb] at hmj; cases hmj
      | some tb =>
        rw [htb] at hmj; dsimp only at hmj
        by_cases hl : (tb.params.length != tgt.args.length) = true
        · rw [ite_eq_left hl] at hmj; cases hmj
        · rw [ite_eq_right hl] at hmj
          have hlen : tb.params.length = tgt.args.length := by
            cases h : (tb.params.length == tgt.args.length)
            · simp [bne, h] at hl
            · exact eq_of_beq h
          cases hgo : goJumpArgs M blk (.switch cond cs d) symEnv (tb.params.zip tgt.args) with
          | error _ => rw [hgo] at hmj; cases hmj
          | ok xs =>
            rw [hgo] at hmj; simp only [Except.map, Except.ok.injEq] at hmj; subst hmj
            have htbM : M.block? f tgt.blk = some tb := by rw [← hblocks_eq]; exact htb
            have hnd := (hbo tgt.blk tb htb).1
            have ⟨_, hargs⟩ := goJumpArgs_sound_find (F := W.toFixed) henv hlen hnd hgo
            have ⟨n', hn_eq, hnext⟩ := irEndsInitN_step_jump
              (s1 := ⟨[⟨f, tgt.blk, 0, Ir.bind tb.params (tgt.args.map (Ir.opnd W.toFixed M.tab irEnv)) irEnv, [], .none⟩], m⟩)
              hEnds (fun ch => by
                rw [hst ch, ht]
                dsimp only [Ir.stepTerm]
                rw [hbr]
                dsimp only [Ir.jump]; rw [htbM])
            exact .jump ρ tgt.blk xs (Ir.bind tb.params (tgt.args.map (Ir.opnd W.toFixed M.tab irEnv)) irEnv) m
              rfl rfl (fun _ _ => rfl) hjc rfl hargs ⟨n', hn_eq, hnext⟩
              hstep (fun w hw => (hwOk.2 w hw).1) hcd hrd
              (by rw [hwOk.symWriteIr_eq]) hmOk hdisj hcmt (by rwa [hwOk.1])
              (irJumpLe_of hwOk hrOk (goJumpArgs_memLe henvLe hgo) hjl)

theorem total_narrow_bit_sound {T : Ir.Types} {ρ : SymEnv} {ty : Ir.Ty}
    {s : Bool} {bw : Ir.IntW} {a b : Ir.Val} {ea eb : SymExpr}
    (hk : T.key ty = .int s bw) (hlt : bw.bits < 32)
    (ha : ValRep T ty a (evalSymExpr ρ ea)) (hb : ValRep T ty b (evalSymExpr ρ eb))
    (op : Ir.Total) (sop : SymBin)
    (hpair : (op = .and ∧ sop = .and) ∨ (op = .or ∧ sop = .or) ∨ (op = .xor ∧ sop = .xor)) :
    ValRep T ty (op.run T ty ty a b)
      (evalSymExpr ρ (canonizeIrInt (some (T.key ty)) (.bin sop .w ea eb))) := by
  have hpos : 0 < bw.bits := by cases bw <;> decide
  have hle64 : bw.bits ≤ 64 := by omega
  have hrepa := valRep_rep_eq hk ha
  have hrepb := valRep_rep_eq hk hb
  have hbw_w : ((evalSymExpr ρ ea).toNat % 2 ^ bw.bits) = (Ir.IT.mk s bw.bits).rep a.toInt := by
    have := it_rep_mod_bv s bw.bits hle64 a.toInt
    have hta := valRep_toInt_eq ha
    rw [hk] at hta
    cases s
    · rw [hta]
      exact (it_rep_nat false bw.bits (evalSymExpr ρ ea).toNat).symm
    · rw [hta, BitVec.ofInt_toInt] at this
      rw [hta]; exact this
  have hbw_b : ((evalSymExpr ρ eb).toNat % 2 ^ bw.bits) = (Ir.IT.mk s bw.bits).rep b.toInt := by
    have := it_rep_mod_bv s bw.bits hle64 b.toInt
    have htb := valRep_toInt_eq hb
    rw [hk] at htb
    cases s
    · rw [htb]
      exact (it_rep_nat false bw.bits (evalSymExpr ρ eb).toNat).symm
    · rw [htb, BitVec.ofInt_toInt] at this
      rw [htb]; exact this
  let nOp : Nat → Nat → Nat := match op with | .and => Nat.land | .or => Nat.lor | _ => Nat.xor
  have hrun_eq : op.run T ty ty a b =
      .int ((Ir.IT.mk s bw.bits).wrap (nOp ((Ir.IT.mk s bw.bits).rep a.toInt) ((Ir.IT.mk s bw.bits).rep b.toInt))) := by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [Ir.Total.run, Ir.Total.int, Ir.Key.it, Ir.Key.val, hk, nOp]
    · simp only [Ir.Total.run, Ir.Total.int, Ir.Key.it, Ir.Key.val, hk, nOp]
    · simp only [Ir.Total.run, Ir.Total.int, Ir.Key.it, Ir.Key.val, hk, nOp]
  have hsw_eq : (evalSymExpr ρ (.bin sop .w ea eb)).setWidth bw.bits =
      BitVec.ofNat bw.bits (nOp ((Ir.IT.mk s bw.bits).rep a.toInt) ((Ir.IT.mk s bw.bits).rep b.toInt)) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hi32 : i < 32 := by omega
    have hi64 : i < 64 := by omega
    rw [BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and, BitVec.getLsbD_ofNat]
    have htest_mod : ∀ (x : Nat), (x % 2 ^ bw.bits).testBit i = x.testBit i := by
      intro x; rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]
    have hland : ∀ x y : Nat, (Nat.land x y).testBit i = (x.testBit i && y.testBit i) := fun x y => by
      change (x &&& y).testBit i = _; exact Nat.testBit_and x y i
    have hlor : ∀ x y : Nat, (Nat.lor x y).testBit i = (x.testBit i || y.testBit i) := fun x y => by
      change (x ||| y).testBit i = _; exact Nat.testBit_or x y i
    have hxor : ∀ x y : Nat, (Nat.xor x y).testBit i = (x.testBit i != y.testBit i) := fun x y => by
      change (x ^^^ y).testBit i = _; exact Nat.testBit_xor x y i
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [evalSymExpr, evalSymBin, A64.State.maskWidth, nOp, ← hbw_w, ← hbw_b, hland, htest_mod,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_and, decide_eq_true hi64, decide_eq_true hi32,
        decide_eq_true hi, Bool.true_and]
      rfl
    · simp only [evalSymExpr, evalSymBin, A64.State.maskWidth, nOp, ← hbw_w, ← hbw_b, hlor, htest_mod,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_or, decide_eq_true hi64, decide_eq_true hi32,
        decide_eq_true hi, Bool.true_and]
      rfl
    · simp only [evalSymExpr, evalSymBin, A64.State.maskWidth, nOp, ← hbw_w, ← hbw_b, hxor, htest_mod,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, decide_eq_true hi64, decide_eq_true hi32,
        decide_eq_true hi, Bool.true_and]
      rfl
  rw [hrun_eq]
  have hfit := int_wrap_fits (Ir.IT.mk s bw.bits) hpos (nOp ((Ir.IT.mk s bw.bits).rep a.toInt) ((Ir.IT.mk s bw.bits).rep b.toInt))
  have hwrap_bv : (BitVec.ofInt 64 ((Ir.IT.mk s bw.bits).wrap
      (nOp ((Ir.IT.mk s bw.bits).rep a.toInt) ((Ir.IT.mk s bw.bits).rep b.toInt)))).setWidth bw.bits =
      BitVec.ofNat bw.bits (nOp ((Ir.IT.mk s bw.bits).rep a.toInt) ((Ir.IT.mk s bw.bits).rep b.toInt)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have h1 := it_rep_mod_bv s bw.bits hle64
      ((Ir.IT.mk s bw.bits).wrap (nOp ((Ir.IT.mk s bw.bits).rep a.toInt) ((Ir.IT.mk s bw.bits).rep b.toInt)))
    rw [BitVec.toNat_ofInt]
    exact h1.trans (by rw [it_rep_wrap, it_rep_nat])
  have hcanon_eq : evalSymExpr ρ (canonizeIrInt (some (T.key ty)) (.bin sop .w ea eb)) =
      BitVec.ofInt 64 ((Ir.IT.mk s bw.bits).wrap
        (nOp ((Ir.IT.mk s bw.bits).rep a.toInt) ((Ir.IT.mk s bw.bits).rep b.toInt))) := by
    unfold canonizeIrInt; rw [hk]
    have h64 : bw.bits < 64 := by omega
    cases s
    · simp only [h64, ite_true, evalSymExpr, evalSymUn, A64.State.maskWidth, zextBv,
        show ¬(bw.bits ≥ 64) by omega, ite_false]
      change ((evalSymExpr ρ (.bin sop .w ea eb)).setWidth bw.bits).setWidth 64 = _
      rw [hsw_eq, ← hwrap_bv]
      have hvr0 : ValRep T ty (.int ((Ir.IT.mk false bw.bits).wrap
          (nOp ((Ir.IT.mk false bw.bits).rep a.toInt) ((Ir.IT.mk false bw.bits).rep b.toInt))))
          (BitVec.ofInt 64 ((Ir.IT.mk false bw.bits).wrap
            (nOp ((Ir.IT.mk false bw.bits).rep a.toInt) ((Ir.IT.mk false bw.bits).rep b.toInt)))) := by
        unfold ValRep; rw [hk]; exact ⟨hfit, rfl⟩
      have hze := valRep_int_zext_eq T ty bw _ _ hk h64 hvr0
      simpa [zextBv, show ¬(bw.bits ≥ 64) by omega] using hze
    · simp only [h64, ite_true, evalSymExpr, evalSymUn, A64.State.maskWidth, sextBv,
        show ¬(bw.bits ≥ 64) by omega, ite_false]
      change ((evalSymExpr ρ (.bin sop .w ea eb)).setWidth bw.bits).signExtend 64 = _
      rw [hsw_eq, ← hwrap_bv]
      have hvr0 : ValRep T ty (.int ((Ir.IT.mk true bw.bits).wrap
          (nOp ((Ir.IT.mk true bw.bits).rep a.toInt) ((Ir.IT.mk true bw.bits).rep b.toInt))))
          (BitVec.ofInt 64 ((Ir.IT.mk true bw.bits).wrap
            (nOp ((Ir.IT.mk true bw.bits).rep a.toInt) ((Ir.IT.mk true bw.bits).rep b.toInt)))) := by
        unfold ValRep; rw [hk]; exact ⟨hfit, rfl⟩
      have hse := valRep_int_sext_eq T ty bw _ _ hk h64 hvr0
      simpa [sextBv, show ¬(bw.bits ≥ 64) by omega] using hse
  rw [hcanon_eq]
  unfold ValRep; rw [hk]; exact ⟨hfit, rfl⟩

theorem wd_of_intw {k : Ir.Key} {s : Bool} {bw : Ir.IntW}
    (hk : k = .int s bw) (h3264 : bw = .w32 ∨ bw = .w64 ∨ bw = .size) :
    (match some k with
      | some (.int _ .w64) | some (.int _ .size) | some (.ref _ _) | some (.ptr _ _) => A64.Width.x
      | _ => A64.Width.w) = (match bw with | .w32 => .w | _ => .x) := by
  subst hk; rcases h3264 with rfl | rfl | rfl <;> rfl

end A64Leaf
