import PtxLeaf.Block
import Ir.Run
set_option autoImplicit false

namespace PtxLeaf

open Ptx (keep Reg SReg Instr Opnd Func Stmt)

structure Link (c : Cx) (M : Ir.Module) (f : Nat) : Prop where
  tab : c.K.T = M.tab.types
  body : M.body? f = some c.blocks
  ty : ∀ x t, c.K.ty x = some t → M.tyOf f x = some t
  good : c.body = true

def Rho.at (ρ : Rho) (env : Ir.Env) : Rho := { ρ with env := env }

inductive Sim (c : Cx) (s0 : Ptx.State) (f : Nat) (ρ0 : Rho) : Ir.State → Ptx.State → Prop
  | mk {fr : Ir.Frame} {m : Ir.Mem} {s : Ptx.State} {y : Sy} {b : Ir.Block} : fr.fn = f → fr.slots = [] → c.blocks[fr.blk]? = some b →
      c.run b.term (b.insts.toList.drop fr.pos) y = true → Rel c s0 (ρ0.at fr.env) m s y → Sim c s0 f ρ0 ⟨[fr], m⟩ s

def Tidy (M : Ir.Module) (F : Ir.Fixed) (st : Ir.State) : Prop :=
  ∀ fr, st.frames.head? = some fr → fr.Fine M ∧ ∀ b i, M.block? fr.fn fr.blk = some b → b.insts[fr.pos]? = some i →
    Even M.tab.types i (i.args.map (Ir.opnd F M.tab fr.env)) ∧ Calm F M.tab.types i (i.args.map (Ir.opnd F M.tab fr.env)) ∧
      Level M.tab.types i (i.args.map (Ir.opnd F M.tab fr.env))

variable {F : Ir.Fixed} {B : Ir.Tables} {ρ : Rho} {c : Cx} {s0 s : Ptx.State} {m : Ir.Mem} {y : Sy} {e : Ptx.Env}

theorem anyArg_ok {n : Nat} {o : Ir.Opnd} {x : E} (ht : c.K.T = B.types) (h : c.anyArg n o = some x) :
    x.eval ρ = keep n (wordOf (Ir.opnd F B ρ.env o)) := by
  cases o with
  | val v => cases h; rfl
  | int z t =>
    simp only [Cx.anyArg] at h
    split at h
    · rename_i hl
      cases h
      cases t with
      | none => rfl
      | some t =>
        simp only [Kit.litInt] at hl
        split at hl
        · rename_i hk
          simp only [Ir.opnd]
          rw [← ht, hk]; rfl
        · cases hl
    · split at h
      · rename_i hl
        cases h
        rw [Bool.and_eq_true] at hl
        obtain ⟨hl, hz⟩ := hl
        have hz' : z = 0 ∨ z = 1 := by simpa using hz
        cases t with
        | none => rcases hz' with rfl | rfl <;> rfl
        | some t =>
          simp only [Kit.litBool, beq_iff_eq] at hl
          simp only [Ir.opnd]
          rw [← ht, hl]
          rcases hz' with rfl | rfl <;> rfl
      · cases h
  | float w b => cases h; rfl
  | _ => cases h

theorem bind_val (f : Ir.Opnd → Ir.Val) (x : Nat) : ∀ (ps : List (Ir.Vid × Ir.Ty)) (as : List Ir.Opnd) (env : Ir.Env),
    (Ir.bind ps (as.map f) env).val x = match Cx.argOf ps as x with | some o => f o | none => env.val x
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | (p, t) :: ps, a :: as, env => by
    show (Ir.bind ps (as.map f) (env.insert p (f a))).val x = _
    rw [bind_val f x ps as, Cx.argOf]
    cases h : Cx.argOf ps as x with
    | some o => rfl
    | none =>
      simp only
      rw [val_insert]
      by_cases hp : p = x
      · rw [ite_eq_left hp, ite_eq_left hp]
      · rw [ite_eq_right hp, ite_eq_right hp]

theorem argOf_none {x : Nat} : ∀ {ps : List (Ir.Vid × Ir.Ty)} {as : List Ir.Opnd}, x ∉ ps.map (·.1) → Cx.argOf ps as x = none
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | (p, _) :: ps, a :: as, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [Cx.argOf, argOf_none (as := as) h.2]
    rw [ite_eq_right (Ne.symm h.1)]

theorem edge_ok {f : Nat} {M : Ir.Module} {t : Ir.Target} (L : Link c M f) (h : Rel c s0 ρ m s y) (k : c.edge y t = true) :
    ∃ b u z, c.blocks[t.blk]? = some b ∧ Solo e s u ∧
      Rel c s0 (ρ.at (Ir.bind b.params (t.args.map (Ir.opnd F M.tab ρ.env)) ρ.env)) m u z ∧ c.run b.term b.insts.toList z = true := by
  unfold Cx.edge at k
  split at k
  · rename_i z b hz hb
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at k
    obtain ⟨⟨⟨⟨⟨k1, k2⟩, _⟩, k5⟩, k6⟩, k4⟩ := k
    have k5 := of_decide_eq_true k5
    obtain ⟨u, u1, u2⟩ := h.go (e := e) hz
    have hbk : c.block t.blk = true := by
      have := L.good
      unfold Cx.body at this
      rw [List.all_eq_true] at this
      have hlt : t.blk < c.blocks.size := by
        rw [Array.getElem?_eq_some_iff] at hb
        exact hb.1
      have := this t.blk (List.mem_range.mpr hlt)
      rw [k1] at this
      simpa using this
    unfold Cx.block at hbk
    rw [k2, hb] at hbk
    simp only [Bool.and_eq_true] at hbk
    obtain ⟨hl, hr⟩ := hbk
    split at hl
    · rename_i l hlab
      have st := label_step (e := e) (s := u) (l := l) u2.code (by rw [u2.holds.pc]; exact hlab)
      refine ⟨b, u.advance, _, hb, u1.trans (.one st), ?_, hr⟩
      have hsm : Same u u.advance := Same.go u _
      have hout : ∀ p ∈ b.params, ∀ q ∈ c.slots, q.2.uses p.1 = false := fun p hp q hq => by simpa using k6 p hp q hq
      refine ⟨u2.fn, u2.kept.same hsm, u2.fixed, ⟨congrArg (· + 1) u2.holds.pc, fun r x hx => ?_, fun a b hab => (by cases hab), fun q x hx => ?_⟩, u2.mem, u2.ok, u2.live⟩
      have hk := k4 _ hx
      simp only at hk
      split at hk
      · rename_i x' hsub
        have h1 := holds_reg u2.holds hk
        rw [norm_eq u2.holds.eqs] at h1
        show u.reg r = _
        rw [h1]
        congr 1
        refine E.subst_ok (ρ := ρ) (e' := Ir.bind b.params (t.args.map (Ir.opnd F M.tab ρ.env)) ρ.env) (fun v n w hw => ?_) hsub
        rw [bind_val]
        split at hw
        · rename_i o ho
          rw [ho]
          exact anyArg_ok L.tab hw
        · rename_i ho
          rw [ho]
          cases hw; rfl
      · cases hk
      · have h1 := u2.holds.slots q x (by rw [k5]; exact hx)
        have h2 : x.eval (ρ.at (Ir.bind b.params (t.args.map (Ir.opnd F M.tab ρ.env)) ρ.env)) = x.eval ρ :=
          E.eval_only fun v hv => by
            have hn : v ∉ b.params.map (·.1) := fun hp => by
              obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hp
              rw [hout p hp' _ hx] at hv; cases hv
            rw [bind_val, argOf_none hn]
        rw [h2]; exact h1
    · cases hl
  · cases k

theorem branch_ok {x : E} {a b : Sy} (h : Rel c s0 ρ m s y) (k : c.branch y x = some (a, b)) :
    ∃ u, Solo e s u ∧ Rel c s0 ρ m u (if x.eval ρ = 0#64 then b else a) := by
  unfold Cx.branch at k
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k
  obtain ⟨z, hz, k⟩ := k
  obtain ⟨u, u1, u2⟩ := h.go (e := e) hz
  split at k
  · rename_i g l hb
    simp only [Option.bind_eq_some_iff] at k
    obtain ⟨t, ht, k⟩ := k
    split at k
    · rename_i hc
      rw [Bool.and_eq_true] at hc
      have hp := pred_of u2.holds hc.2
      rw [norm_eq u2.holds.eqs] at hp
      have st := guard_step (e := e) u2.code (by rw [u2.holds.pc]; exact hb) hc.1 hp ht
      refine ⟨_, u1.trans (.one st), ?_⟩
      have ha : Rel c s0 ρ m (u.goto t) { z with pc := t } := u2.same (Same.go u _) (goto_holds u2.holds t)
      have hb : Rel c s0 ρ m u.advance { z with pc := z.pc + 1 } :=
        u2.same (Same.go u _) ⟨congrArg (· + 1) u2.holds.pc, u2.holds.regs, u2.holds.eqs, u2.holds.slots⟩
      by_cases h0 : x.eval ρ = 0#64 <;> cases hg : g.neg <;> simp only [hg, Bool.false_eq_true, ite_false, ite_true, Option.some.injEq, Prod.mk.injEq] at k <;>
        obtain ⟨rfl, rfl⟩ := k <;> simp [h0, ha, hb]
    · cases k
  · cases k

theorem scrut_ok {o : Ir.Opnd} {b : Bool} {w : Ir.IntW} {x : E} (h : Seen c.K B ρ o.uses) (k : c.scrut o = some (b, w, x)) :
    ∃ v, Ir.opnd F B ρ.env o = .int v ∧ (Ir.IT.mk b w.bits).fits v = true ∧ x.eval ρ = W (regW w.bits) v := by
  cases o with
  | val v =>
    simp only [Cx.scrut] at k
    split at k
    · rename_i s' w' hk
      cases k
      exact intArg_ok (F := F) (o := .val v) h (by simp [Kit.intArg, hk])
    · cases k
  | int z t =>
    simp only [Cx.scrut, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at k
    obtain ⟨hz, rfl, rfl, rfl⟩ := k
    exact intArg_ok (F := F) (s := true) (w := .w64) (o := .int z t) h (by
      exact ite_eq_left hz)
  | _ => cases k

theorem cases_ok {b : Bool} {w : Ir.IntW} {x : E} {d : Ir.Target} {v : Int} (hv : (Ir.IT.mk b w.bits).fits v = true) (hx : x.eval ρ = W (regW w.bits) v) :
    ∀ {cs : List (Int × Ir.Target)} {s : Ptx.State} {y : Sy}, Rel c s0 ρ m s y → c.cases b w x d cs y = true →
      ∃ u z, Solo e s u ∧ Rel c s0 ρ m u z ∧ c.edge z (((cs.find? (·.1 == v)).map (·.2)).getD d) = true
  | [], s, y, h, k => ⟨s, y, .here s, h, k⟩
  | (z, t) :: cs, s, y, h, k => by
    unfold Cx.cases at k
    simp only [Bool.and_eq_true] at k
    obtain ⟨hz, k⟩ := k
    have he : (mkCmp .eq (regW w.bits) x (.k (W (regW w.bits) z))).eval ρ = bit (decide (v = z)) := by
      rw [mkCmp_ok, hx]
      exact congrArg bit (sign_of hv hz).2.2
    have pass : v ≠ z → ((z, t) :: cs).find? (·.1 == v) = cs.find? (·.1 == v) := fun hn => by
      rw [List.find?_cons_of_neg]; simpa using Ne.symm hn
    have hit : v = z → ((z, t) :: cs).find? (·.1 == v) = some (z, t) := fun hn => by
      rw [List.find?_cons_of_pos]; simpa using hn.symm
    split at k
    · rename_i h0
      rw [h0] at he
      have hn : v ≠ z := fun hc => by
        rw [decide_eq_true hc] at he
        have he' : (0#64 : BitVec 64) = bit true := he
        exact absurd he' (by decide)
      rw [pass hn]
      exact cases_ok hv hx h k
    · split at k
      · rename_i h1
        rw [h1] at he
        have hn : v = z := by
          by_cases hc : v = z
          · exact hc
          · rw [decide_eq_false hc] at he
            have he' : (1#64 : BitVec 64) = bit false := he
            exact absurd he' (by decide)
        rw [hit hn]
        exact ⟨s, y, .here s, h, k⟩
      · split at k
        · rename_i a b' hb
          rw [Bool.and_eq_true] at k
          obtain ⟨u, u1, u2⟩ := branch_ok (e := e) h hb
          rw [he] at u2
          by_cases hc : v = z
          · rw [decide_eq_true hc] at u2
            rw [hit hc]
            exact ⟨u, a, u1, u2, k.1⟩
          · rw [decide_eq_false hc] at u2
            rw [pass hc]
            obtain ⟨u', z', p1, p2, p3⟩ := cases_ok hv hx u2 k.2
            exact ⟨u', z', u1.trans p1, p2, p3⟩
        · cases k

def Result (c : Cx) (e : Ptx.Env) (s0 s : Ptx.State) (ρ0 : Rho) : Ir.End → Prop
  | .ret v m => ∃ u, Solo e s u ∧ u.fetch = some (.instr none .ret) ∧ MemRel s0.glob m u.glob ∧ u.callers = s0.callers ∧
      ∀ w, v = some w → ∃ t name, c.ret = some (t, name) ∧ RetIn c.K.T u name t w
  | .trap k site m => ∃ env u z n, Solo e s u ∧ Rel c s0 (ρ0.at env) m u z ∧ c.fail z.pc = c.mark site n ∧ kindOf n = k ∧ (c.known z && (c.mark site n).isSome) = true
  | .wrong _ => True

theorem seen_of {M : Ir.Module} {f : Nat} {fr : Ir.Frame} {b : Ir.Block} (L : Link c M f) (hf : fr.fn = f) (hb : M.block? fr.fn fr.blk = some b)
    (h : fr.Fine M) : Seen c.K M.tab (ρ.at fr.env) (b.usesAt fr.pos) := by
  refine ⟨L.tab, fun x hx t ht => ?_⟩
  have h1 := h.bound b x hb hx
  rw [Option.isSome_iff_exists] at h1
  obtain ⟨v, hv⟩ := h1
  have h2 := h.typed x v t hv (by rw [hf]; exact L.ty x t ht)
  have h3 : (ρ.at fr.env).env.val x = v := by
    show Std.TreeMap.getD fr.env x _ = v
    rw [Std.TreeMap.getD_eq_getD_getElem?, hv]; rfl
  rw [h3, L.tab]; exact h2

theorem close_nil (m : Ir.Mem) : m.close [] = m := by
  have h : @Ir.Mem.close = @Ir.Mem.close.quick := Ir.Mem.close_quick
  rw [h]; rfl

theorem sim_step {M : Ir.Module} {f : Nat} {ρ0 : Rho} {st : Ir.State} {ch : Ir.Choice} (L : Link c M f) (hc : RetRoom c s0) (FL : Flat c e ρ0.live) (A : Axes F ρ0.sr) (N : Statics F e c.fn s0)
    (S : Sim c s0 f ρ0 st s) (T : Tidy M F st) :
    match Ir.step F M ch st with
    | .next st' => ∃ u, Solo e s u ∧ Sim c s0 f ρ0 st' u
    | .fin x => Result c e s0 s ρ0 x
    | _ => False := by
  obtain @⟨fr, m, s, y, b, hf, hsl, hb, hr, R⟩ := S
  obtain ⟨hfine, heven⟩ := T fr rfl
  have hblk : M.block? fr.fn fr.blk = some b := by
    unfold Ir.Module.block?; rw [hf, L.body]; exact hb
  have hseen := seen_of (ρ := ρ0) L hf hblk hfine
  unfold Ir.step
  simp only [hblk]
  cases hi : b.insts[fr.pos]? with
  | some i =>
    simp only
    have hlt : fr.pos < b.insts.toList.length := by
      rw [Array.getElem?_eq_some_iff] at hi; exact hi.1
    have hget : b.insts.toList[fr.pos] = i := by
      rw [Array.getElem?_eq_some_iff] at hi; exact hi.2
    rw [List.drop_eq_getElem_cons hlt, hget] at hr
    have hu : b.usesAt fr.pos = i.args.flatMap Ir.Opnd.uses := by unfold Ir.Block.usesAt; rw [hi]
    rw [hu] at hseen
    unfold Cx.run at hr
    have hev := heven b i hblk hi
    cases hin : c.inst y i with
    | none => rw [hin] at hr; cases hr
    | some r =>
      have main := inst_ok (e := e) (F := F) (fill := ch.fill) (show Axes F (ρ0.at fr.env).sr from A) N R FL hseen hev.1 hev.2.1 hev.2.2 hin
      unfold Ir.stepInst
      by_cases hs : i.op = .slot
      · exfalso
        unfold Cx.inst at hin
        rw [hs] at hin
        split at hin
        · contradiction
        · contradiction
        · have hn : c.real y i = none := by
            unfold Cx.real Cx.direct
            rw [hs]
            split <;> rfl
          have hp : c.split y i = none := by
            unfold Cx.split
            rw [hs]
          have hg : c.global y i = none := by
            unfold Cx.global
            rw [hs]
          rw [hn, hp, hg] at hin
          unfold Cx.plain low at hin
          rw [hs] at hin
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hin
          obtain ⟨l, hl, _⟩ := hin
          split at hl
          · cases hl
          · cases hl
      rw [ite_eq_right hs]
      change Landed c e s0 s _ i m r (Ir.act F M.tab m ch.fill i.op i.ty i.tys (i.args.map (Ir.opnd F M.tab fr.env))) at main
      revert main
      generalize Ir.act F M.tab m ch.fill i.op i.ty i.tys (i.args.map (Ir.opnd F M.tab fr.env)) = act
      intro main
      cases act with
      | val v m' =>
        obtain ⟨z, u, rfl, u1, u2⟩ := main
        rw [hin] at hr
        refine ⟨u, u1, .mk (fr := fr.after i.res v) hf hsl hb ?_ u2⟩
        exact hr
      | trap k =>
        obtain ⟨z, u, n, u1, u2, u3, u4, u5⟩ := main
        exact ⟨fr.env, u, z, n, u1, u2, u3, u4, u5⟩
      | wrong w => trivial
      | _ => exact (show False from main).elim
  | none =>
    simp only
    have hd : b.insts.toList.drop fr.pos = [] := by
      rw [Array.getElem?_eq_none_iff] at hi
      exact List.drop_eq_nil_of_le hi
    rw [hd] at hr
    unfold Cx.run at hr
    have hu : b.usesAt fr.pos = b.term.uses := by unfold Ir.Block.usesAt; rw [hi]
    rw [hu] at hseen
    have jmp : ∀ {t : Ir.Target} {s1 : Ptx.State} {y1 : Sy}, Solo e s s1 → Rel c s0 (ρ0.at fr.env) m s1 y1 → c.edge y1 t = true →
        match Ir.jump F M fr [] m t with
        | .next st' => ∃ u, Solo e s u ∧ Sim c s0 f ρ0 st' u
        | .fin x => Result c e s0 s ρ0 x
        | _ => False := fun {t s1 y1} h1 h2 h3 => by
      obtain ⟨b', u, z, b1, b2, b3, b4⟩ := edge_ok (e := e) (F := F) L h2 h3
      have hblk' : M.block? fr.fn t.blk = some b' := by
        unfold Ir.Module.block?; rw [hf, L.body]; exact b1
      unfold Ir.jump
      rw [hblk']
      exact ⟨u, h1.trans b2, .mk (fr := { fr with blk := t.blk, pos := 0, env := _ }) hf hsl b1 b4 b3⟩
    cases ht : b.term with
    | br t =>
      rw [ht] at hr
      exact jmp (.here s) R hr
    | cbr o t g =>
      rw [ht] at hr hseen
      simp only [Cx.term] at hr
      split at hr
      · rename_i x hx
        obtain ⟨p, p1, p2⟩ := boolArg_ok (F := F) (hseen.of (fun v hv => by simp [Ir.Term.uses]; exact .inl hv)) hx
        split at hr
        · rename_i y1 y2 hbr
          rw [Bool.and_eq_true] at hr
          obtain ⟨u, u1, u2⟩ := branch_ok (e := e) R hbr
          have hp : (Ir.opnd F M.tab fr.env o).isTrue = p := isTrue_of p1
          simp only [Ir.stepTerm, hp]
          rw [p2] at u2
          cases p
          · exact jmp u1 u2 hr.2
          · exact jmp u1 u2 hr.1
        · cases hr
      · cases hr
    | ret o =>
      rw [ht] at hr hseen
      cases o with
      | some o =>
        simp only [Cx.term] at hr
        split at hr
        · rename_i t name hret
          split at hr
          · rename_i z hz
            obtain ⟨u, u1, u2, u3, u4, u5, u6, u7⟩ := answer_ok (e := e) (F := F) R
              (hseen.of (fun v hv => by simp [Ir.Term.uses]; exact hv)) hc hret hz
            obtain ⟨w, w1, w2, w3⟩ := back_ok (e := e) u2 u3 u4 hr
            simp only [Ir.stepTerm, hsl, close_nil]
            refine ⟨w, u1.trans w1, w2, by rw [w3.glob]; exact u5, w3.callers.trans u6, fun v hv => ⟨t, name, hret, ?_⟩⟩
            cases hv
            obtain ⟨N, n1, M', n2, n3⟩ := u7
            exact ⟨N, n1, M', by rw [w3.param]; exact n2, n3⟩
          · cases hr
        · cases hr
      | none =>
        simp only [Cx.term] at hr
        obtain ⟨u, u1, u2, u3⟩ := back_ok (e := e) R.code R.holds R.now hr
        simp only [Ir.stepTerm, hsl, close_nil]
        exact ⟨u, u1, u2, by rw [u3.glob]; exact R.mem, u3.callers.trans R.kept.callers, fun v hv => by cases hv⟩
    | unreachable => trivial
    | switch o cs d =>
      rw [ht] at hr hseen
      simp only [Cx.term] at hr
      split at hr
      · rename_i b w x hx
        obtain ⟨v, v1, v2, v3⟩ := scrut_ok (F := F) (hseen.of (fun v hv => by simp [Ir.Term.uses]; exact .inl hv)) hx
        obtain ⟨u, z, u1, u2, u3⟩ := cases_ok (e := e) v2 v3 R hr
        have v1 : (Ir.opnd F M.tab fr.env o).toInt = v := congrArg Ir.Val.toInt v1
        simp only [Ir.stepTerm, v1]
        exact jmp u1 u2 u3
      · cases hr

end PtxLeaf
