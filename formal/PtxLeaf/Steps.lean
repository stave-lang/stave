import PtxLeaf.Mem
import PtxLeaf.Check
set_option autoImplicit false

namespace PtxLeaf

open Ptx (keep Reg SReg Instr Opnd Func Stmt)

def EqsOk (ρ : Rho) (l : List (E × E)) : Prop := ∀ a b, (a, b) ∈ l → a.eval ρ = b.eval ρ

theorem canon_eq {ρ : Rho} {y : Sy} (h : EqsOk ρ y.eqs) (e : E) : (y.canon e).eval ρ = e.eval ρ := by
  unfold Sy.canon
  cases hc : find y.eqs e with
  | none => rfl
  | some b => exact (h _ _ (find_mem hc)).symm

theorem norm_eq {ρ : Rho} {y : Sy} (h : EqsOk ρ y.eqs) : ∀ (e : E), (y.norm e).eval ρ = e.eval ρ
  | .v _ _ | .hi _ | .par _ | .sr _ | .k _ => canon_eq h _
  | .bin o n a b => by
    rw [Sy.norm, canon_eq h]; simp only [E.eval, norm_eq h a, norm_eq h b]
  | .cmp o n a b => by
    rw [Sy.norm, canon_eq h, mkCmp_ok, norm_eq h a, norm_eq h b]; rfl
  | .sx m n a => by
    rw [Sy.norm, canon_eq h]; simp only [E.eval, norm_eq h a]
  | .zx m a => by
    rw [Sy.norm, canon_eq h, mkZx_ok, norm_eq h a]; rfl
  | .sel p a b => by
    rw [Sy.norm, canon_eq h]; simp only [E.eval, norm_eq h a, norm_eq h b, norm_eq h p]

theorem val_insert (e : Ir.Env) (x y : Nat) (v : Ir.Val) : Ir.Env.val (e.insert x v) y = if x = y then v else e.val y := by
  unfold Ir.Env.val
  rw [Std.TreeMap.getD_insert]
  simp only [Nat.compare_eq_eq]

theorem holds_reg {ρ : Rho} {s : Ptx.State} {y : Sy} (h : Holds ρ s y) {r : Reg} {e : E} (k : y.holds r e = true) :
    s.reg r = some (e.eval ρ) := by
  unfold Sy.holds at k
  rw [beq_iff_eq] at k
  exact h.regs _ _ (find_mem k)

def Rho.put (ρ : Rho) (x : Nat) (w : Ir.Val) : Rho := { ρ with env := ρ.env.insert x w }

theorem eval_put {ρ : Rho} {x : Nat} {w : Ir.Val} {e : E} (h : e.uses x = false) : e.eval (ρ.put x w) = e.eval ρ :=
  E.eval_env (e' := ρ.env.insert x w) (fun y hy => by rw [val_insert, ite_eq_right (Ne.symm hy)]) h

theorem forget_ok {ρ : Rho} {s : Ptx.State} {y : Sy} (h : Holds ρ s y) (x : Nat) (w : Ir.Val) : Holds (ρ.put x w) s (y.forget x) := by
  refine ⟨h.pc, fun r e hr => ?_, fun a b hab => ?_, fun q a hq => ?_⟩
  · simp only [Sy.forget, List.mem_filter, Bool.not_eq_true'] at hr
    rw [eval_put hr.2]; exact h.regs r e hr.1
  · simp only [Sy.forget, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hab
    rw [eval_put hab.2.1, eval_put hab.2.2]; exact h.eqs a b hab.1
  · simp only [Sy.forget, List.mem_filter, Bool.not_eq_true'] at hq
    rw [eval_put hq.2]; exact h.slots q a hq.1

theorem eval_new {ρ : Rho} {x n : Nat} {w : Ir.Val} : (E.v x n).eval (ρ.put x w) = keep n (wordOf w) := by
  show keep n (wordOf (Ir.Env.val (ρ.env.insert x w) x)) = _
  rw [val_insert, ite_eq_left rfl]

theorem learn_ok {ρ : Rho} {s : Ptx.State} {y z : Sy} (h : Holds ρ s y) {x n : Nat} {e : E} {w : Ir.Val}
    (hw : keep n (wordOf w) = e.eval ρ) (k : y.learn x n e = some z) : Holds (ρ.put x w) s z := by
  unfold Sy.learn at k
  split at k
  · cases k
  rename_i hu
  have hu : e.uses x = false := by simpa using hu
  have hf := forget_ok h x w
  have he : (E.v x n).eval (ρ.put x w) = e.eval (ρ.put x w) := by rw [eval_new, eval_put hu, hw]
  simp only at k
  split at k
  · cases k
    refine ⟨hf.pc, hf.regs, fun a b hab => ?_, hf.slots⟩
    rcases List.mem_cons.mp hab with h1 | h1
    · cases h1; exact he
    · exact hf.eqs a b h1
  · cases k
    have hq : EqsOk (ρ.put x w) ((e, .v x n) :: (y.forget x).eqs) := fun a b hab => by
      rcases List.mem_cons.mp hab with h1 | h1
      · cases h1; exact he.symm
      · exact hf.eqs a b h1
    refine ⟨hf.pc, fun r a hr => ?_, hq, hf.slots⟩
    simp only [List.mem_map, Prod.mk.injEq] at hr
    obtain ⟨p, hp, rfl, rfl⟩ := hr
    rw [norm_eq (y := { y.forget x with eqs := (e, .v x n) :: (y.forget x).eqs }) hq]
    exact hf.regs _ _ hp

theorem give_ok {ρ : Rho} {s : Ptx.State} {y : Sy} (h : Holds ρ s y) {d : Reg} {x n : Nat} {w : Ir.Val} {v : BitVec 64}
    (hv : keep d.cls.bits v = keep n (wordOf w)) : Holds (ρ.put x w) (s.setReg d v).advance (y.give d x n) := by
  have hf := forget_ok h x w
  refine ⟨congrArg (· + 1) h.pc, fun r e hr => ?_, hf.eqs, hf.slots⟩
  simp only [Sy.give, List.mem_cons, Prod.mk.injEq, List.mem_filter, bne_iff_ne, ne_eq] at hr
  rcases hr with ⟨rfl, rfl⟩ | ⟨hm, hn⟩
  · show (s.setReg r v).reg r = _
    rw [Ptx.State.reg_setReg, hv, eval_new]
  · show (s.setReg d v).reg r = _
    rw [Ptx.State.reg_setReg_other _ _ _ _ hn]
    exact hf.regs _ _ hm

theorem step_at {e : Ptx.Env} {s : Ptx.State} {i : Instr} {f : Func} {pc : Nat} (hf : s.fn = f) (hp : s.pc = pc)
    (hb : f.body[pc]? = some (.instr none i)) (ht : i.typed = true) : Ptx.step e s = Ptx.run e s i :=
  step_instr (by rw [hf, hp]; exact hb) ht

theorem label_step {e : Ptx.Env} {s : Ptx.State} {f : Func} {l : String} (hf : s.fn = f)
    (hb : f.body[s.pc]? = some (.label l)) : Ptx.step e s = .next s.advance := by
  unfold Ptx.step Ptx.State.fetch Ptx.Func.fetch
  rw [hf, hb]

theorem pred_of {ρ : Rho} {s : Ptx.State} {y : Sy} (h : Holds ρ s y) {r : Reg} {e : E} (k : y.holds r e = true) :
    s.pred r = some (e.eval ρ != 0#64) := by
  unfold Ptx.State.pred; rw [holds_reg h k]; rfl

theorem ld_step {e : Ptx.Env} {s : Ptx.State} {mt : Ptx.Ty} {d r : Reg} {a v : BitVec 64} (hr : s.reg r = some a)
    (ha : a.toNat % mt.bytes = 0) (hv : s.glob.load a mt.bytes = some v) :
    Ptx.run e s (.ld none .glob mt [d] ⟨.reg r, 0⟩) = .next (s.setReg d (mt.ext v)).advance := by
  have h0 : a + BitVec.ofNat 64 0 = a := BitVec.add_zero a
  simp only [Ptx.run, Ptx.execLd, Ptx.place, Ptx.State.base, hr, List.length_cons, List.length_nil, h0, Ptx.aligned]
  simp [ha, Ptx.Place.mem, Ptx.State.space, Ptx.Place.addr, Ptx.loads, hv, Ptx.setRegs]

theorem st_step {e : Ptx.Env} {s : Ptx.State} {mt : Ptx.Ty} {q r : Reg} {a v : BitVec 64} {g : Ptx.Mem} (hr : s.reg r = some a)
    (hq : s.reg q = some v) (ha : a.toNat % mt.bytes = 0) (hv : s.glob.store a mt.bytes v = some g) :
    Ptx.run e s (.st none .glob mt ⟨.reg r, 0⟩ [.reg q]) = .next (Ptx.State.advance { s with glob := g }) := by
  have h0 : a + BitVec.ofNat 64 0 = a := BitVec.add_zero a
  simp only [Ptx.run, Ptx.execSt, Ptx.opnds, Ptx.State.opnd, hq, Ptx.place, Ptx.State.base, hr, List.length_cons, List.length_nil, h0,
    Ptx.aligned, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  simp [ha, Ptx.Place.mem, Ptx.State.space, Ptx.Place.addr, Ptx.stores, hv, Ptx.Place.write, Ptx.State.setSpace]

theorem stp_step {e : Ptx.Env} {s : Ptx.State} {mt : Ptx.Ty} {q : Reg} {n : String} {v : BitVec 64} {M M' : Ptx.Mem}
    (hq : s.reg q = some v) (h : s.param n = some M) (hv : M.store 0#64 mt.bytes v = some M') :
    Ptx.run e s (.st none .param mt ⟨.sym n, 0⟩ [.reg q]) = .next (s.setParam n M').advance := by
  simp only [Ptx.run, Ptx.execSt, Ptx.opnds, Ptx.State.opnd, hq, Ptx.place, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  simp [Ptx.Place.mem, h, Ptx.Place.addr, Ptx.stores, hv, Ptx.Place.write]

theorem goto_holds {ρ : Rho} {s : Ptx.State} {y : Sy} (h : Holds ρ s y) (pc : Nat) : Holds ρ (s.goto pc) { y with pc := pc } :=
  ⟨rfl, h.regs, h.eqs, h.slots⟩

theorem go_ok {c : Cx} {ρ : Rho} {e : Ptx.Env} {s : Ptx.State} {y z : Sy} (hf : s.fn = c.fn) (h : Holds ρ s y) (hx : Fixed ρ s)
    (k : c.go y = some z) : ∃ t, Solo e s t ∧ Holds ρ t z ∧ Same s t :=
  advance_ok h hx (by rw [hf]; exact k)

theorem traps_ok {c : Cx} {ρ : Rho} {e : Ptx.Env} {site : Option Nat} : ∀ {l : List (E × Nat)} {s : Ptx.State} {y : Sy} {r : Option Sy},
    s.fn = c.fn → Holds ρ s y → Fixed ρ s → c.traps site y l = some r →
    match firstTrap ρ l with
    | none => ∃ z t, r = some z ∧ Solo e s t ∧ Holds ρ t z ∧ Same s t
    | some k => ∃ z t, Solo e s t ∧ Holds ρ t z ∧ Same s t ∧ c.fail z.pc = c.mark site k ∧ (c.known z && (c.mark site k).isSome) = true
  | [], s, y, r, _, h, _, k => by
    cases k
    exact ⟨y, s, rfl, .here s, h, .refl s⟩
  | (x, n) :: l, s, y, r, hf, h, hx, k => by
    unfold Cx.traps at k
    simp only at k
    have hn : (y.norm x).eval ρ = x.eval ρ := norm_eq h.eqs x
    split at k
    · rename_i h0
      rw [h0] at hn
      have : x.eval ρ = 0#64 := hn.symm
      unfold firstTrap
      rw [ite_eq_left this]
      exact traps_ok hf h hx k
    · split at k
      · cases k
      rename_i z hz
      obtain ⟨t, t1, t2, t3⟩ := go_ok (e := e) hf h hx hz
      split at k
      · rename_i hrec
        split at k
        · rename_i h1
          rw [h1] at hn
          have : x.eval ρ ≠ 0#64 := by rw [← hn]; show (1#64 : BitVec 64) ≠ 0#64; decide
          unfold firstTrap
          rw [ite_eq_right this]
          split at k
          · rename_i hc
            exact ⟨z, t, t1, t2, t3, hc, hrec⟩
          · cases k
        · split at k
          · rename_i g l' hb
            split at k
            · rename_i pc hpc
              split at k
              · rename_i hc
                simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
                obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hc
                have hp := pred_of t2 c3
                rw [hn] at hp
                have hft : t.fn = c.fn := t3.fn.trans hf
                have hs := guard_step (e := e) hft (by rw [t2.pc]; exact hb) c1 hp hpc
                rw [c2] at hs
                by_cases h0 : x.eval ρ = 0#64
                · rw [h0] at hs
                  simp only [bne_self_eq_false, Bool.false_eq_true, ite_false] at hs
                  unfold firstTrap
                  rw [ite_eq_left h0]
                  have h' : Holds ρ t.advance { z with pc := z.pc + 1, eqs := if n = 2 then (y.norm x, .k 0#64) :: z.eqs else z.eqs } := by
                    refine ⟨congrArg (· + 1) t2.pc, t2.regs, fun a b hab => ?_, t2.slots⟩
                    split at hab
                    · rcases List.mem_cons.mp hab with h1 | h1
                      · cases h1; exact hn.trans h0
                      · exact t2.eqs a b h1
                    · exact t2.eqs a b hab
                  have hs3 : Same s t.advance := t3.trans (Same.go t _)
                  have ih := traps_ok (e := e) (s := t.advance) hft h' (hx.same hs3) k
                  cases hft : firstTrap ρ l with
                  | none =>
                    rw [hft] at ih
                    obtain ⟨w, u, u1, u2, u3, u4⟩ := ih
                    exact ⟨w, u, u1, t1.trans (.next hs u2), u3, hs3.trans u4⟩
                  | some m =>
                    rw [hft] at ih
                    obtain ⟨w, u, u2, u3, u4, u5⟩ := ih
                    exact ⟨w, u, t1.trans (.next hs u2), u3, hs3.trans u4, u5⟩
                · have hb : (x.eval ρ != 0#64) = true := by simpa using h0
                  rw [hb] at hs
                  simp only [Bool.bne_false, ite_true] at hs
                  unfold firstTrap
                  rw [ite_eq_right h0]
                  exact ⟨{ z with pc := pc }, t.goto pc, t1.trans (.one hs), goto_holds t2 pc, t3.trans (Same.go t _), c4, hrec⟩
              · cases k
            · cases k
          · cases k
      · cases k

end PtxLeaf
