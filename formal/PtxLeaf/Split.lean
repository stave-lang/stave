import PtxLeaf.Real
set_option autoImplicit false

namespace PtxLeaf

open Ptx (keep Reg SReg Instr Opnd Func Stmt)

def Level (T : Ir.Types) (i : Ir.Inst) (as : List Ir.Val) : Prop :=
  ∀ o w x z, i.op = .arith o → (o = .div ∨ o = .rem) → T.key (i.ty.getD 0) = .int true w → as = [.int x, .int z] → z ≠ 0 →
    x.tmod z = 0 ∨ decide (x < 0) = decide (z < 0)

variable {F : Ir.Fixed} {B : Ir.Tables} {ρ : Rho} {c : Cx} {s0 s : Ptx.State} {m : Ir.Mem} {y : Sy} {e : Ptx.Env}

theorem mkBoth_ok (p q : E) (a b : Bool) (hp : p.eval ρ = bit a) (hq : q.eval ρ = bit b) : (Cx.mkBoth p q).eval ρ = bit (a && b) := by
  have go : (E.bin .and 1 p q).eval ρ = bit (a && b) := by
    show BinOp.run .and 1 (p.eval ρ) (q.eval ρ) = _
    rw [hp, hq]; cases a <;> cases b <;> decide
  unfold Cx.mkBoth
  split
  · split
    · rename_i v hv
      subst hv
      have : (1#64 : BitVec 64) = bit b := hq
      cases b
      · exact absurd this (by decide)
      · rw [hp, Bool.and_true]
    · split
      · rename_i v _ hv
        subst hv
        have : (0#64 : BitVec 64) = bit b := hq
        cases b
        · rw [Bool.and_false]; rfl
        · exact absurd this (by decide)
      · exact go
  · exact go

theorem act_arith {o : Ir.Arith} {t : Ir.Ty} {tys : List (Option Ir.Ty)} {fill : Ir.Raw} {w : Ir.IntW} {x z : Int} (hk : B.types.key t = .int true w)
    (hp : B.types.param (.arith o) t (tys.map (Cx.keyAt B.types)) = false) :
    Ir.act F B m fill (.arith o) (some t) tys [.int x, .int z] =
      match o.run ⟨true, w.bits⟩ x z with | .ok r => .val (some (.int r)) m | .trap k => .trap k := by
  unfold Ir.act
  change (if B.types.param (.arith o) t (tys.map (Cx.keyAt B.types)) = true then _ else _) = _
  rw [hp]
  simp only [Bool.false_eq_true, ite_false, Option.getD_some, List.getD_cons_zero, List.getD_cons_succ, hk, Ir.Key.it, Ir.Val.toInt]
  cases Ir.Arith.run ⟨true, w.bits⟩ o x z <;> rfl

theorem level_div {w : Ir.IntW} {ty : Ptx.Ty} {op : Ptx.Bin} {o : Ir.Arith} {x z : Int} {p q : BitVec 64} (ht : Cx.intTy true w = some ty)
    (ho : o = .div ∧ op = .div ∨ o = .rem ∧ op = .rem) (hx : (Ir.IT.mk true w.bits).fits x = true) (hz : (Ir.IT.mk true w.bits).fits z = true)
    (hp : p = W (regW w.bits) x) (hq : q = W (regW w.bits) z) (z0 : z ≠ 0) (hf : (Ir.IT.mk true w.bits).fits (x.tdiv z) = true)
    (hl : x.tmod z = 0 ∨ decide (x < 0) = decide (z < 0)) :
    ∃ v, Ptx.evalBin op ty p q = some v ∧ keep (regW w.bits) v = W (regW w.bits) (if o = .div then x.tdiv z else x.tmod z) := by
  have hm : Wide (regW w.bits) := regW_wide
  have key : ty.bits = regW w.bits ∧ ty.signed = true ∧ ty.int = true := by
    cases w <;> simp only [Cx.intTy, Option.some.injEq] at ht <;> subst ht <;> exact ⟨rfl, rfl, rfl⟩
  obtain ⟨k1, k2, k3⟩ := key
  have ex : ty.ext p = BitVec.ofInt 64 x := by rw [ext_eq, k2, k1, hp]; exact sext_W hm (fits_up hx)
  have ez : ty.ext q = BitVec.ofInt 64 z := by rw [ext_eq, k2, k1, hq]; exact sext_W hm (fits_up hz)
  have big : ∀ {r : Int}, (Ir.IT.mk true w.bits).fits r = true → (BitVec.ofInt 64 r).toInt = r := fun {r} hr => by
    rw [fits_iff] at hr
    rw [BitVec.toInt_ofInt]
    cases w <;> simp [Ir.IntW.bits, Int.bmod] at hr ⊢ <;> split <;> omega
  have nz : ¬BitVec.ofInt 64 z = 0#64 := fun h => z0 (by rw [← big hz, h]; rfl)
  have nm : ¬((BitVec.ofInt 64 z).toInt = -1 ∧ (BitVec.ofInt 64 x).toInt = -(2 ^ (ty.bits - 1))) := by
    rw [big hz, big hx, k1]
    rintro ⟨h1, h2⟩
    subst h1
    rw [fits_iff] at hx hf
    have : x.tdiv (-1) = -x := by rw [Int.tdiv_neg, Int.tdiv_one]
    rw [this] at hf
    cases w <;> simp [Ir.IntW.bits, regW] at * <;> omega
  rw [big hz, big hx] at nm
  have hr : Ptx.roundsBothWays ty (BitVec.ofInt 64 x) (BitVec.ofInt 64 z) = true := by
    unfold Ptx.roundsBothWays
    rw [big hx, big hz, k2]
    rcases hl with h | h
    · rw [h]; rfl
    · rw [h]; simp
  have fin : ∀ r : Int, keep (regW w.bits) (ty.ext (BitVec.ofInt 64 r)) = W (regW w.bits) r := fun r => by
    rw [← k1, keep_ext]; rfl
  rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨ty.ext (BitVec.ofInt 64 (x.tdiv z)), ?_, fin _⟩
    simp only [Ptx.evalBin, k3, ite_true, ex, ez, Ptx.divide, hr, Ptx.truncDiv, ite_eq_right nz, k2, ite_eq_right nm, big hx, big hz, Bool.false_eq_true, ite_false, Option.map_some]
  · refine ⟨ty.ext (BitVec.ofInt 64 (x.tmod z)), ?_, fin _⟩
    simp only [Ptx.evalBin, k3, ite_true, ex, ez, Ptx.divide, hr, Ptx.truncDiv, ite_eq_right nz, k2, ite_eq_right nm, big hx, big hz, Option.map_some]

theorem signTraps_ok {w : Ir.IntW} {x z : Int} {p q : E} (hx : (Ir.IT.mk true w.bits).fits x = true) (hz : (Ir.IT.mk true w.bits).fits z = true)
    (hp : p.eval ρ = W (regW w.bits) x) (hq : q.eval ρ = W (regW w.bits) z) :
    firstTrap ρ (Cx.signTraps (regW w.bits) w.bits p q) =
      if z = 0 then some 2 else if (Ir.IT.mk true w.bits).fits (x.tdiv z) = true then none else some 1 := by
  have hm : Wide (regW w.bits) := regW_wide
  have fm : (Ir.IT.mk true w.bits).fits (-(2 ^ (w.bits - 1))) = true := by rw [fits_iff]; cases w <;> simp [Ir.IntW.bits]
  have fo : (Ir.IT.mk true w.bits).fits (-1) = true := by rw [fits_iff]; cases w <;> simp [Ir.IntW.bits]
  have same : ∀ {u v : Int}, (Ir.IT.mk true w.bits).fits u = true → (Ir.IT.mk true w.bits).fits v = true →
      CmpOp.eq.run (regW w.bits) (W (regW w.bits) u) (W (regW w.bits) v) = decide (u = v) := fun {u v} hu hv => by
    rw [eq_iff, decide_eq_decide]
    have h1 := N_W hm u
    have h2 := N_W hm v
    rw [fits_iff] at hu hv
    constructor
    · intro h
      rw [h, h2] at h1
      cases w <;> simp [Ir.IntW.bits, regW] at * <;> omega
    · rintro rfl; rfl
  have c1 : (mkCmp .eq (regW w.bits) q (.k 0#64)).eval ρ = bit (decide (z = 0)) := by
    have h0 : (0#64 : BitVec 64) = W (regW w.bits) 0 := by unfold W keep; simp
    rw [mkCmp_ok, hq]
    show bit (CmpOp.eq.run _ _ 0#64) = _
    rw [h0, same hz (by rw [fits_iff]; cases w <;> simp [Ir.IntW.bits])]
  have c2 := mkBoth_ok (ρ := ρ) (mkCmp .eq (regW w.bits) p (.k (W (regW w.bits) (-(2 ^ (w.bits - 1)))))) (mkCmp .eq (regW w.bits) q (.k (W (regW w.bits) (-1))))
    (decide (x = -(2 ^ (w.bits - 1)))) (decide (z = -1)) (by rw [mkCmp_ok, hp]; exact congrArg bit (same hx fm)) (by rw [mkCmp_ok, hq]; exact congrArg bit (same hz fo))
  unfold Cx.signTraps
  simp only [firstTrap, c1, c2]
  by_cases z0 : z = 0
  · simp [z0, bit]
  · have over : (Ir.IT.mk true w.bits).fits (x.tdiv z) = !(decide (x = -(2 ^ (w.bits - 1))) && decide (z = -1)) := by
      by_cases h1 : z = -1
      · subst h1
        have : x.tdiv (-1) = -x := by rw [Int.tdiv_neg, Int.tdiv_one]
        rw [this]
        have h2 := eq_min hx
        rw [same hx fm] at h2
        rw [h2]; simp
      · simp only [h1, decide_false, Bool.and_false, Bool.not_false]
        rw [fits_iff] at hx ⊢
        have a1 : (x.tdiv z).natAbs ≤ x.natAbs := by rw [Int.natAbs_tdiv]; exact Nat.div_le_self _ _
        by_cases h2 : z = 1
        · subst h2; rw [Int.tdiv_one]; exact hx
        · have a2 : (x.tdiv z).natAbs ≤ x.natAbs / 2 := by
            rw [Int.natAbs_tdiv]
            exact Nat.div_le_div_left (by omega) (by decide)
          clear a1
          generalize x.tdiv z = r at a2 ⊢
          cases w <;> simp [Ir.IntW.bits] at * <;> omega
    rw [over]
    cases hb : (decide (x = -(2 ^ (w.bits - 1))) && decide (z = -1)) <;> simp [z0, bit]

end PtxLeaf
