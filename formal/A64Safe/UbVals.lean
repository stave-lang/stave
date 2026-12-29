import A64Safe.UbAlu

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Ub

open A64 A64Run

def known (a : AV) : Option (BitVec 64) := if a.root = .num ∧ a.lo = a.hi then some (BitVec.ofInt 64 a.lo) else none

theorem known_ok {R : Roots} (hR : R .num = 0) {a : AV} {v x : BitVec 64} (h : known a = some v) (ha : a.Has R x) : x = v := by
  unfold known at h
  split at h
  · next e =>
    cases h
    obtain ⟨o, l, u, _, d⟩ := ha
    rw [e.1, hR] at d
    have : o = a.lo := by omega
    subst this
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofInt]
    have := x.isLt
    omega
  · cases h

theorem lit_ok {R : Roots} (hR : R .num = 0) {n : Nat} {v : BitVec 64} (h : v.toNat = n) : (lit n).Has R v := by
  subst h
  exact has_nat hR v

def fetch (w : Width) (v : BitVec 64) : AV := lit (zx w (of64 w v)).toNat

theorem fetch_ok {R : Roots} (hR : R .num = 0) (w : Width) (v : BitVec 64) : (fetch w v).Has R (zx w (of64 w v)) := has_nat hR _

def logicA (al : Als) (op : LogicOp) (w : Width) (a b : AV) : AV :=
  match op with
  | .and_ | .ands =>
    match known b, known a with
    | some c, _ => a.andC al c.toNat
    | _, some c => b.andC al c.toNat
    | _, _ => a.andX al b
  | .orr | .eor => if a = lit 0 then b else if b = lit 0 then a else a.orX al b
  | _ => cut al w top

def rawLogic (op : LogicOp) {n : Nat} (a b : BitVec n) : BitVec n :=
  match op with
  | .and_ | .ands => a &&& b
  | .orr => a ||| b
  | .eor => a ^^^ b
  | .bic | .bics => a &&& ~~~b
  | .orn => a ||| ~~~b
  | .eon => a ^^^ ~~~b

theorem lit0_ok {R : Roots} (hR : R .num = 0) {x : BitVec 64} (h : (lit 0).Has R x) : x = 0#64 := by
  have h1 : known (lit 0) = some 0#64 := rfl
  exact known_ok hR h1 h

theorem logicA_ok {al : Als} {R : Roots} (hR : ROk al R) {op : LogicOp} {w : Width} {a b : AV} {x y : BitVec w.bits} (ha : a.Has R (zx w x)) (hb : b.Has R (zx w y)) :
    (logicA al op w a b).Has R (zx w (rawLogic op x y)) := by
  have hand : (zx w (x &&& y)).toNat = (zx w x).toNat &&& (zx w y).toNat := by rw [zx_toNat, zx_toNat, zx_toNat, BitVec.toNat_and]
  have hor : (zx w (x ||| y)).toNat = (zx w x).toNat ||| (zx w y).toNat := by rw [zx_toNat, zx_toNat, zx_toNat, BitVec.toNat_or]
  have hxor : (zx w (x ^^^ y)).toNat = (zx w x).toNat ^^^ (zx w y).toNat := by rw [zx_toNat, zx_toNat, zx_toNat, BitVec.toNat_xor]
  have kand : (match known b, known a with
      | some c, _ => a.andC al c.toNat
      | _, some c => b.andC al c.toNat
      | _, _ => a.andX al b).Has R (zx w (x &&& y)) := by
    split
    · next c h =>
      have := known_ok hR.num h hb
      refine andC_ok hR ha _ ?_
      rw [hand, this]
    · next c h _ =>
      have := known_ok hR.num h ha
      refine andC_ok hR hb _ ?_
      rw [hand, this, Nat.and_comm]
    · exact andX_ok hR ha hb hand
  have z0 (v : BitVec w.bits) (h : zx w v = 0#64) : v = 0#w.bits := zx_inj w _ _ (by rw [h]; cases w <;> rfl)
  unfold logicA rawLogic
  cases op <;> simp only []
  · exact kand
  · split
    · next e =>
      subst e
      rw [z0 x (lit0_ok hR.num ha), BitVec.zero_or]
      exact hb
    · split
      · next e =>
        subst e
        rw [z0 y (lit0_ok hR.num hb), BitVec.or_zero]
        exact ha
      · exact orX_ok hR ha hb (.inl hor)
  · split
    · next e =>
      subst e
      rw [z0 x (lit0_ok hR.num ha), BitVec.zero_xor]
      exact hb
    · split
      · next e =>
        subst e
        rw [z0 y (lit0_ok hR.num hb), BitVec.xor_zero]
        exact ha
      · exact orX_ok hR ha hb (.inr hxor)
  · exact kand
  · exact cut_top hR w _
  · exact cut_top hR w _
  · exact cut_top hR w _
  · exact cut_top hR w _

theorem logic_val (op : LogicOp) (w : Width) (a b : BitVec 64) :
    (evalLogic op w a b).1 = zx w (rawLogic op (of64 w a) (of64 w b)) ∧
      (op = .ands → (evalLogic op w a b).2 = some (logFlags (of64 w a &&& of64 w b))) ∧
      (op.setsFlags = false → (evalLogic op w a b).2 = none) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold evalLogic rawLogic
    simp only []
    rw [maskWidth_eq]
    congr 1
    cases op <;> simp only [of64_and, of64_or, of64_xor, of64_not]
  · intro e
    subst e
    unfold evalLogic logFlags
    simp only [LogicOp.setsFlags, ite_true, Option.some.injEq, Nzcv.mk.injEq, and_true]
    rw [maskWidth_eq, ← of64_and]
    refine ⟨?_, ?_⟩
    · cases w
      · exact congrArg BitVec.msb (of64_zx .w _)
      · rfl
    · rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      constructor
      · intro h
        refine zx_inj w _ _ ?_
        rw [h]
        cases w <;> rfl
      · intro h
        rw [h]
        cases w <;> rfl
  · intro e
    unfold evalLogic
    simp only [e]
    rfl

def logOut (al : Als) (op : LogicOp) (w : Width) (rd : Reg) (spf : Bool) (a b : AV) (ra : Option Nat) (ca : Option Int) : Out :=
  let v := (logicA al op w a b).tight
  { rd := rd, spf := spf, v := v
    fl := if op.setsFlags then some (if op = .ands then some (if v.lo = v.hi then ⟨w, true, v, ones w, none, none, none, none, none⟩ else ⟨w, true, a, b, ra, none, ca, none, none⟩) else none) else none }

theorem logOut_good {al : Als} {D : Nat} {R : Roots} (hR : ROk al R) {A : St} {s : State} (h : Good D R A s) {op : LogicOp} {w : Width} {rd : Reg}
    {spf : Bool} {a b : AV} {ra : Option Nat} {ca : Option Int} {x y : BitVec 64}
    (ha : a.Has R (zx w (of64 w x))) (hb : b.Has R (zx w (of64 w y)))
    (h1 : ∀ r, ra = some r → of64 w (gpr s r) = of64 w x) (h3 : OnPlace (fun v => of64 w v = of64 w x) R s A.cells (mwOf w) ca) :
    Good D R ((logOut al op w rd spf a b ra ca).put A)
      (advance (match (evalLogic op w x y).2 with
        | some f => (wrR s spf rd (evalLogic op w x y).1).setNzcv f
        | none => wrR s spf rd (evalLogic op w x y).1)) := by
  obtain ⟨v1, v2, v3⟩ := logic_val op w x y
  rw [v1]
  have hv := tight_ok (logicA_ok hR (op := op) ha hb)
  cases hs : op.setsFlags
  · rw [v3 hs]
    simp only []
    have same : wrR s spf rd (zx w (rawLogic op (of64 w x) (of64 w y))) = (wrR s spf rd (zx w (rawLogic op (of64 w x) (of64 w y)))).setNzcv s.nzcv := by rw [wrR_nz]; rfl
    rw [same]
    refine out_good hR.num h (o := logOut al op w rd spf a b ra ca) hv (fun _ => rfl) (fun f e => ?_) (fun e => ?_) (fun e => ?_)
    · unfold logOut at e; rw [hs] at e; cases e
    · cases e
    · cases e
  · cases hf : (evalLogic op w x y).2 with
    | none => unfold evalLogic at hf; simp only [hs] at hf; cases hf
    | some f =>
      simp only []
      refine out_good hR.num h (o := logOut al op w rd spf a b ra ca) hv (fun e => ?_) (fun g e => ?_) (fun e => ?_) (fun e => ?_)
      · unfold logOut at e; rw [hs] at e; cases e
      · unfold logOut at e
        rw [hs] at e
        cases e
        intro c hc
        split at hc
        · next ho =>
          rw [v2 ho] at hf
          cases hf
          split at hc
          · cases hc
            refine ⟨rawLogic op (of64 w x) (of64 w y), BitVec.allOnes w.bits, ⟨?_, hv, ones_ok hR.num w, (fun _ e => by cases e), (fun _ e => by cases e), trivial, trivial, (fun _ e => by cases e)⟩⟩
            subst ho
            show logFlags _ = logFlags (_ &&& BitVec.allOnes w.bits)
            rw [BitVec.and_allOnes]
            rfl
          · cases hc
            exact ⟨of64 w x, of64 w y, ⟨rfl, ha, hb, h1, (fun _ e => by cases e), h3, trivial, (fun _ e => by cases e)⟩⟩
        · cases hc
      · cases e
      · cases e

def srcS (A : St) (r : Reg) : Option Nat × Option Int := if r = 31#5 then (none, none) else (some r.toNat, cellOf A r)

theorem srcS_ok {D : Nat} {R : Roots} {A : St} {s : State} (h : Good D R A s) (r : Reg) (w : Width) :
    (∀ k, (srcS A r).1 = some k → of64 w (gpr s k) = of64 w (s.readGprSp r w)) ∧
    OnPlace (fun v => of64 w v = of64 w (s.readGprSp r w)) R s A.cells (mwOf w) (srcS A r).2 := by
  unfold srcS
  split
  · exact ⟨fun _ e => (by cases e), trivial⟩
  · next e =>
    have k : of64 w (s.readGprSp r w) = of64 w (gpr s r.toNat) := by rw [readGprSp_eq _ _ _ e, of64_read]
    rw [k]
    exact ⟨fun _ e => by cases e; rfl, cellOf_ok h r w⟩

theorem srcA_ok {D : Nat} {R : Roots} {A : St} {s : State} (h : Good D R A s) (r : Reg) (w : Width) :
    (∀ k, regOf r = some k → of64 w (gpr s k) = of64 w (s.readGpr r w)) ∧
    OnPlace (fun v => of64 w v = of64 w (s.readGpr r w)) R s A.cells (mwOf w) (cellOf A r) := by
  rw [of64_read]
  refine ⟨fun k e => ?_, cellOf_ok h r w⟩
  unfold regOf at e
  split at e
  · cases e
  · cases e; rfl

def fieldA (al : Als) (w : Width) (a : AV) (r s : Nat) : AV :=
  if r ≤ s then (a.shr r).zext al (s - r + 1) else (a.zext al (s + 1)).shl al (w.bits - r)

theorem ubfm_nat {n : Nat} (a : BitVec n) (r s : Nat) (hr : r < n) (hs : s < n) :
    (rorr a r &&& BitVec.ofNat n (bfMask n r s)).toNat =
      if r ≤ s then a.toNat / 2 ^ r % 2 ^ (s - r + 1) else a.toNat % 2 ^ (s + 1) * 2 ^ (n - r) := by
  have key : (rorr a r &&& BitVec.ofNat n (bfMask n r s)) =
      BitVec.ofNat n (if r ≤ s then (a.toNat >>> r) % 2 ^ (s - r + 1) else (a.toNat % 2 ^ (s + 1)) <<< (n - r)) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [bf_bits a r s i hr hs hi, BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and]
    split
    · next h =>
      rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, BitVec.testBit_toNat, Nat.add_comm r i]
      by_cases h1 : i + r ≤ s
      · rw [decide_eq_true h1, decide_eq_true (show i < s - r + 1 by omega)]
      · rw [decide_eq_false h1, decide_eq_false (show ¬ i < s - r + 1 by omega)]
    · next h =>
      rw [Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, BitVec.testBit_toNat]
      by_cases h1 : n - r ≤ i
      · by_cases h2 : i ≤ n - r + s
        · rw [decide_eq_true (show n - r ≤ i ∧ i ≤ n - r + s from ⟨h1, h2⟩), decide_eq_true (show i ≥ n - r from h1), decide_eq_true (show i - (n - r) < s + 1 by omega)]
          simp
        · rw [decide_eq_false (show ¬ (n - r ≤ i ∧ i ≤ n - r + s) by omega), decide_eq_false (show ¬ i - (n - r) < s + 1 by omega)]
          simp
      · rw [decide_eq_false (show ¬ (n - r ≤ i ∧ i ≤ n - r + s) by omega), decide_eq_false (show ¬ i ≥ n - r by omega)]
        simp
  rw [key, BitVec.toNat_ofNat]
  split
  · rw [Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt]
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide))) (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
    have h1 := Nat.mod_lt a.toNat (Nat.pow_pos (n := s + 1) (show 0 < 2 by decide))
    have h2 : a.toNat % 2 ^ (s + 1) * 2 ^ (n - r) < 2 ^ (s + 1) * 2 ^ (n - r) := Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (by decide))
    refine Nat.lt_of_lt_of_le h2 ?_
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem bits_le (w : Width) : w.bits ≤ 64 := by cases w <;> decide

theorem fieldA_ok {al : Als} {R : Roots} (hR : ROk al R) {w : Width} {a : AV} {x : BitVec w.bits} (h : a.Has R (zx w x)) {r s : Nat} (hr : r < w.bits) (hs : s < w.bits) :
    (fieldA al w a r s).Has R (zx w (rorr x r &&& BitVec.ofNat w.bits (bfMask w.bits r s))) := by
  have hn := ubfm_nat x r s hr hs
  unfold fieldA
  split
  · next h1 =>
    rw [ite_eq_left h1] at hn
    refine zext_ok hR (shr_ok hR.num h r) _ ?_
    rw [zx_toNat, hn, BitVec.toNat_ushiftRight, zx_toNat, Nat.shiftRight_eq_div_pow]
  · next h1 =>
    rw [ite_eq_right h1] at hn
    have hb := bits_le w
    have p1 : x.toNat % 2 ^ (s + 1) < 2 ^ 64 := Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide))) (Nat.pow_le_pow_right (by decide) (by omega))
    have g := zext_ok hR h (s + 1) (v := BitVec.ofNat 64 (x.toNat % 2 ^ (s + 1))) (by rw [BitVec.toNat_ofNat, zx_toNat, Nat.mod_eq_of_lt p1])
    have g2 := shl_ok hR g (w.bits - r)
    have e : BitVec.ofNat 64 (x.toNat % 2 ^ (s + 1)) <<< (w.bits - r) = zx w (rorr x r &&& BitVec.ofNat w.bits (bfMask w.bits r s)) := by
      apply BitVec.eq_of_toNat_eq
      rw [zx_toNat, hn, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt p1, Nat.mod_eq_of_lt]
      have h1' := Nat.mod_lt x.toNat (Nat.pow_pos (n := s + 1) (show 0 < 2 by decide))
      have h2 : x.toNat % 2 ^ (s + 1) * 2 ^ (w.bits - r) < 2 ^ (s + 1) * 2 ^ (w.bits - r) := Nat.mul_lt_mul_of_pos_right h1' (Nat.pow_pos (by decide))
      refine Nat.lt_of_lt_of_le h2 ?_
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [e] at g2
    exact g2

def signA (al : Als) (w : Width) (a : AV) (r s : Nat) : AV :=
  if s + 1 = w.bits then shA al w a .asr r
  else if r = 0 then cut al w (a.sext al (s + 1))
  else if s < r then cut al w ((a.sext al (s + 1)).shl al (w.bits - r))
  else cut al w top

theorem signExt_bits {n : Nat} (x : BitVec n) (k i : Nat) (hk : 0 < k) (hkn : k ≤ n) (hi : i < 64) :
    (((x.setWidth 64).setWidth k).signExtend 64).getLsbD i = if i < k then (decide (i < 64) && x.getLsbD i) else (decide (k - 1 < 64) && x.getLsbD (k - 1)) := by
  rw [BitVec.getLsbD_signExtend, decide_eq_true hi, Bool.true_and]
  split
  · next h => rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, decide_eq_true h, decide_eq_true hi, Bool.true_and]
  · next h => rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, decide_eq_true (show k - 1 < k by omega), Bool.true_and]

theorem of64_bit (w : Width) (v : BitVec 64) (i : Nat) (hi : i < w.bits) : (of64 w v).getLsbD i = v.getLsbD i := by
  cases w
  · show (v.setWidth 32).getLsbD i = _
    rw [BitVec.getLsbD_setWidth, decide_eq_true (show i < 32 from hi), Bool.true_and]
  · rfl

theorem zx_width (w : Width) (x : BitVec w.bits) : zx w x = x.setWidth 64 := by
  cases w
  · rfl
  · exact (BitVec.setWidth_eq x).symm

theorem signA_ok {al : Als} {R : Roots} (hR : ROk al R) {w : Width} {a : AV} {x : BitVec w.bits} (h : a.Has R (zx w x)) {r s : Nat} (hr : r < w.bits) (hs : s < w.bits) :
    (signA al w a r s).Has R (zx w (evS x r s)) := by
  have hb := bits_le w
  unfold signA
  split
  · next h1 =>
    have g := shA_ok hR h .asr r
    have e : applyShift w .asr (zx w x) r = zx w (evS x r s) := by
      rw [(shift_var w x r).2.2, Nat.mod_eq_of_lt hr]
      congr 1
      unfold evS
      have e1 : w.bits - 1 - s = 0 := by omega
      have e2 : signShift w.bits r s = r := by
        unfold signShift
        rw [ite_eq_left (show r ≤ s by omega)]
        omega
      rw [e1, e2, BitVec.shiftLeft_zero]
    rw [e] at g
    exact g
  · split
    · next h1 h2 =>
      subst h2
      have g := cut_ok hR (sext_ok hR h (s + 1) (by omega) (by omega)) w
      have e : of64 w (((zx w x).setWidth (s + 1)).signExtend 64) = evS x 0 s := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        rw [of64_bit w _ i hi, zx_width, signExt_bits x (s + 1) i (by omega) (by omega) (by omega), evS_bits x 0 s i hr hs hi]
        unfold topLen
        rw [ite_eq_left (Nat.zero_le s)]
        by_cases c : i < s + 1
        · rw [ite_eq_left c, ite_eq_left (show i < s - 0 + 1 by omega), ite_eq_left (Nat.zero_le s), decide_eq_true (show i < 64 by omega), decide_eq_true (show i + 0 ≤ s by omega)]
          rfl
        · rw [ite_eq_right c, ite_eq_right (show ¬ i < s - 0 + 1 by omega), Nat.add_sub_cancel, decide_eq_true (show s < 64 by omega), Bool.true_and]
      rw [e] at g
      exact g
    · split
      · next h1 h2 h3 =>
        have g := cut_ok hR (shl_ok hR (sext_ok hR h (s + 1) (by omega) (by omega)) (w.bits - r)) w
        have e : of64 w ((((zx w x).setWidth (s + 1)).signExtend 64) <<< (w.bits - r)) = evS x r s := by
          apply BitVec.eq_of_getLsbD_eq
          intro i hi
          rw [of64_bit w _ i hi, BitVec.getLsbD_shiftLeft, zx_width, evS_bits x r s i hr hs hi]
          unfold topLen
          rw [ite_eq_right (show ¬ r ≤ s by omega), ite_eq_right (show ¬ r ≤ s by omega), decide_eq_true (show i < 64 by omega), Bool.true_and]
          by_cases c : i < w.bits - r
          · rw [decide_eq_true c, ite_eq_left (show i < w.bits - r + s + 1 by omega), decide_eq_false (show ¬ (w.bits - r ≤ i ∧ i ≤ w.bits - r + s) by omega)]
            rfl
          · rw [decide_eq_false c, signExt_bits x (s + 1) _ (by omega) (by omega) (by omega)]
            by_cases c2 : i < w.bits - r + s + 1
            · rw [ite_eq_left c2, ite_eq_left (show i - (w.bits - r) < s + 1 by omega), decide_eq_true (show i - (w.bits - r) < 64 by omega),
                decide_eq_true (show w.bits - r ≤ i ∧ i ≤ w.bits - r + s by omega)]
              rfl
            · rw [ite_eq_right c2, ite_eq_right (show ¬ i - (w.bits - r) < s + 1 by omega), Nat.add_sub_cancel, decide_eq_true (show s < 64 by omega)]
              rfl
        rw [e] at g
        exact g
      · exact cut_top hR w _

end A64Safe.Ub
