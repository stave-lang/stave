import Checked.Sources

/-! # Sources a defining instruction states, and `stated` -/

namespace Checked

open W128

theorem emod_le_self' {a b : Int} (h : 0 ≤ a) (hb : 0 < b) : a % b ≤ a := by
  have e := Int.emod_def a b
  have hq : 0 ≤ a / b := Int.ediv_nonneg h (Int.le_of_lt hb)
  have : 0 ≤ b * (a / b) := Int.mul_nonneg (Int.le_of_lt hb) hq
  omega

theorem and_le_both {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((a.toNat &&& b.toNat : Nat) : Int) ≤ a ∧ ((a.toNat &&& b.toNat : Nat) : Int) ≤ b := by
  have h1 : a.toNat &&& b.toNat ≤ a.toNat := Nat.and_le_left
  have h2 : a.toNat &&& b.toNat ≤ b.toNat := Nat.and_le_right
  omega

theorem toInt_of_hi0 {c : W128} (h : c.hi = 0) : c.toInt = c.lo.toNat := by
  have hl := c.lo.toNat_lt
  unfold toInt toNat
  rw [h]
  simp only [UInt64.toNat_zero, Nat.zero_mul, Nat.zero_add]
  rw [ite_eq_left (by omega)]

theorem widen_range {s1 s2 : Bool} {b1 b2 : Nat} (h1 : b1 = 8 ∨ b1 = 16 ∨ b1 = 32 ∨ b1 = 64)
    (h2 : b2 = 8 ∨ b2 = 16 ∨ b2 = 32 ∨ b2 = 64)
    (hw : ((s1 == s2 && decide (b1 ≥ b2)) || (!s2 && s1 && decide (b1 > b2))) = true) :
    loZ s1 b1 ≤ loZ s2 b2 ∧ hiZ s2 b2 ≤ hiZ s1 b1 := by
  rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl <;>
    cases s1 <;> cases s2 <;> simp_all [loZ, hiZ]

/-- One-step bounds: `v ≤ x`, `v ≤ y - 1`. -/
theorem le_fact {σ : Env} {v : Nat} {p : ValOff} {z x : Int} (hv : nodeInt σ (nodeVal v) = z)
    (hx : x = nodeInt σ p.n + p.k.toInt) (h : z ≤ x) : nodeInt σ (nodeVal v) - nodeInt σ p.n ≤ p.k.toInt := by
  omega

theorem le_m1_fact {σ : Env} {v : Nat} {p : ValOff} {z x : Int} (hk : B64 p.k.toInt)
    (hv : nodeInt σ (nodeVal v) = z) (hx : x = nodeInt σ p.n + p.k.toInt) (h : z ≤ x - 1) :
    nodeInt σ (nodeVal v) - nodeInt σ p.n ≤ (addRaw p.k neg1).toInt := by
  rw [addRaw_sm (b100 hk) (by rw [neg1_toInt]; exact b100_m1), neg1_toInt]
  clear hk
  omega

theorem PostFact.valIte {P : Prog} {I : Inst} {σ : Env} {xs : List Val} {c : Prop} [Decidable c] {x : Val}
    {k : StaveCore.Trap} {v : Nat} (h : PostFact P I σ) (hx : evalArgs P.fn σ I.args = some xs)
    (hr : I.res = some v) (hs : instSem P.M P.fn I xs = if c then .val x else .trap k) : σ v = some x := by
  by_cases hc : c
  · rw [ite_eq_left hc] at hs; exact h.val hx hs hr
  · rw [ite_eq_right hc] at hs; exact absurd hs (h.notTrap hx k)

theorem arithK_kst {cx : Cx} {o : Opnd} {s : Bool} {b : Nat} {c : W128} (h : cx.arithK o s b = some c) :
    cx.kst o = some c := by
  unfold Cx.arithK at h
  cases hk : cx.kst o with
  | none => rw [hk] at h; cases h
  | some c' => rw [hk] at h; simp only at h; split at h <;> cases h; rfl

theorem topOf_some {cx : Cx} {v : Nat} {top : W128} (h : cx.topOf v = some top) :
    (cx.intTyOf v).1 = true ∧ (cx.intTyOf v).2.1 = false := by
  unfold Cx.topOf at h
  simp only at h
  by_cases hc : (!(cx.intTyOf v).1 || (cx.intTyOf v).2.1) = true
  · rw [iteT hc] at h; cases h
  · simpa using hc

/-- A `shared_param` at a reachable point holds an `sref` (`Frozen`), or a fat pointer when its
pointee is a slice. -/
theorem sharedParam_val {cx : Cx} {σ0 σ : Env} {b i : Nat} (hI : Inv cx.prog σ0 b i σ) {p t : Nat} {xp : Val}
    (h : cx.sharedParam p = some t) (hp : σ p = some xp) : (∃ fld, xp = .sref fld) ∨ ∃ n, xp = .slice n := by
  obtain ⟨t', ht', hok⟩ := hI.typed p xp hp
  have ht'' : cx.fn.valTy[p]? = some t' := ht'
  have hvt : cx.valTy p = t' := by simp [Cx.valTy, List.getD_eq_getElem?_getD, ht'']
  unfold Cx.sharedParam at h
  cases hc : cx.M.cell with
  | none => rw [hc] at h; cases h
  | some cell =>
    rw [hc] at h
    simp only at h
    by_cases hpm : p ∉ (blockAt cx.bs 0).params
    · rw [ite_eq_left hpm] at h; cases h
    rw [ite_eq_right hpm, hvt] at h
    have hpm' : p ∈ (blockAt cx.bs 0).params := by simpa using hpm
    cases hr : cx.M.types[t']? with
    | none => rw [hr] at h; cases h
    | some r =>
      rw [hr] at h
      simp only at h
      by_cases hra : (r.tag == TK_REF && r.a == 0) = true
      · rw [iteT hra] at h
        simp only [Bool.and_eq_true, beq_iff_eq] at hra
        cases hri : cx.M.types[r.b]? with
        | none => rw [hri] at h; cases h
        | some ri =>
          rw [hri] at h
          simp only at h
          by_cases hc2 : (ri.tag == TK_ADT && ri.a == cell) = true
          · rw [iteT hc2] at h; cases h
          simp only [Bool.and_eq_true, beq_iff_eq] at hc2
          by_cases hsl : sliceLike cx.M r.b
          · right
            have hok' : ValOk cx.M t' xp := hok
            unfold ValOk at hok'
            rw [hr] at hok'
            simp only at hok'
            have n1 : ¬ r.tag = TK_INT := by rw [hra.1]; decide
            have n2 : ¬ r.tag = TK_BOOL := by rw [hra.1]; decide
            rw [ite_eq_right n1, ite_eq_right n2, ite_eq_left (.inr (.inr ⟨hra.1, hsl⟩))] at hok'
            exact hok'
          · left
            have hfr : FrozenRef cx.M t' := by
              unfold FrozenRef; rw [hr]
              refine ⟨hra.1, hra.2, ?_, hsl⟩
              unfold sharedNonCell; rw [hc, hri]; exact hc2
            exact hI.frozen p xp hpm' (by rw [← hI.entry p hpm']; exact hp) t' ht'' hfr
      · rw [iteF hra] at h; cases h

section
variable {M : Module} {w : FnWitness} {cx : Cx} {σ0 σ : Env} {blk inst i : Nat}

theorem definedSpan_spec (H : Here M w cx σ0 blk inst i σ) {q v : Nat} {I : Inst}
    (h : cx.definedSpan q blk inst = .ok (v, I)) :
    PostFact cx.prog I σ ∧ I.res = some v ∧ (∀ a, Opnd.val a ∈ I.args → AvailV cx.prog a blk i) := by
  unfold Cx.definedSpan at h
  cases hq : cx.fl[q]? with
  | none => rw [hq] at h; cases h
  | some e =>
    obtain ⟨d, j, I'⟩ := e
    rw [hq] at h
    simp only at h
    cases hr : I'.res with
    | none => rw [hr] at h; cases h
    | some v' =>
      rw [hr] at h
      simp only at h
      by_cases hb : (!cx.before q blk inst) = true
      · rw [iteT hb] at h; cases h
      rw [iteF hb] at h
      cases h
      have ⟨hav, hins, hd⟩ := H.before (by simpa using hb) hq
      exact ⟨H.post hav hd hins, hr, fun a ha => availV_of_use H.wf hav H.inv.reach hd hins ha⟩

/-! ## ARITH -/

theorem arith_x_c (_H : Here M w cx σ0 blk inst i σ) {I : Inst} {v : Nat} {o0 o1 : Opnd} {xo : ValOff} {cy : W128}
    {t : Bool × Nat} {lo hi : Int} (hpf : PostFact cx.prog I σ) (hres : I.res = some v) (ha : I.args = [o0, o1])
    (hrt : resInt cx.M cx.fn I = some t) (hk : cx.kst o1 = some cy) (hxo : Denotes cx.fn σ o0 xo lo hi)
    (hop : I.op = .add ∨ I.op = .sub) :
    nodeInt σ (nodeVal v) = nodeInt σ xo.n + xo.k.toInt + (if (I.op == .sub) = true then -cy.toInt else cy.toInt) := by
  obtain ⟨xs, hxs⟩ := hpf.args
  have hxs' : evalArgs cx.fn σ [o0, o1] = some xs := by rw [← ha]; exact hxs
  obtain ⟨x0, x1, rfl, h0, h1⟩ := evalArgs_two hxs'
  rw [evalO_konst hk] at h1; cases h1
  obtain ⟨a, rfl, ea, _⟩ := hxo x0 h0
  rcases hop with hop | hop
  · have hs : instSem cx.prog.M cx.prog.fn I [.int a, .int cy.toInt] = _ := instSem_add hop hrt
    rw [nodeInt_val σ (hpf.valIte hxs hres hs), hop]
    simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte]; omega
  · have hs : instSem cx.prog.M cx.prog.fn I [.int a, .int cy.toInt] = _ := instSem_sub hop hrt
    rw [nodeInt_val σ (hpf.valIte hxs hres hs), hop]
    simp only [beq_self_eq_true, ↓reduceIte]; omega

theorem arith_c_y (_H : Here M w cx σ0 blk inst i σ) {I : Inst} {v : Nat} {o0 o1 : Opnd} {yo : ValOff} {c0 : W128}
    {t : Bool × Nat} {lo hi : Int} (hpf : PostFact cx.prog I σ) (hres : I.res = some v) (ha : I.args = [o0, o1])
    (hrt : resInt cx.M cx.fn I = some t) (hk : cx.kst o0 = some c0) (hyo : Denotes cx.fn σ o1 yo lo hi)
    (hop : I.op = .add) :
    nodeInt σ (nodeVal v) = nodeInt σ yo.n + yo.k.toInt + (if false = true then -c0.toInt else c0.toInt) := by
  obtain ⟨xs, hxs⟩ := hpf.args
  have hxs' : evalArgs cx.fn σ [o0, o1] = some xs := by rw [← ha]; exact hxs
  obtain ⟨x0, x1, rfl, h0, h1⟩ := evalArgs_two hxs'
  rw [evalO_konst hk] at h0; cases h0
  obtain ⟨b, rfl, eb, _⟩ := hyo x1 h1
  have hs : instSem cx.prog.M cx.prog.fn I [.int c0.toInt, .int b] = _ := instSem_add hop hrt
  rw [nodeInt_val σ (hpf.valIte hxs hres hs)]
  simp only [Bool.false_eq_true, ↓reduceIte]; omega

theorem stArith_sound (H : Here M w cx σ0 blk inst i σ) {q v : Nat} {I : Inst}
    (hsp : cx.definedSpan q blk inst = .ok (v, I)) {st : List Triple} (h : cx.stArith v I = .ok st) : StOk σ st := by
  have ⟨hpf, hres, _⟩ := definedSpan_spec H hsp
  unfold Cx.stArith at h
  by_cases ht : (!(cx.intTyOf v).1) = true
  · rw [iteT ht] at h; cases h
  rw [iteF ht] at h
  have ht' : (cx.intTyOf v).1 = true := by simpa using ht
  have hrt := intTyOf_resInt H.ok ht' hres
  have hw := intTyOf_width v ht'
  match ha : I.args, h with
  | [o0, o1], h =>
    simp only at h
    obtain ⟨st1, h1, h⟩ := E.bind_ok h
    obtain ⟨st2, h2, h⟩ := E.bind_ok h
    unfold Cx.arithXC at h1
    unfold Cx.arithCY at h2
    have hs1 : StOk σ st1 := by
      cases hk : cx.arithK o1 (cx.intTyOf v).2.1 (cx.intTyOf v).2.2 with
      | none => rw [hk] at h1; cases h1; exact StOk.nil σ
      | some cy =>
        rw [hk] at h1
        simp only at h1
        by_cases hop : (I.op == .add || I.op == .sub) = true
        · rw [iteT hop] at h1
          obtain ⟨xo, hxo, h1⟩ := E.bind_ok h1
          cases h1
          have ⟨hkx, dx, _⟩ := tOp_spec H.inv.typed hw hxo
          have hop' : I.op = .add ∨ I.op = .sub := by simpa using hop
          have kb := kst_bound (arithK_kst hk)
          exact eqK_fact hkx kb (arith_x_c H hpf hres ha hrt (arithK_kst hk) dx hop') (StOk.nil σ)
        · rw [iteF hop] at h1; cases h1; exact StOk.nil σ
    have hs2 : StOk σ st2 := by
      by_cases hadd : (I.op == .add) = true
      · rw [iteT hadd] at h2
        cases hk : cx.arithK o0 (cx.intTyOf v).2.1 (cx.intTyOf v).2.2 with
        | none => rw [hk] at h2; cases h2; exact hs1
        | some c0 =>
          rw [hk] at h2
          simp only at h2
          obtain ⟨yo, hyo, h2⟩ := E.bind_ok h2
          cases h2
          have ⟨hky, dy, _⟩ := tOp_spec H.inv.typed hw hyo
          have kb := kst_bound (arithK_kst hk)
          exact eqK_fact hky kb (arith_c_y H hpf hres ha hrt (arithK_kst hk) dy (by simpa using hadd)) hs1
      · rw [iteF hadd] at h2; cases h2; exact hs1
    by_cases hz : (st2.length == 0) = true
    · rw [iteT hz] at h; cases h
    · rw [iteF hz] at h; cases h; exact hs2
  | [], h | [_], h | _ :: _ :: _ :: _, h => simp only at h; cases h

/-! ## SLICE_LEN, SLICE_MAKE -/

theorem stSliceLen_sound (H : Here M w cx σ0 blk inst i σ) {q v : Nat} {I : Inst}
    (hsp : cx.definedSpan q blk inst = .ok (v, I)) {st : List Triple} (h : cx.stSliceLen v I = .ok st) :
    StOk σ st := by
  have ⟨hpf, hres, _⟩ := definedSpan_spec H hsp
  unfold Cx.stSliceLen at h
  match ha : I.args, h with
  | [.val s], h =>
    simp only at h
    by_cases hop : (I.op != .sliceLen) = true
    · rw [iteT hop] at h; cases h
    rw [iteF hop] at h
    by_cases hn : (cx.topOf v).isNone = true
    · rw [iteT hn] at h; cases h
    rw [iteF hn] at h
    cases h
    have hop' : I.op = .sliceLen := by simpa using hop
    obtain ⟨xs, hxs⟩ := hpf.args
    have hxs' : evalArgs cx.fn σ [.val s] = some xs := by rw [← ha]; exact hxs
    obtain ⟨x, rfl, hx⟩ := evalArgs_one hxs'
    have hs : instSem cx.prog.M cx.prog.fn I [x] = _ := instSem_sliceLen hop'
    refine pairEq_fact ?_ (StOk.nil σ)
    rw [nodeInt_val σ (hpf.val hxs hs hres), nodeInt_len σ (show σ s = some x from hx)]
  | [], h | [.const _], h | _ :: _ :: _, h => simp only at h; cases h

theorem stSliceMake_sound (H : Here M w cx σ0 blk inst i σ) {q v : Nat} {I : Inst}
    (hsp : cx.definedSpan q blk inst = .ok (v, I)) {st : List Triple} (h : cx.stSliceMake v I = .ok st) :
    StOk σ st := by
  have ⟨hpf, hres, _⟩ := definedSpan_spec H hsp
  unfold Cx.stSliceMake at h
  match ha : I.args, h with
  | [o0, o1], h =>
    simp only at h
    by_cases hop : (I.op != .sliceMake) = true
    · rw [iteT hop] at h; cases h
    rw [iteF hop] at h
    obtain ⟨n, hn, h⟩ := E.bind_ok h
    cases h
    have hop' : I.op = .sliceMake := by simpa using hop
    have ⟨hk, dn⟩ := uOp_spec H.inv.typed hn
    obtain ⟨xs, hxs⟩ := hpf.args
    have hxs' : evalArgs cx.fn σ [o0, o1] = some xs := by rw [← ha]; exact hxs
    obtain ⟨x0, x1, rfl, _, h1⟩ := evalArgs_two hxs'
    obtain ⟨z, rfl, ez, hz0, _⟩ := dn x1 h1
    have hs : instSem cx.prog.M cx.prog.fn I [x0, .int z] = _ := instSem_sliceMake hop' hz0
    refine eqK_fact hk b64_zero ?_ (StOk.nil σ)
    have hv := hpf.val hxs hs hres
    rw [nodeInt_len σ hv]
    simp only [lenOf, Bool.false_eq_true, ↓reduceIte, zero_toInt]
    omega
  | [], h | [_], h | _ :: _ :: _ :: _, h => simp only at h; cases h

/-! ## SUB_SAT -/

theorem subsat_fact {σ : Env} {v : Nat} {pn : ValOff} {c : W128} {a : Int} {t : Bool × Nat}
    (hk : B64 pn.k.toInt) (hc : B64 c.toInt) (hc0 : 0 ≤ c.toInt) (ha : a = nodeInt σ pn.n + pn.k.toInt)
    (hhi : a ≤ hiZ t.1 t.2) (hz : nodeInt σ (nodeVal v) = clamp t (a - c.toInt)) :
    nodeInt σ pn.n - nodeInt σ (nodeVal v) ≤ (subRaw c pn.k).toInt := by
  have h1 := clamp_ge (t := t) (z := a - c.toInt) (by omega)
  rw [subRaw_sm (b100 hc) (b100 hk)]
  clear hk hc
  omega

theorem stSubSat_sound (H : Here M w cx σ0 blk inst i σ) {q v : Nat} {I : Inst}
    (hsp : cx.definedSpan q blk inst = .ok (v, I)) {st : List Triple} (h : cx.stSubSat v I = .ok st) :
    StOk σ st := by
  have ⟨hpf, hres, _⟩ := definedSpan_spec H hsp
  unfold Cx.stSubSat at h
  match ha : I.args, h with
  | [o0, o1], h =>
    simp only at h
    cases hk : cx.kst o1 with
    | none => rw [hk] at h; cases h
    | some c =>
      rw [hk] at h
      simp only at h
      by_cases hop : (I.op != .subSat || c.negBit) = true
      · rw [iteT hop] at h; cases h
      rw [iteF hop] at h
      by_cases hn : (cx.topOf v).isNone = true
      · rw [iteT hn] at h; cases h
      rw [iteF hn] at h
      obtain ⟨pn, hpn, h⟩ := E.bind_ok h
      cases h
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not, Bool.not_eq_true] at hop
      have hc0 : 0 ≤ c.toInt := by have := negBit_iff c; rw [hop.2] at this; simp only [Bool.false_eq_true, false_iff] at this; omega
      cases htop : cx.topOf v with
      | none => rw [htop] at hn; cases hn rfl
      | some top =>
        have ⟨ht1, _⟩ := topOf_some htop
        have hrt := intTyOf_resInt H.ok ht1 hres
        have ⟨hkp, dp⟩ := uOp_spec H.inv.typed hpn
        obtain ⟨xs, hxs⟩ := hpf.args
        have hxs' : evalArgs cx.fn σ [o0, o1] = some xs := by rw [← ha]; exact hxs
        obtain ⟨x0, x1, rfl, h0, h1⟩ := evalArgs_two hxs'
        rw [evalO_konst hk] at h1; cases h1
        obtain ⟨a, rfl, ea, _⟩ := dp x0 h0
        have hs : instSem cx.prog.M cx.prog.fn I [.int a, .int c.toInt] = _ := instSem_subSat hop.1 hrt
        by_cases hin : inR ((cx.intTyOf v).2.1, (cx.intTyOf v).2.2) a ∧ inR ((cx.intTyOf v).2.1, (cx.intTyOf v).2.2) c.toInt
        · rw [ite_eq_left hin] at hs
          have hv := nodeInt_val σ (hpf.val hxs hs hres)
          exact (StOk.nil σ).push (subsat_fact hkp (kst_bound hk) hc0 ea hin.1.2 hv)
        · rw [ite_eq_right hin] at hs
          exact absurd hs (hpf.notStuck hxs)
  | [], h | [_], h | _ :: _ :: _ :: _, h => simp only at h; cases h

/-! ## BITS -/

theorem shr_toInt {top c : W128} {bits : Nat} (h1 : c.hi = 0) (h2 : c.lo.toNat < bits) (h3 : top.hi = 0) (h4 : bits ≤ 64)
    (h5 : top.toInt < 2 ^ 64) : (⟨0, top.lo >>> c.lo⟩ : W128).toInt = top.toInt / 2 ^ c.toInt.toNat ∧ c.toInt = c.lo.toNat := by
  have e1 : top.toInt = top.lo.toNat := by rw [toInt_hilo, h3]; simp [sgn64]
  have e2 : c.toInt = c.lo.toNat := by rw [toInt_hilo, h1]; simp [sgn64]
  refine ⟨?_, e2⟩
  rw [e1, e2, toInt_hilo]
  have : (top.lo >>> c.lo).toNat = top.lo.toNat / 2 ^ c.lo.toNat := by
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]
  simp [sgn64, this]

theorem stShift_ok (H : Here M w cx σ0 blk inst i σ) {v : Nat} {o0 o1 : Opnd} {top : W128} {st : List Triple} {a k : Int}
    (ht : cx.topOf v = some top) (h0 : evalO cx.fn σ o0 = some (.int a)) (h1 : evalO cx.fn σ o1 = some (.int k))
    (hv : nodeInt σ (nodeVal v) = a / 2 ^ k.toNat) (h : StOk σ st) : StOk σ (cx.stShift v o0 o1 top st) := by
  unfold Cx.stShift
  split
  · rename_i cy p hk hp
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      have ⟨t1, _⟩ := topOf_some ht
      have hw := intTyOf_width v t1
      have et : top = (intRange false (cx.intTyOf v).2.2).2 := by
        unfold Cx.topOf at ht
        simp only at ht
        split at ht
        · cases ht
        · cases ht; rfl
      have r := (intRange_toInt false _ hw).2
      rw [← et] at r
      have ⟨_, d, _⟩ := tOp_spec H.inv.typed hw hp
      obtain ⟨z, e, _, _, hz⟩ := d _ h0
      cases e
      rw [evalO_konst hk] at h1
      cases h1
      have hs : hiZ false (cx.intTyOf v).2.2 < 2 ^ 64 := by
        rcases hw with e | e | e | e <;> rw [e] <;> decide
      obtain ⟨e1, _⟩ := shr_toInt (top := top) hc.1.1 hc.1.2 hc.2 (by omega) (by omega)
      refine h.push ?_
      rw [e1, hv, r]
      have : nodeInt σ NZERO = 0 := rfl
      rw [this, Int.sub_zero]
      exact Int.ediv_le_ediv (Int.pow_pos (by decide)) hz
    · exact h
  · exact h

theorem stBits_sound (H : Here M w cx σ0 blk inst i σ) {q v : Nat} {I : Inst}
    (hsp : cx.definedSpan q blk inst = .ok (v, I)) {st : List Triple} (h : cx.stBits v I = .ok st) :
    StOk σ st := by
  have ⟨hpf, hres, _⟩ := definedSpan_spec H hsp
  unfold Cx.stBits at h
  cases htop : cx.topOf v with
  | none => rw [htop] at h; cases h
  | some top =>
    rw [htop] at h
    simp only at h
    have ⟨ht1, ht2⟩ := topOf_some htop
    have hrt := intTyOf_resInt H.ok ht1 hres
    rw [ht2] at hrt
    match ha : I.args, h with
    | [o0, o1], h =>
      simp only at h
      by_cases hop : (!(I.op == .and || I.op == .rem || I.op == .shr)) = true
      · rw [iteT hop] at h; cases h
      rw [iteF hop] at h
      have hop' : I.op = .and ∨ I.op = .rem ∨ I.op = .shr := by
        simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hop
        by_cases a1 : I.op = .and
        · exact .inl a1
        by_cases a2 : I.op = .rem
        · exact .inr (.inl a2)
        refine .inr (.inr (Classical.byContradiction fun a3 => ?_))
        simp_all
      obtain ⟨px, hpx, h⟩ := E.bind_ok h
      have ⟨hkx, dx⟩ := uOp_spec H.inv.typed (typedOp_uOp hpx)
      obtain ⟨xs, hxs⟩ := hpf.args
      have hxs' : evalArgs cx.fn σ [o0, o1] = some xs := by rw [← ha]; exact hxs
      obtain ⟨x0, x1, rfl, h0, h1⟩ := evalArgs_two hxs'
      obtain ⟨a, rfl, ea, ha0, _⟩ := dx x0 h0
      by_cases hshr : (I.op == .shr) = true
      · rw [iteT hshr] at h
        cases h
        have hshr' : I.op = .shr := by simpa using hshr
        cases x1 with
        | int k =>
          have hs : instSem cx.prog.M cx.prog.fn I [.int a, .int k] = _ := instSem_shr hshr' hrt
          by_cases hk : 0 ≤ k ∧ k < ((cx.intTyOf v).2.2 : Int)
          · rw [ite_eq_left hk, ite_eq_left ha0] at hs
            have hv := nodeInt_val σ (hpf.val hxs hs hres)
            exact stShift_ok H htop h0 h1 hv ((StOk.nil σ).push (le_fact hv ea (Int.ediv_le_self _ ha0)))
          · rw [ite_eq_right hk] at hs; exact absurd hs (hpf.notTrap hxs _)
        | _ =>
          refine absurd (instSem_shr_other (M := cx.prog.M) (fn := cx.prog.fn) hshr' ?_) (hpf.notStuck hxs)
          intro a' k' e; simp at e
      rw [iteF hshr] at h
      obtain ⟨py, hpy, h⟩ := E.bind_ok h
      by_cases hz : (I.op == .rem && py.n.k == ND_ZERO && lt py.k one) = true
      · rw [iteT hz] at h; cases h
      rw [iteF hz] at h
      cases h
      have ⟨hky, dy⟩ := uOp_spec H.inv.typed (typedOp_uOp hpy)
      obtain ⟨b, rfl, eb, hb0, _⟩ := dy x1 h1
      by_cases hand : (I.op == .and) = true
      · have hand' : I.op = .and := by simpa using hand
        rw [iteT hand]
        have hs : instSem cx.prog.M cx.prog.fn I [.int a, .int b] = _ := instSem_and hand' hrt ha0 hb0
        have hv := nodeInt_val σ (hpf.val hxs hs hres)
        have ⟨l1, l2⟩ := and_le_both ha0 hb0
        exact ((StOk.nil σ).push (le_fact hv ea l1)).push (le_fact hv eb l2)
      · rw [iteF hand]
        have hrem : I.op = .rem := by
          rcases hop' with e | e | e
          · simp [e] at hand
          · exact e
          · simp [e] at hshr
        by_cases hb : b = 0
        · subst hb
          have hs : instSem cx.prog.M cx.prog.fn I [.int a, .int 0] = _ := instSem_rem0 hrem
          exact absurd hs (hpf.notTrap hxs _)
        have hbp : 0 < b := by omega
        have hs : instSem cx.prog.M cx.prog.fn I [.int a, .int b] = _ := instSem_rem hrem hrt ha0 hbp
        have hv := nodeInt_val σ (hpf.val hxs hs hres)
        have l2 : a % b ≤ b - 1 := by have := Int.emod_lt_of_pos a hbp; omega
        exact ((StOk.nil σ).push (le_fact hv ea (emod_le_self' ha0 hbp))).push (le_m1_fact hky hv eb l2)
    | [], h | [_], h | _ :: _ :: _ :: _, h => simp only at h; cases h

/-! ## CAST -/

theorem stCast_sound (H : Here M w cx σ0 blk inst i σ) {q v : Nat} {I : Inst}
    (hsp : cx.definedSpan q blk inst = .ok (v, I)) {st : List Triple} (h : cx.stCast v I = .ok st) :
    StOk σ st := by
  have ⟨hpf, hres, _⟩ := definedSpan_spec H hsp
  unfold Cx.stCast at h
  match ha : I.args, h with
  | [.val x], h =>
    simp only at h
    by_cases hop : (!(I.op == .cast || I.op == .castWrap || I.op == .castSat)) = true
    · rw [iteT hop] at h; cases h
    rw [iteF hop] at h
    by_cases hty : (!(cx.intTyOf v).1 || !(cx.intTyOf x).1) = true
    · rw [iteT hty] at h; cases h
    rw [iteF hty] at h
    by_cases hwd : (!Cx.castWidens (cx.intTyOf v) (cx.intTyOf x)) = true
    · rw [iteT hwd] at h; cases h
    rw [iteF hwd] at h
    cases h
    have hop' : I.op = .cast ∨ I.op = .castWrap ∨ I.op = .castSat := by
      by_cases a1 : I.op = .cast
      · exact .inl a1
      by_cases a2 : I.op = .castWrap
      · exact .inr (.inl a2)
      refine .inr (.inr (Classical.byContradiction fun a3 => ?_))
      simp_all
    have ⟨tv, tx⟩ : (cx.intTyOf v).1 = true ∧ (cx.intTyOf x).1 = true := by simpa using hty
    have hwd' : Cx.castWidens (cx.intTyOf v) (cx.intTyOf x) = true := by simpa using hwd
    have hrt := intTyOf_resInt H.ok tv hres
    obtain ⟨xs, hxs⟩ := hpf.args
    have hxs' : evalArgs cx.fn σ [.val x] = some xs := by rw [← ha]; exact hxs
    obtain ⟨x0, rfl, hx⟩ := evalArgs_one hxs'
    have hx' : σ x = some x0 := hx
    obtain ⟨z, rfl, l1, l2⟩ := intTyOf_val H.inv.typed tx hx'
    have ⟨r1, r2⟩ := widen_range (intTyOf_width v tv) (intTyOf_width x tx) hwd'
    have hs : instSem cx.prog.M cx.prog.fn I [.int z] = _ := instSem_cast hop' hrt ⟨Int.le_trans r1 l1, Int.le_trans l2 r2⟩
    refine pairEq_fact ?_ (StOk.nil σ)
    rw [nodeInt_val σ (hpf.val hxs hs hres), nodeInt_val σ hx']
  | [], h | [.const _], h | _ :: _ :: _, h => simp only at h; cases h

/-! ## FIELD_LOAD -/

theorem stFieldLoad_sound (H : Here M w cx σ0 blk inst i σ) {q v : Nat} {I : Inst}
    (hsp : cx.definedSpan q blk inst = .ok (v, I)) {st : List Triple} (h : cx.stFieldLoad v I = .ok st) :
    StOk σ st := by
  have ⟨hpf, hres, havs⟩ := definedSpan_spec H hsp
  unfold Cx.stFieldLoad at h
  by_cases hop : (I.op != .load) = true
  · rw [iteT hop] at h; cases h
  rw [iteF hop] at h
  have hop' : I.op = .load := by simpa using hop
  match ha : I.args, h with
  | [.val a], h =>
    simp only at h
    cases hda : (if a < cx.nv then cx.defInst a else none) with
    | none => rw [hda] at h; cases h
    | some fa =>
      rw [hda] at h
      simp only at h
      have hda' : cx.defInst a = some fa := by
        by_cases e : a < cx.nv
        · rw [ite_eq_left e] at hda; exact hda
        · rw [ite_eq_right e] at hda; cases hda
      cases hFI : cx.instAt fa with
      | none => rw [hFI] at h; cases h
      | some FI =>
        rw [hFI] at h
        simp only at h
        by_cases hfop : (FI.op != .addrField) = true
        · rw [iteT hfop] at h; cases h
        rw [iteF hfop] at h
        have hfop' : FI.op = .addrField := by simpa using hfop
        match hfa : FI.args, h with
        | [.val p, ko], h =>
          simp only at h
          cases hsp' : cx.sharedParam p with
          | none => rw [hsp'] at h; cases h
          | some tp =>
            rw [hsp'] at h
            simp only at h
            cases hk : cx.kst ko with
            | none => rw [hk] at h; cases h
            | some fk =>
              rw [hk] at h
              simp only at h
              by_cases hb : (fk.hi != 0 || decide (fk.lo.toNat > 0xffffffff)) = true
              · rw [iteT hb] at h; cases h
              rw [iteF hb] at h
              have hhi : fk.hi = 0 := by simp at hb; exact hb.1
              unfold Cx.fieldNode at h
              by_cases hti : (!(cx.intTyOf v).1) = true
              · rw [iteT hti] at h; cases h
              rw [iteF hti] at h
              cases h
              have hti' : (cx.intTyOf v).1 = true := by simpa using hti
              have hav : AvailV cx.prog a blk i := havs a (by rw [ha]; simp)
              have ⟨fpf, fres, _⟩ := H.defOf hav hda' hFI
              obtain ⟨ys, hys⟩ := fpf.args
              have hys' : evalArgs cx.fn σ [.val p, ko] = some ys := by rw [← hfa]; exact hys
              obtain ⟨xp, xk, rfl, hp, hkv⟩ := evalArgs_two hys'
              rw [evalO_konst hk, toInt_of_hi0 hhi] at hkv; cases hkv
              have hp' : σ p = some xp := hp
              obtain ⟨fld, rfl⟩ : ∃ fld, xp = .sref fld := by
                rcases sharedParam_val H.inv hsp' hp' with h | ⟨n, rfl⟩
                · exact h
                · exact absurd (instSem_addrField_slice hfop') (fpf.notStuck hys)
              have hs1 : instSem cx.prog.M cx.prog.fn FI [.sref fld, .int (fk.lo.toNat : Int)] = _ :=
                instSem_addrField hfop' (Int.natCast_nonneg _)
              have hva := fpf.val hys hs1 fres
              simp only [Int.toNat_natCast] at hva
              obtain ⟨xs, hxs⟩ := hpf.args
              have hxs' : evalArgs cx.fn σ [.val a] = some xs := by rw [← ha]; exact hxs
              obtain ⟨xa, rfl, hxa⟩ := evalArgs_one hxs'
              have hxa' : σ a = some xa := hxa
              rw [hva] at hxa'; cases hxa'
              have hrt := intTyOf_resInt H.ok hti' hres
              have hs2 : instSem cx.prog.M cx.prog.fn I [.fptr fld fk.lo.toNat] = _ :=
                instSem_load hop' (by rw [show resInt cx.prog.M cx.prog.fn I = _ from hrt]; rfl)
              refine pairEq_fact ?_ (StOk.nil σ)
              rw [nodeInt_val σ (hpf.val hxs hs2 hres), nodeInt_field σ hp']
        | [], h | [_], h | [.const _, _], h | _ :: _ :: _ :: _, h => simp only at h; cases h
  | [], h | [.const _], h | _ :: _ :: _, h => simp only at h; cases h

/-! ## Every source -/

theorem stated_sound (H : Here M w cx σ0 blk inst i σ) {e : WEdge} {st : List Triple}
    (h : cx.stated w e blk inst = .ok st) : StOk σ st := by
  unfold Cx.stated at h
  simp only at h
  by_cases h1 : (e.sk == SRC_BRANCH) = true
  · rw [iteT h1] at h; exact stBranch_sound H h
  rw [iteF h1] at h
  by_cases h2 : (e.sk == SRC_ASSERT) = true
  · rw [iteT h2] at h; cases h
  rw [iteF h2] at h
  by_cases h3 : (e.sk == SRC_CHECK) = true
  · rw [iteT h3] at h; exact stCheck_sound H h
  rw [iteF h3] at h
  by_cases h4 : (e.sk == SRC_RANGE) = true
  · rw [iteT h4] at h; exact stRange_sound H h
  rw [iteF h4] at h
  by_cases h5 : (e.sk == SRC_REQUIRES) = true
  · rw [iteT h5] at h; exact stRequires_sound H h
  rw [iteF h5] at h
  by_cases h6 : (e.sk == SRC_ENSURES || e.sk == SRC_ARG) = true
  · rw [iteT h6] at h; cases h
  rw [iteF h6] at h
  obtain ⟨⟨v, I⟩, hsp, h⟩ := E.bind_ok h
  simp only at h
  by_cases k1 : (e.sk == SRC_ARITH) = true
  · rw [iteT k1] at h; exact stArith_sound H hsp h
  rw [iteF k1] at h
  by_cases k2 : (e.sk == SRC_SLICE_LEN) = true
  · rw [iteT k2] at h; exact stSliceLen_sound H hsp h
  rw [iteF k2] at h
  by_cases k3 : (e.sk == SRC_SLICE_MAKE) = true
  · rw [iteT k3] at h; exact stSliceMake_sound H hsp h
  rw [iteF k3] at h
  by_cases k4 : (e.sk == SRC_SUB_SAT) = true
  · rw [iteT k4] at h; exact stSubSat_sound H hsp h
  rw [iteF k4] at h
  by_cases k5 : (e.sk == SRC_BITS) = true
  · rw [iteT k5] at h; exact stBits_sound H hsp h
  rw [iteF k5] at h
  by_cases k6 : (e.sk == SRC_CAST) = true
  · rw [iteT k6] at h; exact stCast_sound H hsp h
  rw [iteF k6] at h
  by_cases k7 : (e.sk == SRC_FIELD_LOAD) = true
  · rw [iteT k7] at h; exact stFieldLoad_sound H hsp h
  rw [iteF k7] at h
  cases h

end

end Checked
