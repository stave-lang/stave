import Checked.Bridge

/-!
# The meaning of nodes and inequalities, and what holds at a point

A node denotes an integer in an environment: `VAL v` the int bound to `v`, `LEN v` the length
of the slice bound to `v`, `FIELD p k` field `k` behind the shared reference `p`, `ZERO` zero.
Anything undefined denotes 0; a fact never needs more, since every fact about a value comes
with that value's definition (its `PostFact`) or its type (`RANGE`), and 0 is in every type.
-/

namespace Checked

open W128

def nodeInt (σ : Env) (n : Node) : Int :=
  if n.k = ND_VAL then (match σ n.a with | some (.int z) => z | _ => 0)
  else if n.k = ND_LEN then (match σ n.a with | some x => (lenOf x : Int) | none => 0)
  else if n.k = ND_FIELD then (match σ n.a with | some (.sref fld) => fld n.b | _ => 0)
  else 0

/-- `from - to ≤ w`. -/
def TripleHolds (σ : Env) (t : Triple) : Prop := nodeInt σ t.1 - nodeInt σ t.2.1 ≤ t.2.2.toInt

def GoalHolds (σ : Env) (g : Goal) : Prop := nodeInt σ g.a - nodeInt σ g.b ≤ g.w.toInt

theorem nodeInt_zeroK (σ : Env) {n : Node} (h : n.k = ND_ZERO) : nodeInt σ n = 0 := by
  simp [nodeInt, h, ND_ZERO, ND_VAL, ND_LEN, ND_FIELD]

theorem nodeInt_NZERO (σ : Env) : nodeInt σ NZERO = 0 := nodeInt_zeroK σ rfl

theorem nodeInt_val (σ : Env) {v : Nat} {z : Int} (h : σ v = some (.int z)) : nodeInt σ (nodeVal v) = z := by
  simp [nodeInt, nodeVal, h]

theorem nodeInt_len (σ : Env) {v : Nat} {x : Val} (h : σ v = some x) : nodeInt σ (nodeLen v) = lenOf x := by
  simp [nodeInt, nodeLen, ND_VAL, ND_LEN, h]

theorem nodeInt_field (σ : Env) {p k : Nat} {fld : Nat → Int} (h : σ p = some (.sref fld)) :
    nodeInt σ ⟨ND_FIELD, p, k⟩ = fld k := by
  simp [nodeInt, ND_VAL, ND_LEN, ND_FIELD, h]

theorem one_toInt : one.toInt = 1 := by simp [one, toInt, toNat]
theorem neg1_toInt : neg1.toInt = -1 := by simp [neg1, toInt, toNat, ONES]

/-- The pre rows hold of the entry environment. -/
def PreHolds (cx : Cx) (w : FnWitness) (σ0 : Env) : Prop :=
  ∀ k g, cx.preGoal w false 0 [] k = .ok g → GoalHolds σ0 g

/-- A reachable state `run blk i σ` at the checker's point `(blk, inst)`: every instruction of
`blk` numbered below `inst` has run. -/
structure Here (M : Module) (w : FnWitness) (cx : Cx) (σ0 : Env) (blk inst i : Nat) (σ : Env) : Prop where
  ok : CxOk M w cx
  wf : WF cx.bs
  inv : Inv cx.prog σ0 blk i σ
  pt : ∀ q j I, cx.fl[q]? = some (blk, j, I) → q < inst → j < i
  pre : cx.assume = true → PreHolds cx w σ0

/-! ## Availability of definitions -/

def AvailS (P : Prog) : Site → Nat → Nat → Prop
  | .param d _, b, _ => Dom P.bs d b
  | .inst d j, b, i => AvailI P d j b i

/-- Every definition of `v` is available at `(b, i)`. -/
def AvailV (P : Prog) (v b i : Nat) : Prop := ∀ s, IsDef P.bs v s → AvailS P s b i

section
variable {P : Prog}

theorem AvailI.dom {d j b i : Nat} (h : AvailI P d j b i) : Dom P.bs d b := by
  rcases h with ⟨e, _⟩ | ⟨_, h⟩
  · subst e; exact Dom.refl _
  · exact h

theorem avail_of_domuse {d j b i : Nat} {s : Site} (ha : AvailI P d j b i) (hb : Reachable P.bs b)
    (hu : DomUse P.bs s d j) : AvailS P s b i := by
  cases s with
  | param d' k => exact Dom.trans hu ha.dom
  | inst d' j' =>
    show AvailI P d' j' b i
    rcases hu with ⟨e1, h1⟩ | ⟨e1, h1⟩ <;> rcases ha with ⟨e2, h2⟩ | ⟨e2, h2⟩
    · exact .inl ⟨e1.trans e2, by omega⟩
    · subst e1; exact .inr ⟨e2, h2⟩
    · subst e2; exact .inr ⟨e1, h1⟩
    · refine .inr ⟨?_, h1.trans h2⟩
      intro e; subst e
      exact e1 (Dom.antisymm (h1.reachable (h2.reachable hb)) h1 h2)

theorem availV_of_use (hwf : WF P.bs) {d j b i a : Nat} {I : Inst} (ha : AvailI P d j b i)
    (hb : Reachable P.bs b) (hd : d < P.bs.length) (hI : (blockAt P.bs d).insts[j]? = some I)
    (hu : Opnd.val a ∈ I.args) : AvailV P a b i := by
  obtain ⟨s, hs, hdu⟩ := hwf.instUse d j I a (ha.reachable hb) hd hI hu
  intro s' hs'
  rw [hwf.uniqueDef a s' s hs' hs]
  exact avail_of_domuse ha hb hdu

end

/-! ## Reading the context -/

section
variable {M : Module} {w : FnWitness} {cx : Cx}

theorem CxOk.instAt_some (_ : CxOk M w cx) {q : Nat} {I : Inst} (h : cx.instAt q = some I) :
    ∃ d j, cx.fl[q]? = some (d, j, I) := by
  unfold Cx.instAt at h
  cases e : cx.fl[q]? with
  | none => rw [e] at h; cases h
  | some x => rw [e] at h; simp at h; exact ⟨x.1, x.2.1, by rw [← h]⟩

theorem CxOk.fl_get (hcx : CxOk M w cx) {q d j : Nat} {I : Inst} (h : cx.fl[q]? = some (d, j, I)) :
    d < cx.bs.length ∧ (blockAt cx.bs d).insts[j]? = some I ∧ q = ilo cx.bs d + j := by
  rw [hcx.hfl] at h; exact flat_get h

theorem CxOk.defInst_def (hcx : CxOk M w cx) {v q d j : Nat} {I : Inst} (h : cx.defInst v = some q)
    (hq : cx.fl[q]? = some (d, j, I)) : I.res = some v ∧ IsDef cx.bs v (.inst d j) := by
  rw [hcx.hdefInst] at h
  obtain ⟨b', j', I', h1, h2⟩ := defInstOf_some h
  rw [← hcx.hfl, hq] at h1
  cases h1
  have ⟨hd, hI, _⟩ := hcx.fl_get hq
  exact ⟨h2, hd, I, hI, h2⟩

theorem CxOk.defInst_avail (hcx : CxOk M w cx) {v q d j b i : Nat} {I : Inst} (hav : AvailV cx.prog v b i)
    (h : cx.defInst v = some q) (hq : cx.fl[q]? = some (d, j, I)) :
    AvailI cx.prog d j b i ∧ I.res = some v ∧ (blockAt cx.bs d).insts[j]? = some I ∧ d < cx.bs.length := by
  have ⟨hr, hdef⟩ := hcx.defInst_def h hq
  have ⟨hd, hI, _⟩ := hcx.fl_get hq
  exact ⟨hav _ hdef, hr, hI, hd⟩

/-- Availability at the point from `before`. -/
theorem Here.before {σ0 σ : Env} {blk inst i q d j : Nat} {I : Inst} (H : Here M w cx σ0 blk inst i σ)
    (hb : cx.before q blk inst = true) (hq : cx.fl[q]? = some (d, j, I)) :
    AvailI cx.prog d j blk i ∧ (blockAt cx.bs d).insts[j]? = some I ∧ d < cx.bs.length := by
  have ⟨hd, hI, _⟩ := H.ok.fl_get hq
  refine ⟨?_, hI, hd⟩
  unfold Cx.before at hb
  rw [hq] at hb
  simp only at hb
  by_cases e : d = blk
  · subst e
    simp at hb
    exact .inl ⟨rfl, H.pt q j I hq hb.1⟩
  · have : (d == blk) = false := by simpa using e
    rw [this] at hb
    simp only [Bool.false_eq_true, ↓reduceIte] at hb
    exact .inr ⟨e, H.ok.enc d blk hb⟩

theorem Here.post {σ0 σ : Env} {blk inst i d j : Nat} {I : Inst} (H : Here M w cx σ0 blk inst i σ)
    (ha : AvailI cx.prog d j blk i) (hd : d < cx.bs.length) (hI : (blockAt cx.bs d).insts[j]? = some I) :
    PostFact cx.prog I σ := H.inv.inst d j I hd hI ha

end

/-! ## Types and operands -/

theorem width_bounds (s : Bool) {bits : Nat} (hb : bits = 8 ∨ bits = 16 ∨ bits = 32 ∨ bits = 64) :
    -(2 ^ 63 : Int) ≤ loZ s bits ∧ hiZ s bits ≤ 2 ^ 64 - 1 ∧ (s = false → loZ s bits = 0) := by
  rcases hb with rfl | rfl | rfl | rfl <;> cases s <;> simp [loZ, hiZ]

section
variable {cx : Cx} {σ : Env}

theorem intTyOf_width (v : Nat) (h : (cx.intTyOf v).1 = true) :
    (cx.intTyOf v).2.2 = 8 ∨ (cx.intTyOf v).2.2 = 16 ∨ (cx.intTyOf v).2.2 = 32 ∨ (cx.intTyOf v).2.2 = 64 := by
  unfold Cx.intTyOf at *
  split at h
  · cases h
  · rename_i hv
    rw [iteF hv]
    unfold intOfTy at *
    split at h
    · rename_i r _
      split at h
      · simp only [*, ↓reduceIte]; exact intWidth_cases _
      · cases h
    · cases h

theorem intTyOf_val {v : Nat} {x : Val} (hT : Typed cx.prog σ) (h : (cx.intTyOf v).1 = true) (hv : σ v = some x) :
    ∃ z, x = .int z ∧ loZ (cx.intTyOf v).2.1 (cx.intTyOf v).2.2 ≤ z ∧ z ≤ hiZ (cx.intTyOf v).2.1 (cx.intTyOf v).2.2 := by
  obtain ⟨t, ht, hok⟩ := hT v x hv
  unfold Cx.intTyOf at *
  split at h
  · cases h
  · rename_i hlt
    rw [iteF hlt]
    have hvt : cx.valTy v = t := by
      unfold Cx.valTy; simp only [Cx.prog] at ht
      rw [List.getD_eq_getElem?_getD, ht]; rfl
    rw [hvt] at h ⊢
    unfold intOfTy at *
    unfold ValOk at hok
    simp only [Cx.prog] at hok
    cases hr : cx.M.types[t]? with
    | none => rw [hr] at h; cases h
    | some r =>
      rw [hr] at h hok
      simp only at h hok ⊢
      by_cases htag : r.tag = TK_INT
      · rw [iteT htag] at hok ⊢
        obtain ⟨z, rfl, h1, h2⟩ := hok
        exact ⟨z, rfl, h1, h2⟩
      · rw [iteF htag] at h; cases h

theorem konst_spec {consts : List Const} {o : Opnd} {c : W128} (h : konst consts o = some c) :
    ∃ k, o = .const k ∧ consts[k]? = some (.int c) ∧ -(2 ^ 64 : Int) ≤ c.toInt ∧ c.toInt ≤ 2 ^ 64 := by
  unfold konst at h
  split at h
  · rename_i k
    split at h
    · rename_i w hw
      split at h
      · rename_i hc
        cases h
        refine ⟨k, rfl, hw, ?_⟩
        have h1 := UInt64.toNat_lt c.lo
        simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hc
        unfold toInt toNat
        rcases hc with (hc | hc) | ⟨hc, hl⟩
        · have e1 : c.hi.toNat = 0 := by rw [hc]; rfl
          rw [e1]; split <;> omega
        · have e1 : c.hi.toNat = 2 ^ 64 - 1 := by rw [hc]; rfl
          rw [e1]; split <;> omega
        · have e1 : c.hi.toNat = 1 := by rw [hc]; rfl
          have e2 : c.lo.toNat = 0 := by rw [hl]; rfl
          rw [e1, e2]; split <;> omega
      · cases h
    · cases h
  · cases h

theorem evalO_konst {fn : Fn} {o : Opnd} {c : W128} (h : konst fn.consts o = some c) :
    evalO fn σ o = some (.int c.toInt) := by
  obtain ⟨k, rfl, hk, _⟩ := konst_spec h
  simp [evalO, hk]

end

end Checked
