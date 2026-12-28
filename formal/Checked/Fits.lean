import Checked.Main

namespace Checked

open W128

inductive FitOp where
  | add | sub | mul | div | rem | shl | shr | neg
deriving DecidableEq, Repr

structure FitRow where
  inst : Nat
  u : W128
  v : W128
  spans : List (Nat × Nat)
deriving DecidableEq, Repr

def productFits (u v hi : W128) : Bool :=
  u.hi == 0 && v.hi == 0 && hi.hi == 0 && (v.lo == 0 || decide (u.lo ≤ hi.lo / v.lo))

namespace Cx

variable (cx : Cx)

def anyOp (o : Opnd) : E ValOff :=
  match cx.opndInfo o with
  | (0, _, _, _) => .error RJ_OPERAND
  | (1, _, _, c) => .ok ⟨NZERO, c⟩
  | _ => .ok ⟨nodeVal (vidOf o), zero⟩

def negGoals (sgn : Bool) (bits : Nat) (x : Opnd) : E (List Goal) := do
  chk sgn RJ_NOT_A_CHECK
  let p ← cx.tOp x sgn bits
  let g ← leGoal ⟨NZERO, negRaw (intRange sgn bits).2⟩ p zero
  pure [g]

def divGoals (sgn : Bool) (bits : Nat) (y : Opnd) : E (List Goal) := do
  let q ← cx.tOp y sgn bits
  let g ← leGoal ⟨NZERO, one⟩ q zero
  pure [g]

def shiftGoals (bits : Nat) (y : Opnd) : E (List Goal) := do
  let q ← cx.anyOp y
  let g0 ← leGoal q ⟨NZERO, ⟨0, UInt64.ofNat bits⟩⟩ one
  let g1 ← leGoal ⟨NZERO, zero⟩ q zero
  pure [g0, g1]

def subGoals (sgn : Bool) (bits : Nat) (x y : Opnd) : E (List Goal) := do
  let p ← cx.tOp x sgn bits
  let q ← cx.tOp y sgn bits
  let g0 ← leGoal q p (intRange sgn bits).1
  let g1 ← leGoal p q (negRaw (intRange sgn bits).2)
  pure [g0, g1]

end Cx

def boxGoals (p q : ValOff) (most v least u : W128) : E (List Goal) := do
  let g0 ← leGoal p ⟨NZERO, most⟩ zero
  let g1 ← leGoal q ⟨NZERO, v⟩ zero
  let g2 ← leGoal ⟨NZERO, least⟩ p zero
  let g3 ← leGoal ⟨NZERO, u⟩ q zero
  pure [g0, g1, g2, g3]

namespace Cx

variable (cx : Cx)

def addGoals (sgn : Bool) (bits : Nat) (x y : Opnd) (u v : W128) : E (List Goal) := do
  let p ← cx.tOp x sgn bits
  let q ← cx.tOp y sgn bits
  let most ← addSub (intRange sgn bits).2 v true RJ_OPERAND
  let least ← addSub (intRange sgn bits).1 u true RJ_OPERAND
  boxGoals p q most v least u

def mulGoals (sgn : Bool) (bits : Nat) (x y : Opnd) (u v : W128) : E (List Goal) := do
  let p ← cx.tOp x sgn bits
  let q ← cx.tOp y sgn bits
  chk (productFits u v (intRange sgn bits).2) RJ_WEAK
  boxGoals p q u v zero zero

def fitGoals (op : FitOp) (sgn : Bool) (bits : Nat) (args : List Opnd) (u v : W128) : E (List Goal) :=
  match op, args with
  | .neg, [x] => cx.negGoals sgn bits x
  | .div, [_, y] => cx.divGoals sgn bits y
  | .rem, [_, y] => cx.divGoals sgn bits y
  | .shl, [_, y] => cx.shiftGoals bits y
  | .shr, [_, y] => cx.shiftGoals bits y
  | .sub, [x, y] => cx.subGoals sgn bits x y
  | .add, [x, y] => cx.addGoals sgn bits x y u v
  | .mul, [x, y] => cx.mulGoals sgn bits x y u v
  | _, _ => .error RJ_NOT_A_CHECK

def provesAll (w : FnWitness) (blk inst : Nat) : List Goal → List (Nat × Nat) → E Unit
  | [], ss => chk (ss.all (·.2 == 0)) RJ_GOAL
  | _ :: _, [] => .error RJ_CHAIN
  | g :: gs, s :: ss => do
    cx.proves w g s.1 s.2 blk inst
    provesAll w blk inst gs ss

def checkFit (w : FnWitness) (op : FitOp) (r : FitRow) (prev : Option Nat) : E Unit := do
  chk (prevOk prev r.inst) RJ_NOT_A_CHECK
  match cx.fl[r.inst]? with
  | none => .error RJ_NOT_A_CHECK
  | some (blk, _, I) =>
    match I.res with
    | none => .error RJ_OPERAND
    | some v => do
      chk (cx.encloses blk blk) RJ_NOT_A_CHECK
      chk (cx.intTyOf v).1 RJ_OPERAND
      let gs ← cx.fitGoals op (cx.intTyOf v).2.1 (cx.intTyOf v).2.2 I.args r.u r.v
      cx.provesAll w blk r.inst gs r.spans

end Cx

def FitsOn (op : FitOp) (t : Bool × Nat) (xs : List Val) : Prop :=
  match op, xs with
  | .add, [.int a, .int b] => inR t (a + b)
  | .sub, [.int a, .int b] => inR t (a - b)
  | .mul, [.int a, .int b] => inR t (a * b)
  | .neg, [.int a] => inR t (-a)
  | .div, [_, .int b] | .rem, [_, .int b] => 1 ≤ b
  | .shl, [_, .int b] | .shr, [_, .int b] => 0 ≤ b ∧ b < t.2
  | _, _ => False

theorem productFits_le {u v hi : W128} (h : productFits u v hi = true) :
    0 ≤ u.toInt ∧ 0 ≤ v.toInt ∧ u.toInt * v.toInt ≤ hi.toInt := by
  unfold productFits at h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have e : ∀ x : W128, x.hi = 0 → x.toInt = x.lo.toNat := by
    intro x hx
    rw [toInt_hilo, hx]
    simp [sgn64]
  rw [e u h1, e v h2, e hi h3]
  refine ⟨Int.natCast_nonneg _, Int.natCast_nonneg _, ?_⟩
  have key : u.lo.toNat * v.lo.toNat ≤ hi.lo.toNat := by
    rcases h4 with h4 | h4
    · rw [h4]; simp
    · have h5 : u.lo.toNat ≤ hi.lo.toNat / v.lo.toNat := by
        have := UInt64.le_iff_toNat_le.mp h4
        rwa [UInt64.toNat_div] at this
      exact Nat.le_trans (Nat.mul_le_mul_right _ h5) (Nat.div_mul_le_self _ _)
  exact_mod_cast key

section
variable {M : Module} {w : FnWitness} {cx : Cx} {σ0 σ : Env} {blk inst i : Nat}

theorem anyOp_spec (hT : Typed cx.prog σ) {o : Opnd} {p : ValOff} (h : cx.anyOp o = .ok p) :
    Denotes cx.fn σ o p (-(2 ^ 64)) (2 ^ 64) := by
  unfold Cx.anyOp at h
  rcases opndInfo_cases (cx := cx) o with ⟨id, rfl, ht, e⟩ | ⟨c, hk, e⟩ | ⟨_, _, _, e⟩ <;> rw [e] at h <;> simp only at h
  · cases h
    have ⟨l1, l2, _⟩ := intTyOf_bounds ht
    exact (denotes_val hT ht).mono (by omega) (by omega)
  · cases h
    have ⟨l1, l2⟩ := kst_bound hk
    exact (denotes_const hk).mono l1 l2
  · cases h

theorem provesAll_sound (H : Here M w cx σ0 blk inst i σ) :
    ∀ (gs : List Goal) (ss : List (Nat × Nat)), cx.provesAll w blk inst gs ss = .ok () → ∀ g ∈ gs, GoalHolds σ g
  | [], _, _ => by simp
  | g :: gs, [], h => by unfold Cx.provesAll at h; cases h
  | g :: gs, s :: ss, h => by
    unfold Cx.provesAll at h
    obtain ⟨u, h1, h2⟩ := E.bind_ok h
    cases u
    intro g' hg'
    rcases List.mem_cons.mp hg' with rfl | hg'
    · exact proves_sound H h1
    · exact provesAll_sound H gs ss h2 g' hg'

theorem const_end {σ : Env} (k : W128) : k.toInt = nodeInt σ (⟨NZERO, k⟩ : ValOff).n + (⟨NZERO, k⟩ : ValOff).k.toInt := by
  rw [nodeInt_NZERO]; simp

theorem small_bits {bits : Nat} (hb : bits = 8 ∨ bits = 16 ∨ bits = 32 ∨ bits = 64) :
    (⟨0, UInt64.ofNat bits⟩ : W128).toInt = bits := by
  rcases hb with rfl | rfl | rfl | rfl <;> decide

theorem negRaw_hi {sgn : Bool} {bits : Nat} (hb : bits = 8 ∨ bits = 16 ∨ bits = 32 ∨ bits = 64) :
    (negRaw (intRange sgn bits).2).toInt = -hiZ sgn bits := by
  rcases hb with rfl | rfl | rfl | rfl <;> cases sgn <;> decide

theorem signed_ends {bits : Nat} : loZ true bits = -(hiZ true bits) - 1 := by
  unfold loZ hiZ
  rw [ite_eq_left rfl, ite_eq_left rfl]
  omega

theorem negGoals_sound (hT : Typed cx.prog σ) {sgn : Bool} {bits : Nat} {x : Opnd} {gs : List Goal}
    (hb : bits = 8 ∨ bits = 16 ∨ bits = 32 ∨ bits = 64) (h : cx.negGoals sgn bits x = .ok gs)
    (hg : ∀ g ∈ gs, GoalHolds σ g) {xv : Val} (hx : evalO cx.fn σ x = some xv) :
    ∃ a, xv = .int a ∧ inR (sgn, bits) (-a) := by
  unfold Cx.negGoals at h
  obtain ⟨hs, h⟩ := chk_ok h
  obtain ⟨p, hp, h⟩ := E.bind_ok h
  obtain ⟨g, h1, h⟩ := E.bind_ok h
  cases h
  obtain ⟨a, rfl, ea, la, ua⟩ := (tOp_spec hT hb hp).2.1 xv hx
  have k := (le_goal_iff h1 (const_end (σ := σ) _) ea).mp (hg g List.mem_cons_self)
  rw [negRaw_hi hb, zero_toInt] at k
  have hw := signed_ends (bits := bits)
  subst hs
  refine ⟨a, rfl, ?_, ?_⟩
  · show loZ true bits ≤ -a
    omega
  · show -a ≤ hiZ true bits
    omega

theorem divGoals_sound (hT : Typed cx.prog σ) {sgn : Bool} {bits : Nat} {y : Opnd} {gs : List Goal}
    (hb : bits = 8 ∨ bits = 16 ∨ bits = 32 ∨ bits = 64) (h : cx.divGoals sgn bits y = .ok gs)
    (hg : ∀ g ∈ gs, GoalHolds σ g) {yv : Val} (hy : evalO cx.fn σ y = some yv) : ∃ b, yv = .int b ∧ 1 ≤ b := by
  unfold Cx.divGoals at h
  obtain ⟨q, hq, h⟩ := E.bind_ok h
  obtain ⟨g, h1, h⟩ := E.bind_ok h
  cases h
  obtain ⟨b, rfl, eb, _, _⟩ := (tOp_spec hT hb hq).2.1 yv hy
  have k := (le_goal_iff h1 (const_end (σ := σ) _) eb).mp (hg g List.mem_cons_self)
  rw [one_toInt, zero_toInt] at k
  exact ⟨b, rfl, by omega⟩

theorem shiftGoals_sound (hT : Typed cx.prog σ) {bits : Nat} {y : Opnd} {gs : List Goal}
    (hb : bits = 8 ∨ bits = 16 ∨ bits = 32 ∨ bits = 64) (h : cx.shiftGoals bits y = .ok gs)
    (hg : ∀ g ∈ gs, GoalHolds σ g) {yv : Val} (hy : evalO cx.fn σ y = some yv) :
    ∃ b, yv = .int b ∧ 0 ≤ b ∧ b < bits := by
  unfold Cx.shiftGoals at h
  obtain ⟨q, hq, h⟩ := E.bind_ok h
  obtain ⟨g0, h0, h⟩ := E.bind_ok h
  obtain ⟨g1, h1, h⟩ := E.bind_ok h
  cases h
  obtain ⟨b, rfl, eb, _, _⟩ := anyOp_spec hT hq yv hy
  have k0 := (le_goal_iff h0 eb (const_end (σ := σ) _)).mp (hg g0 List.mem_cons_self)
  have k1 := (le_goal_iff h1 (const_end (σ := σ) _) eb).mp (hg g1 (List.mem_cons_of_mem _ List.mem_cons_self))
  rw [small_bits hb, one_toInt] at k0
  rw [zero_toInt] at k1
  exact ⟨b, rfl, by omega, by omega⟩

theorem subGoals_sound (hT : Typed cx.prog σ) {sgn : Bool} {bits : Nat} {x y : Opnd} {gs : List Goal}
    (hb : bits = 8 ∨ bits = 16 ∨ bits = 32 ∨ bits = 64) (h : cx.subGoals sgn bits x y = .ok gs)
    (hg : ∀ g ∈ gs, GoalHolds σ g) {xv yv : Val} (hx : evalO cx.fn σ x = some xv) (hy : evalO cx.fn σ y = some yv) :
    ∃ a b, xv = .int a ∧ yv = .int b ∧ inR (sgn, bits) (a - b) := by
  unfold Cx.subGoals at h
  obtain ⟨p, hp, h⟩ := E.bind_ok h
  obtain ⟨q, hq, h⟩ := E.bind_ok h
  obtain ⟨g0, h0, h⟩ := E.bind_ok h
  obtain ⟨g1, h1, h⟩ := E.bind_ok h
  cases h
  obtain ⟨a, rfl, ea, _, _⟩ := (tOp_spec hT hb hp).2.1 xv hx
  obtain ⟨b, rfl, eb, _, _⟩ := (tOp_spec hT hb hq).2.1 yv hy
  have k0 := (le_goal_iff h0 eb ea).mp (hg g0 List.mem_cons_self)
  have k1 := (le_goal_iff h1 ea eb).mp (hg g1 (List.mem_cons_of_mem _ List.mem_cons_self))
  rw [(intRange_toInt sgn bits hb).1] at k0
  rw [negRaw_hi hb] at k1
  refine ⟨a, b, rfl, rfl, ?_, ?_⟩
  · show loZ sgn bits ≤ a - b
    omega
  · show a - b ≤ hiZ sgn bits
    omega

theorem boxGoals_sound {p q : ValOff} {most v least u : W128} {gs : List Goal} (h : boxGoals p q most v least u = .ok gs)
    (hg : ∀ g ∈ gs, GoalHolds σ g) {a b : Int} (ea : a = nodeInt σ p.n + p.k.toInt) (eb : b = nodeInt σ q.n + q.k.toInt) :
    a ≤ most.toInt ∧ b ≤ v.toInt ∧ least.toInt ≤ a ∧ u.toInt ≤ b := by
  unfold boxGoals at h
  obtain ⟨g0, h0, h⟩ := E.bind_ok h
  obtain ⟨g1, h1, h⟩ := E.bind_ok h
  obtain ⟨g2, h2, h⟩ := E.bind_ok h
  obtain ⟨g3, h3, h⟩ := E.bind_ok h
  cases h
  have k0 := (le_goal_iff h0 ea (const_end (σ := σ) _)).mp (hg g0 (by simp))
  have k1 := (le_goal_iff h1 eb (const_end (σ := σ) _)).mp (hg g1 (by simp))
  have k2 := (le_goal_iff h2 (const_end (σ := σ) _) ea).mp (hg g2 (by simp))
  have k3 := (le_goal_iff h3 (const_end (σ := σ) _) eb).mp (hg g3 (by simp))
  rw [zero_toInt] at k0 k1 k2 k3
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem sum_ends {a b u v m l lo hi : Int} (em : m = hi - v) (es : l = lo - u) (k0 : a ≤ m) (k1 : b ≤ v) (k2 : l ≤ a)
    (k3 : u ≤ b) : lo ≤ a + b ∧ a + b ≤ hi := by omega

theorem addGoals_sound (hT : Typed cx.prog σ) {sgn : Bool} {bits : Nat} {x y : Opnd} {u v : W128} {gs : List Goal}
    (hb : bits = 8 ∨ bits = 16 ∨ bits = 32 ∨ bits = 64) (h : cx.addGoals sgn bits x y u v = .ok gs)
    (hg : ∀ g ∈ gs, GoalHolds σ g) {xv yv : Val} (hx : evalO cx.fn σ x = some xv) (hy : evalO cx.fn σ y = some yv) :
    ∃ a b, xv = .int a ∧ yv = .int b ∧ inR (sgn, bits) (a + b) := by
  unfold Cx.addGoals at h
  obtain ⟨p, hp, h⟩ := E.bind_ok h
  obtain ⟨q, hq, h⟩ := E.bind_ok h
  obtain ⟨most, hm, h⟩ := E.bind_ok h
  obtain ⟨least, hl, h⟩ := E.bind_ok h
  have em := addSub_ok hm
  have es := addSub_ok hl
  simp only [↓reduceIte] at em es
  rw [(intRange_toInt sgn bits hb).2] at em
  rw [(intRange_toInt sgn bits hb).1] at es
  obtain ⟨a, rfl, ea, _, _⟩ := (tOp_spec hT hb hp).2.1 xv hx
  obtain ⟨b, rfl, eb, _, _⟩ := (tOp_spec hT hb hq).2.1 yv hy
  have ⟨k0, k1, k2, k3⟩ := boxGoals_sound h hg ea eb
  exact ⟨a, b, rfl, rfl, sum_ends em es k0 k1 k2 k3⟩

theorem mulGoals_sound (hT : Typed cx.prog σ) {sgn : Bool} {bits : Nat} {x y : Opnd} {u v : W128} {gs : List Goal}
    (hb : bits = 8 ∨ bits = 16 ∨ bits = 32 ∨ bits = 64) (h : cx.mulGoals sgn bits x y u v = .ok gs)
    (hg : ∀ g ∈ gs, GoalHolds σ g) {xv yv : Val} (hx : evalO cx.fn σ x = some xv) (hy : evalO cx.fn σ y = some yv) :
    ∃ a b, xv = .int a ∧ yv = .int b ∧ inR (sgn, bits) (a * b) := by
  unfold Cx.mulGoals at h
  obtain ⟨p, hp, h⟩ := E.bind_ok h
  obtain ⟨q, hq, h⟩ := E.bind_ok h
  obtain ⟨hc, h⟩ := chk_ok h
  have ⟨hu0, hv0, huv⟩ := productFits_le hc
  rw [(intRange_toInt sgn bits hb).2] at huv
  obtain ⟨a, rfl, ea, _, _⟩ := (tOp_spec hT hb hp).2.1 xv hx
  obtain ⟨b, rfl, eb, _, _⟩ := (tOp_spec hT hb hq).2.1 yv hy
  have ⟨k0, k1, k2, k3⟩ := boxGoals_sound h hg ea eb
  rw [zero_toInt] at k2 k3
  have hm : a * b ≤ u.toInt * v.toInt :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_right k0 k3) (Int.mul_le_mul_of_nonneg_left k1 hu0)
  have hn : 0 ≤ a * b := Int.mul_nonneg k2 k3
  have hlo := loZ_le_zero sgn bits
  exact ⟨a, b, rfl, rfl, Int.le_trans hlo hn, Int.le_trans hm huv⟩

theorem fitGoals_sound (hT : Typed cx.prog σ) {op : FitOp} {sgn : Bool} {bits : Nat} {args : List Opnd} {u v : W128}
    {gs : List Goal} (hb : bits = 8 ∨ bits = 16 ∨ bits = 32 ∨ bits = 64)
    (h : cx.fitGoals op sgn bits args u v = .ok gs) (hg : ∀ g ∈ gs, GoalHolds σ g) {xs : List Val}
    (hxs : evalArgs cx.fn σ args = some xs) : FitsOn op (sgn, bits) xs := by
  rcases args with _ | ⟨x, _ | ⟨y, _ | ⟨z, r⟩⟩⟩
  · cases op <;> exact absurd h (by unfold Cx.fitGoals; exact fun e => by cases e)
  · obtain ⟨xv, rfl, hx⟩ := evalArgs_one hxs
    cases op with
    | neg =>
      obtain ⟨a, rfl, hr⟩ := negGoals_sound hT hb (h : cx.negGoals sgn bits x = .ok gs) hg hx
      exact hr
    | _ => exact absurd h (by unfold Cx.fitGoals; exact fun e => by cases e)
  · obtain ⟨xv, yv, rfl, hx, hy⟩ := evalArgs_two hxs
    cases op with
    | neg => exact absurd h (by unfold Cx.fitGoals; exact fun e => by cases e)
    | div =>
      obtain ⟨b, rfl, hr⟩ := divGoals_sound hT hb (h : cx.divGoals sgn bits y = .ok gs) hg hy
      exact hr
    | rem =>
      obtain ⟨b, rfl, hr⟩ := divGoals_sound hT hb (h : cx.divGoals sgn bits y = .ok gs) hg hy
      exact hr
    | shl =>
      obtain ⟨b, rfl, hr⟩ := shiftGoals_sound hT hb (h : cx.shiftGoals bits y = .ok gs) hg hy
      exact hr
    | shr =>
      obtain ⟨b, rfl, hr⟩ := shiftGoals_sound hT hb (h : cx.shiftGoals bits y = .ok gs) hg hy
      exact hr
    | sub =>
      obtain ⟨a, b, rfl, rfl, hr⟩ := subGoals_sound hT hb (h : cx.subGoals sgn bits x y = .ok gs) hg hx hy
      exact hr
    | add =>
      obtain ⟨a, b, rfl, rfl, hr⟩ := addGoals_sound hT hb (h : cx.addGoals sgn bits x y u v = .ok gs) hg hx hy
      exact hr
    | mul =>
      obtain ⟨a, b, rfl, rfl, hr⟩ := mulGoals_sound hT hb (h : cx.mulGoals sgn bits x y u v = .ok gs) hg hx hy
      exact hr
  · cases op <;> exact absurd h (by unfold Cx.fitGoals; exact fun e => by cases e)

theorem checkFit_sound (hok : CxOk M w cx) (hwf : WF cx.bs) (hpre : cx.assume = true → PreHolds cx w σ0)
    {C : CallRel} {args : List Val} (h0 : Init cx.prog args σ0) {op : FitOp} {r : FitRow} {prev : Option Nat}
    (h : cx.checkFit w op r prev = .ok ()) {b j : Nat} {I : Inst} {σ : Env} {xs : List Val}
    (hq : (flat cx.bs)[r.inst]? = some (b, j, I)) (hr : Reach cx.prog C σ0 (.run b j σ))
    (hxs : evalArgs cx.fn σ I.args = some xs) :
    ∃ t, resInt cx.M cx.fn I = some t ∧ FitsOn op t xs := by
  have hq' : cx.fl[r.inst]? = some (b, j, I) := by rw [hok.hfl]; exact hq
  unfold Cx.checkFit at h
  obtain ⟨_, h⟩ := chk_ok h
  rw [hq'] at h
  simp only at h
  cases hres : I.res with
  | none => rw [hres] at h; cases h
  | some v =>
    rw [hres] at h
    simp only at h
    obtain ⟨_, h⟩ := chk_ok h
    obtain ⟨ht, h⟩ := chk_ok h
    obtain ⟨gs, hgs, h⟩ := E.bind_ok h
    have H := here_of hok hwf hpre h0 hr (pt_inst hok hq')
    exact ⟨_, intTyOf_resInt hok ht hres,
      fitGoals_sound H.inv.typed (intTyOf_width v ht) hgs (provesAll_sound H gs r.spans h) hxs⟩

def Inst.fitOp (I : Inst) : Option FitOp :=
  match I.op with
  | .add => some .add
  | .sub => some .sub
  | .rem => some .rem
  | .shr => some .shr
  | _ => none

theorem fits_no_trap {M : Module} {fn : Fn} {I : Inst} {op : FitOp} {t : Bool × Nat} {xs : List Val}
    (hop : I.fitOp = some op) (ht : resInt M fn I = some t) (hf : FitsOn op t xs) (k : StaveCore.Trap) :
    instSem M fn I xs ≠ .trap k := by
  unfold Inst.fitOp at hop
  cases ho : I.op <;> rw [ho] at hop <;> simp only at hop <;> cases hop
  all_goals rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, r⟩⟩⟩
  all_goals first | exact (hf : False).elim | skip
  all_goals cases x
  all_goals first | exact (hf : False).elim | skip
  all_goals cases y
  all_goals first | exact (hf : False).elim | skip
  case add.refl.cons.cons.nil.int.int a b => rw [instSem_add ho ht, iteT (show inR t (a + b) from hf)]; exact fun e => by cases e
  case sub.refl.cons.cons.nil.int.int a b => rw [instSem_sub ho ht, iteT (show inR t (a - b) from hf)]; exact fun e => by cases e
  case rem.refl.cons.cons.nil.int.int a b =>
    have hb : 1 ≤ b := hf
    have h0 : ¬ b = 0 := by omega
    obtain ⟨s, bits⟩ := t
    simp only [instSem, ho, ht, iteF h0]
    cases s
    · simp only; split <;> exact fun e => by cases e
    · exact fun e => by cases e
  case shr.refl.cons.cons.nil.int.int a b =>
    obtain ⟨s, bits⟩ := t
    have hb : 0 ≤ b ∧ b < bits := hf
    simp only [instSem, ho, ht]
    cases s
    · simp only [iteT hb]; split <;> exact fun e => by cases e
    · exact fun e => by cases e
  all_goals
    simp only [instSem, ho]
    exact fun e => by cases e

theorem checkFit_no_trap (hok : CxOk M w cx) (hwf : WF cx.bs) (hpre : cx.assume = true → PreHolds cx w σ0)
    {C : CallRel} {args : List Val} (h0 : Init cx.prog args σ0) {op : FitOp} {r : FitRow} {prev : Option Nat}
    (h : cx.checkFit w op r prev = .ok ()) {b j : Nat} {I : Inst} {σ : Env} {xs : List Val}
    (hq : (flat cx.bs)[r.inst]? = some (b, j, I)) (hop : I.fitOp = some op) (hr : Reach cx.prog C σ0 (.run b j σ))
    (hxs : evalArgs cx.fn σ I.args = some xs) (k : StaveCore.Trap) : instSem cx.M cx.fn I xs ≠ .trap k := by
  obtain ⟨t, ht, hf⟩ := checkFit_sound hok hwf hpre h0 h hq hr hxs
  exact fits_no_trap hop ht hf k

end

def checkFitRow (M : Module) (w : FnWitness) (op : FitOp) (r : FitRow) (prev : Option Nat) : E Unit := do
  let cx ← newCx M w
  cx.checkFit w op r prev

theorem checkFitRow_never {M : Module} {w : FnWitness} {op : FitOp} {r : FitRow} {prev : Option Nat}
    (h : checkFitRow M w op r prev = .ok ()) {fn : Fn} {bs : List Block} (hf : M.fns[w.func]? = some fn)
    (hb : fn.body = some bs) (hwf : WF bs) (hop : ∀ b j I, (flat bs)[r.inst]? = some (b, j, I) → I.fitOp = some op)
    (C : CallRel) {args : List Val} {σ0 : Env} (h0 : Init ⟨M, fn, bs⟩ args σ0) {b j : Nat} {I : Inst} {σ : Env}
    {xs : List Val} (hq : (flat bs)[r.inst]? = some (b, j, I)) (hr : Reach ⟨M, fn, bs⟩ C σ0 (.run b j σ))
    (hxs : evalArgs fn σ I.args = some xs) (k : StaveCore.Trap) : instSem M fn I xs ≠ .trap k := by
  unfold checkFitRow at h
  obtain ⟨cx, hc, h⟩ := E.bind_ok h
  obtain ⟨hok, ha⟩ := newCx_ok hc
  have hp := cx_prog hok hf hb
  have hbs : cx.bs = bs := congrArg Prog.bs hp
  have hfn : cx.fn = fn := congrArg Prog.fn hp
  rw [← hbs] at hwf hq
  rw [← hp] at h0 hr
  rw [← hfn] at hxs
  have hopI := hop b j I (hbs ▸ hq)
  have := checkFit_no_trap hok hwf (fun e => by rw [ha] at e; cases e) h0 h hq hopI hr hxs k
  rw [hok.hM, hfn] at this
  exact this

end Checked
