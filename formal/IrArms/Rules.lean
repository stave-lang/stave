import IrArms.Ints
set_option autoImplicit false

namespace Ir.Arms

variable {F : Fixed} {T : Tables} {φ : Nat → Val}

def num (T : Types) (t : Option Ty) : Option (Bool × IntW) :=
  match t with
  | some t => match T.key t with | .int s w => some (s, w) | _ => none
  | none => none

theorem num_key {T : Types} {t : Option Ty} {s : Bool} {w : IntW} (h : num T t = some (s, w)) :
    ∃ u, t = some u ∧ T.key u = .int s w := by
  unfold num at h
  split at h
  · rename_i u
    split at h
    · rename_i e; cases h; exact ⟨u, rfl, e⟩
    · cases h
  · cases h

def truth (T : Types) (t : Option Ty) : Bool := match t with | some t => T.key t == .bool | none => false

theorem truth_key {T : Types} {t : Option Ty} (h : truth T t = true) : ∃ u, t = some u ∧ T.key u = .bool := by
  unfold truth at h
  split at h
  · rename_i u; exact ⟨u, rfl, by simpa using h⟩
  · cases h

theorem typed_int {tys : List (Option Ty)} {vs : List Val} (h : Typed T tys vs) {k : Nat} {s : Bool} {w : IntW} {v : Val}
    (ht : num T.types (tys.getD k none) = some (s, w)) (hv : vs[k]? = some v) :
    ∃ z, v = .int z ∧ (IT.mk s w.bits).fits z = true := by
  obtain ⟨u, h1, h2⟩ := num_key ht
  refine ok_int (h k u v ?_ hv) h2
  rw [List.getD_eq_getElem?_getD] at h1
  cases e : tys[k]? with
  | none => rw [e] at h1; cases h1
  | some x => rw [e] at h1; exact congrArg some h1

theorem typed_bool {tys : List (Option Ty)} {vs : List Val} (h : Typed T tys vs) {k : Nat} {v : Val}
    (ht : truth T.types (tys.getD k none) = true) (hv : vs[k]? = some v) : ∃ b, v = .bool b := by
  obtain ⟨u, h1, h2⟩ := truth_key ht
  refine ok_bool (h k u v ?_ hv) h2
  rw [List.getD_eq_getElem?_getD] at h1
  cases e : tys[k]? with
  | none => rw [e] at h1; cases h1
  | some x => rw [e] at h1; exact congrArg some h1

def differ : Op → Bool
  | .arith .sub | .total .subWrap | .total .subSat => true
  | _ => false

def ones (s : Bool) (w : IntW) (k : Int) : Bool := (IT.mk s w.bits).rep k == 2 ^ w.bits - 1

def unitRight (s : Bool) (w : IntW) (op : Op) (typed : Bool) (a : Tm) (k : Int) : Option Tm :=
  if typed && right op == some k then some a
  else if nil op && k == 0 then some (.int 0)
  else if typed && op == .total .and && ones s w k then some a
  else if op == .total .or && ones s w k && (IT.mk s w.bits).fits k then some (.int k)
  else none

def unitLeft (s : Bool) (w : IntW) (op : Op) (typed : Bool) (k : Int) (b : Tm) : Option Tm :=
  if typed && left op == some k then some b
  else if nil op && k == 0 then some (.int 0)
  else if typed && op == .total .and && ones s w k then some b
  else if op == .total .or && ones s w k && (IT.mk s w.bits).fits k then some (.int k)
  else none

def unitRun (T : Tables) (op : Op) (ty : Option Ty) (tys : List (Option Ty)) (as : List Tm) : Option Tm :=
  if T.types.plain op ty tys && op.scalar then
    match num T.types ty, as with
    | some (s, w), [a, b] =>
      let t0 := num T.types (tys.getD 0 none) == some (s, w)
      let t1 := num T.types (tys.getD 1 none) == some (s, w)
      if differ op && a.same b then some (.int 0)
      else match a, b with
        | a, .int k => unitRight s w op t0 a k
        | .int k, b => unitLeft s w op t1 k b
        | _, _ => none
    | _, _ => none
  else none

theorem got_num {op : Op} {ty : Option Ty} {tys : List (Option Ty)} {a b : Tm} {s : Bool} {w : IntW} {r : Int}
    (hp : (T.types.plain op ty tys && op.scalar) = true) (hk : num T.types ty = some (s, w))
    (h : eval ⟨s, w.bits⟩ op (a.eval F T φ).toInt (b.eval F T φ).toInt = some r) :
    got F T op ty tys (Tm.evals F T φ [a, b]) = .val (some (.int r)) := by
  rw [Bool.and_eq_true] at hp
  obtain ⟨u, rfl, hu⟩ := num_key hk
  rw [got_plain hp.1 hp.2]
  have e : (T.types.key ((some u).getD 0)) = .int s w := hu
  have := run_eval (T := T.types) (ty := some u) (tys := tys) (vs := Tm.evals F T φ [a, b]) (r := r) (op := op) (by rw [e]; exact h)
  rw [this, e]; rfl

theorem unitRight_sound {op : Op} {ty : Option Ty} {tys : List (Option Ty)} {a t : Tm} {k : Int} {s : Bool} {w : IntW} {typed : Bool}
    (hp : (T.types.plain op ty tys && op.scalar) = true) (hk : num T.types ty = some (s, w))
    (ht : typed = true → ∃ z, a.eval F T φ = .int z ∧ (IT.mk s w.bits).fits z = true)
    (h : unitRight s w op typed a k = some t) :
    got F T op ty tys (Tm.evals F T φ [a, .int k]) = .val (some (t.eval F T φ)) := by
  unfold unitRight at h
  split at h
  · rename_i c
    cases h
    simp only [Bool.and_eq_true, beq_iff_eq] at c
    obtain ⟨z, e, f⟩ := ht c.1
    rw [e]
    exact got_num hp hk (by rw [e]; exact right_spec c.2 f)
  · split at h
    · rename_i c
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at c
      rw [c.2]
      exact got_num hp hk (nil_right c.1 _)
    · split at h
      · rename_i c
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq, ones] at c
        obtain ⟨z, e, f⟩ := ht c.1.1
        rw [e]
        exact got_num hp hk (by rw [e, c.1.2]; exact (ones_spec c.2 f).1)
      · split at h
        · rename_i c
          cases h
          simp only [Bool.and_eq_true, beq_iff_eq, ones] at c
          obtain ⟨⟨rfl, c1⟩, c2⟩ := c
          exact got_num hp hk (full_spec c1 c2 _).1
        · cases h

theorem unitLeft_sound {op : Op} {ty : Option Ty} {tys : List (Option Ty)} {b t : Tm} {k : Int} {s : Bool} {w : IntW} {typed : Bool}
    (hp : (T.types.plain op ty tys && op.scalar) = true) (hk : num T.types ty = some (s, w))
    (ht : typed = true → ∃ z, b.eval F T φ = .int z ∧ (IT.mk s w.bits).fits z = true)
    (h : unitLeft s w op typed k b = some t) :
    got F T op ty tys (Tm.evals F T φ [.int k, b]) = .val (some (t.eval F T φ)) := by
  unfold unitLeft at h
  split at h
  · rename_i c
    cases h
    simp only [Bool.and_eq_true, beq_iff_eq] at c
    obtain ⟨z, e, f⟩ := ht c.1
    rw [e]
    exact got_num hp hk (by rw [e]; exact left_spec c.2 f)
  · split at h
    · rename_i c
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at c
      rw [c.2]
      exact got_num hp hk (nil_left c.1 _)
    · split at h
      · rename_i c
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq, ones] at c
        obtain ⟨z, e, f⟩ := ht c.1.1
        rw [e]
        exact got_num hp hk (by rw [e, c.1.2]; exact (ones_spec c.2 f).2)
      · split at h
        · rename_i c
          cases h
          simp only [Bool.and_eq_true, beq_iff_eq, ones] at c
          obtain ⟨⟨rfl, c1⟩, c2⟩ := c
          exact got_num hp hk (full_spec c1 c2 _).2
        · cases h

def unitRule : Rule where
  run := unitRun
  sound {F T φ op ty tys as t} h k := by
    unfold unitRun at k
    split at k
    · rename_i hp
      split at k
      · rename_i s w a b hk
        have t0 : (num T.types (tys.getD 0 none) == some (s, w)) = true →
            ∃ z, a.eval F T φ = .int z ∧ (IT.mk s w.bits).fits z = true :=
          fun e => typed_int h (k := 0) (by simpa using e) rfl
        have t1 : (num T.types (tys.getD 1 none) == some (s, w)) = true →
            ∃ z, b.eval F T φ = .int z ∧ (IT.mk s w.bits).fits z = true :=
          fun e => typed_int h (k := 1) (by simpa using e) rfl
        dsimp only at k
        split at k
        · rename_i c
          cases k
          rw [Bool.and_eq_true] at c
          obtain ⟨c1, c2⟩ := c
          rw [Tm.same_eq c2]
          refine got_num hp hk ?_
          have h0 := fits_zero s w
          unfold differ at c1
          split at c1 <;> first | (cases c1; done) | skip
          all_goals simp only [eval, Arith.run, Total.int, Int.sub_self, keep_same h0, wrap_same h0, clamp_same h0]
        · split at k
          · exact unitRight_sound hp hk t0 k
          · exact unitLeft_sound hp hk t1 k
          · cases k
      · cases k
    · cases k

def power (n : Nat) (r : Nat) : Option Nat := (List.range n).find? fun s => 1 ≤ s && r == 2 ^ s

def slimmed (T : Types) (op : Op) (ty : Option Ty) (as : List Tm) : Option Tm :=
  if T.plain op ty [] then some (.app op ty [] as) else none

def shiftRun (T : Tables) (op : Op) (ty : Option Ty) (tys : List (Option Ty)) (as : List Tm) : Option Tm :=
  if op = .total .mulWrap && T.types.plain op ty tys then
    match num T.types ty, as with
    | some (s, w), [a, .int k] => (power w.bits ((IT.mk s w.bits).rep k)).bind fun n => slimmed T.types (.total .shlWrap) ty [a, .int n]
    | some (s, w), [.int k, b] => (power w.bits ((IT.mk s w.bits).rep k)).bind fun n => slimmed T.types (.total .shlWrap) ty [b, .int n]
    | _, _ => none
  else none

theorem masked_lt {t : IT} {n : Nat} (h : n < t.bits) : t.masked n = n := by
  unfold IT.masked
  rw [Int.emod_eq_of_lt (by omega) (by omega)]; rfl

theorem power_spec {t : IT} {k : Int} {n : Nat} (h : power t.bits (t.rep k) = some n) :
    n < t.bits ∧ 1 ≤ n ∧ k % (2 ^ t.bits : Nat) = (2 ^ n : Nat) := by
  have h1 := List.find?_some h
  have h2 := List.mem_range.mp (List.mem_of_find?_eq_some h)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
  exact ⟨h2, h1.1, by rw [← rep_val, h1.2]⟩

theorem mul_shift {t : IT} {k : Int} {n : Nat} (h : power t.bits (t.rep k) = some n) (z : Int) :
    t.wrap (z * k) = t.wrap (z * 2 ^ t.masked n) := by
  obtain ⟨h1, _, h3⟩ := power_spec h
  rw [masked_lt h1]
  refine wrap_congr ?_
  rw [Int.mul_emod, h3, Int.mul_emod z (2 ^ n)]
  have h4 : ((2 ^ n : Nat) : Int) % (2 ^ t.bits : Nat) = (2 ^ n : Nat) :=
    Int.emod_eq_of_lt (by omega) (by have := Nat.pow_lt_pow_right (a := 2) (by omega) h1; omega)
  have h5 : ((2 ^ n : Nat) : Int) = 2 ^ n := by simp
  rw [← h5, h4]

theorem slimmed_got {op op' : Op} {ty : Option Ty} {tys : List (Option Ty)} {as bs : List Tm} {t : Tm} {v : Val}
    (h : got F T op ty tys (Tm.evals F T φ as) = .val (some v)) (hs : op'.scalar = true) (hk : slimmed T.types op' ty bs = some t)
    (hv : runScalar T.types op' ty [] (Tm.evals F T φ bs) = .val (some v)) :
    got F T op ty tys (Tm.evals F T φ as) = .val (some (t.eval F T φ)) := by
  unfold slimmed at hk
  split at hk
  · rename_i hp
    cases hk
    rw [h]
    simp only [Tm.eval, got_plain hp hs, hv, Got.out]
  · cases hk

theorem num_run {op : Op} {ty : Option Ty} {tys : List (Option Ty)} {vs : List Val} {s : Bool} {w : IntW} {r : Int}
    (hk : num T.types ty = some (s, w)) (h : eval ⟨s, w.bits⟩ op (vs.getD 0 (.int 0)).toInt (vs.getD 1 (.int 0)).toInt = some r) :
    runScalar T.types op ty tys vs = .val (some (.int r)) := by
  obtain ⟨u, rfl, hu⟩ := num_key hk
  have e : (T.types.key ((some u).getD 0)) = .int s w := hu
  have := run_eval (T := T.types) (ty := some u) (tys := tys) (vs := vs) (r := r) (op := op) (by rw [e]; exact h)
  rw [this, e]; rfl

def shiftRule : Rule where
  run := shiftRun
  sound {F T φ op ty tys as t} h k := by
    unfold shiftRun at k
    split at k
    · rename_i hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      obtain ⟨rfl, hp⟩ := hp
      have hp' : (T.types.plain (.total .mulWrap) ty tys && (Op.total .mulWrap).scalar) = true := by rw [hp]; rfl
      split at k
      · rename_i s w a c hk
        simp only [Option.bind_eq_some_iff] at k
        obtain ⟨n, hn, k⟩ := k
        refine slimmed_got (got_num hp' hk rfl) rfl k ?_
        refine num_run hk ?_
        simp only [eval, Total.int, Tm.evals, List.getD_cons_zero, List.getD_cons_succ, Tm.eval, Val.toInt]
        exact congrArg some (mul_shift (t := ⟨s, w.bits⟩) hn _).symm
      · rename_i s w c b _ hk
        simp only [Option.bind_eq_some_iff] at k
        obtain ⟨n, hn, k⟩ := k
        refine slimmed_got (got_num hp' hk rfl) rfl k ?_
        refine num_run hk ?_
        show some ((IT.mk s w.bits).wrap ((b.eval F T φ).toInt * 2 ^ (IT.mk s w.bits).masked n)) = some ((IT.mk s w.bits).wrap (c * (b.eval F T φ).toInt))
        rw [← mul_shift (t := ⟨s, w.bits⟩) hn, Int.mul_comm]
      · cases k
    · cases k

def flip : Total → Option Total
  | .eq => some .ne | .ne => some .eq | .lt => some .ge | .ge => some .lt | .le => some .gt | .gt => some .le
  | _ => none

def isBool (T : Types) (ty : Option Ty) : Bool := T.key (ty.getD 0) == .bool

def against (T : Types) (ty : Option Ty) (a : Tm) : Option Tm :=
  if T.plain (.total .eq) ty [] then some (.app (.total .eq) ty [] [a, .bool false]) else none

def negate (T : Types) (ty : Option Ty) (a : Tm) : Option Tm :=
  match a with
  | .app (.total o) u us as => match flip o with
    | some p => if T.plain (.total o) u us && T.plain (.total p) u us && isBool T u then some (.app (.total p) u us as) else against T ty a
    | none => against T ty a
  | a => against T ty a

theorem same_false (b : Bool) : (Val.bool b).same (.bool false) = !b := by cases b <;> rfl

theorem against_eval {ty : Option Ty} {a t : Tm} {b : Bool} (h : against T.types ty a = some t) (ha : a.eval F T φ = .bool b) :
    t.eval F T φ = .bool (!b) := by
  unfold against at h
  split at h
  · rename_i hp
    cases h
    simp only [Tm.eval, got_plain hp rfl, runScalar, Got.out, Total.run, Tm.evals, List.getD_cons_zero, List.getD_cons_succ, ha, same_false]
  · cases h

theorem flip_run {T : Types} {o p : Total} (h : flip o = some p) {ty arg : Ty} (hk : T.key ty = .bool) {a b : Val} {c : Bool}
    (hc : o.run T ty arg a b = .bool c) : p.run T ty arg a b = .bool (!c) := by
  unfold flip at h
  split at h <;> cases h
  · simp only [Total.run, Val.bool.injEq] at hc ⊢; rw [hc]
  · simp only [Total.run, Val.bool.injEq] at hc ⊢; rw [← hc, Bool.not_not]
  all_goals
    simp only [Total.run, hk, Key.val, Total.int, Val.bool.injEq] at hc ⊢
    subst hc
    split <;> split <;> first | rfl | omega

theorem negate_eval {ty : Option Ty} {a t : Tm} {b : Bool} (h : negate T.types ty a = some t) (ha : a.eval F T φ = .bool b) :
    t.eval F T φ = .bool (!b) := by
  unfold negate at h
  split at h
  · rename_i o u us as
    split at h
    · rename_i p hf
      split at h
      · rename_i hp
        cases h
        simp only [Bool.and_eq_true, isBool, beq_iff_eq] at hp
        obtain ⟨⟨h1, h2⟩, h3⟩ := hp
        simp only [Tm.eval, got_plain h1 rfl, got_plain h2 rfl, runScalar, Got.out] at ha ⊢
        exact flip_run hf h3 ha
      · exact against_eval h ha
    · exact against_eval h ha
  · exact against_eval h ha

def notRun (T : Tables) (op : Op) (ty : Option Ty) (tys : List (Option Ty)) (as : List Tm) : Option Tm :=
  match op, as with
  | .total .not, [a] => if T.types.plain op ty tys && isBool T.types ty && truth T.types (tys.getD 0 none) then negate T.types ty a else none
  | _, _ => none

def notRule : Rule where
  run := notRun
  sound {F T φ op ty tys as t} h k := by
    unfold notRun at k
    split at k
    · rename_i a
      split at k
      · rename_i hp
        simp only [Bool.and_eq_true, isBool, beq_iff_eq] at hp
        obtain ⟨⟨h1, h2⟩, h3⟩ := hp
        obtain ⟨b, hb⟩ := typed_bool h (k := 0) h3 (v := a.eval F T φ) rfl
        rw [negate_eval k hb, got_plain h1 rfl]
        simp only [runScalar, Total.run, h2, Tm.evals, List.getD_cons_zero, hb]
        cases b <;> rfl
      · cases k
    · cases k

def kind (T : Types) (u : Option Ty) : Option IT :=
  match u with
  | some u => match T.key u with | .int s w => some ⟨s, w.bits⟩ | .bool => some ⟨false, 1⟩ | .char => some ⟨false, 32⟩ | _ => none
  | none => none

theorem kind_wrap {T : Types} {u : Option Ty} {t : IT} (h : kind T u = some t) (v : Val) :
    t.lo ≤ (Cast.wrap.run T (u.getD 0) v).toInt ∧ (Cast.wrap.run T (u.getD 0) v).toInt ≤ t.hi := by
  unfold kind at h
  split at h
  · rename_i u
    split at h <;> cases h
    · rename_i s w hk
      have := wrap_fits s w v.toInt
      simp only [IT.fits, Bool.and_eq_true, decide_eq_true_eq] at this
      simp only [Option.getD_some, Cast.run, hk, Key.val, Key.it, Val.toInt] at this ⊢
      exact this
    · rename_i hk
      simp only [Option.getD_some, Cast.run, hk, Key.val]
      generalize ((Key.it Key.bool).wrap v.toInt != 0) = b
      cases b <;> decide
    · rename_i hk
      simp only [Option.getD_some, Cast.run, hk, Key.val, Key.it]
      show IT.lo ⟨false, 32⟩ ≤ IT.wrap ⟨false, 32⟩ v.toInt ∧ IT.wrap ⟨false, 32⟩ v.toInt ≤ IT.hi ⟨false, 32⟩
      simp only [IT.lo, IT.hi, IT.wrap, IT.rep, Bool.false_eq_true, false_and, ite_false]
      omega
  · cases h

theorem kind_same {T : Types} {u : Ty} {t : IT} (h : kind T (some u) = some t) {v : Val} (ho : T.ok u v) : Cast.wrap.run T u v = v := by
  unfold kind at h
  dsimp only at h
  split at h <;> cases h
  · rename_i s w hk
    obtain ⟨z, rfl, hz⟩ := ok_int ho hk
    simp only [Cast.run, hk, Key.val, Key.it, Val.toInt]
    exact congrArg Val.int (wrap_same hz)
  · rename_i hk
    obtain ⟨b, rfl⟩ := ok_bool ho hk
    simp only [Cast.run, hk]
    cases b <;> rfl
  · rename_i hk
    unfold Types.ok Types.depth Types.has at ho
    rw [hk] at ho
    cases v <;> dsimp only at ho <;> first | (cases ho; done) | skip
    rename_i z
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ho
    simp only [Cast.run, hk, Key.val, Key.it]
    show Val.int (IT.wrap ⟨false, 32⟩ z) = Val.int z
    simp only [IT.wrap, IT.rep, Bool.false_eq_true, false_and, ite_false, Val.int.injEq]
    omega

def within (t u : IT) : Bool := u.fits t.lo && u.fits t.hi

theorem within_fits {t u : IT} (h : within t u = true) {z : Int} (h1 : t.lo ≤ z) (h2 : z ≤ t.hi) : u.fits z = true := by
  simp only [within, IT.fits, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  omega

def widen (T : Types) (ty u : Option Ty) (a : Tm) : Option Tm :=
  if T.plain (.cast .wrap) u [] then match a with
    | .app (.cast .wrap) u' [] _ => if u' = u then none else slimmed T (.cast .exact) ty [.app (.cast .wrap) u [] [a]]
    | _ => slimmed T (.cast .exact) ty [.app (.cast .wrap) u [] [a]]
  else none

theorem widen_got {op : Op} {ty : Option Ty} {tys : List (Option Ty)} {as : List Tm} {u : Ty} {k : IT} {a t : Tm} {v : Val}
    (h : got F T op ty tys (Tm.evals F T φ as) = .val (some v)) (hk : kind T.types (some u) = some k) (ho : T.types.ok u (a.eval F T φ))
    (hw : widen T.types ty (some u) a = some t) (hv : Cast.exact.run T.types (ty.getD 0) (a.eval F T φ) = v) :
    got F T op ty tys (Tm.evals F T φ as) = .val (some (t.eval F T φ)) := by
  unfold widen at hw
  split at hw
  · rename_i hp
    have key : slimmed T.types (.cast .exact) ty [.app (.cast .wrap) (some u) [] [a]] = some t := by
      split at hw
      · split at hw
        · cases hw
        · exact hw
      · exact hw
    refine slimmed_got h rfl key ?_
    simp only [runScalar, Tm.evals, List.getD_cons_zero, Tm.eval, got_plain hp rfl, Got.out, Option.getD_some, kind_same hk ho, hv]
  · cases hw

def widenRun (T : Tables) (op : Op) (ty : Option Ty) (tys : List (Option Ty)) (as : List Tm) : Option Tm :=
  match op, tys, as with
  | .cast .exact, some u :: _, [a] => match num T.types ty, kind T.types (some u) with
    | some (s, w), some k => if T.types.plain op ty tys && within k ⟨s, w.bits⟩ && k.bits < w.bits then widen T.types ty (some u) a else none
    | _, _ => none
  | _, _, _ => none

def widenRule : Rule where
  run := widenRun
  sound {F T φ op ty tys as t} h k := by
    unfold widenRun at k
    split at k
    · rename_i u tl a
      split at k
      · rename_i s w q hn hq
        split at k
        · rename_i hp
          simp only [Bool.and_eq_true] at hp
          exact widen_got (got_plain hp.1.1 rfl) hq (h 0 u _ rfl rfl) k rfl
        · cases k
      · cases k
    · cases k

def most (op : Op) (w : IntW) (d : Int) : Option Int :=
  match op with
  | .arith .div => if 1 ≤ d then some ((2 ^ w.bits - 1) / d) else none
  | .arith .shr => if 0 ≤ d ∧ d < w.bits then some ((2 ^ w.bits - 1) / 2 ^ d.toNat) else none
  | .arith .rem => if 1 ≤ d then some (d - 1) else none
  | _ => none

theorem most_spec {op : Op} {w : IntW} {d h z : Int} (hm : most op w d = some h) (h0 : 0 ≤ z) (h1 : z ≤ 2 ^ w.bits - 1) :
    ∃ r, eval ⟨false, w.bits⟩ op z d = some r ∧ 0 ≤ r ∧ r ≤ h := by
  have fit : ∀ {r : Int}, 0 ≤ r → r ≤ z → (IT.mk false w.bits).fits r = true := by
    intro r a b
    simp only [IT.fits, IT.lo, IT.hi, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq]
    omega
  unfold most at hm
  split at hm
  · split at hm <;> cases hm
    rename_i hd
    have a := Int.ediv_nonneg h0 (by omega : 0 ≤ d)
    have b : z / d ≤ z := Int.ediv_le_self _ h0
    refine ⟨z / d, ?_, a, Int.ediv_le_ediv (by omega) h1⟩
    simp only [eval, Arith.run]
    rw [ite_eq_right (by omega), Int.tdiv_eq_ediv_of_nonneg h0, keep_same (fit a b)]
  · split at hm <;> cases hm
    rename_i hd
    have p : (0 : Int) < 2 ^ d.toNat := Int.pow_pos (by omega)
    refine ⟨z / 2 ^ d.toNat, ?_, Int.ediv_nonneg h0 (by omega), Int.ediv_le_ediv p h1⟩
    simp only [eval, Arith.run, IT.amount]
    rw [ite_eq_left hd]
  · split at hm <;> cases hm
    rename_i hd
    have a := Int.ediv_nonneg h0 (by omega : 0 ≤ d)
    have b : z / d ≤ z := Int.ediv_le_self _ h0
    refine ⟨z % d, ?_, Int.emod_nonneg _ (by omega), by have := Int.emod_lt_of_pos z (by omega : 0 < d); omega⟩
    simp only [eval, Arith.run]
    rw [ite_eq_right (by omega), Int.tdiv_eq_ediv_of_nonneg h0, ite_eq_left (fit a b), Int.tmod_eq_emod_of_nonneg h0]
  · cases hm

def isWrap (ty : Option Ty) (a : Tm) : Bool := match a with | .app (.cast .wrap) u [] _ => u == ty | _ => false

def floorRun (T : Tables) (op : Op) (ty : Option Ty) (tys : List (Option Ty)) (as : List Tm) : Option Tm :=
  match as with
  | [a, .int d] => match num T.types ty with
    | some (false, w) =>
      if (T.types.plain op ty tys && op.scalar) && T.types.plain (.cast .wrap) ty [] && num T.types (tys.getD 0 none) == some (false, w) &&
          (most op w d).isSome && !isWrap ty a then slimmed T.types op ty [.app (.cast .wrap) ty [] [a], .int d]
      else none
    | _ => none
  | _ => none

def floorRule : Rule where
  run := floorRun
  sound {F T φ op ty tys as t} h k := by
    unfold floorRun at k
    split at k
    · rename_i a d
      split at k
      · rename_i w hn
        split at k
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, _⟩ := hc
          obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp h4
          obtain ⟨z, hz, fz⟩ := typed_int h (k := 0) h3 (v := a.eval F T φ) rfl
          have fz' := fz
          simp only [IT.fits, IT.lo, IT.hi, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq] at fz'
          obtain ⟨r, e, _⟩ := most_spec hm fz'.1 fz'.2
          obtain ⟨u, rfl, hu⟩ := num_key hn
          have hw : (Tm.app (.cast .wrap) (some u) [] [a]).eval F T φ = .int z := by
            simp only [Tm.eval, got_plain h2 rfl, runScalar, Got.out, Tm.evals, List.getD_cons_zero, hz, Option.getD_some, Cast.run, hu,
              Key.val, Key.it, Val.toInt]
            exact congrArg Val.int (wrap_same fz)
          refine slimmed_got (got_num (r := r) (by rw [h1.1, h1.2]; rfl) hn (by rw [hz]; exact e)) h1.2 k (num_run hn ?_)
          simp only [Tm.evals, List.getD_cons_zero, List.getD_cons_succ, hw]
          exact e
        · cases k
      · cases k
    · cases k

def range (T : Types) (a : Tm) : Option (Int × Int) :=
  match a with
  | .app op ty [] [.app (.cast .wrap) u [] _, .int d] => match num T ty with
    | some (false, w) =>
      if (T.plain op ty [] && op.scalar) && T.plain (.cast .wrap) u [] && u == ty then (most op w d).map (0, ·) else none
    | _ => none
  | .app (.cast .exact) ty [] [.app (.cast .wrap) u [] _] => match num T ty, kind T u with
    | some (s, w), some k =>
      if T.plain (.cast .exact) ty [] && T.plain (.cast .wrap) u [] && within k ⟨s, w.bits⟩ then some (k.lo, k.hi) else none
    | _, _ => none
  | .app (.total .and) ty [] [_, .int c] | .app (.total .and) ty [] [.int c, _] => match num T ty with
    | some (s, w) => if T.plain (.total .and) ty [] && decide (0 ≤ c) && (IT.mk s w.bits).fits c then some (0, c) else none
    | none => none
  | _ => none

theorem and_range {s : Bool} {w : IntW} {c : Int} (h0 : 0 ≤ c) (hc : (IT.mk s w.bits).fits c = true) (x : Nat) :
    0 ≤ (IT.mk s w.bits).wrap (Nat.land x ((IT.mk s w.bits).rep c)) ∧ (IT.mk s w.bits).wrap (Nat.land x ((IT.mk s w.bits).rep c)) ≤ c := by
  have h1 : (((IT.mk s w.bits).rep c : Nat) : Int) = c := by
    rw [rep_val]
    unfold IT.fits IT.lo IT.hi at hc
    cases s <;> cases w <;> simp [IntW.bits] at hc ⊢ <;> omega
  have h2 : Nat.land x ((IT.mk s w.bits).rep c) ≤ (IT.mk s w.bits).rep c := Nat.and_le_right
  have h3 : (IT.mk s w.bits).fits (Nat.land x ((IT.mk s w.bits).rep c)) = true := by
    simp only [IT.fits, Bool.and_eq_true, decide_eq_true_eq] at hc ⊢
    have h4 : (IT.mk s w.bits).lo ≤ 0 := by have := fits_zero s w; simp only [IT.fits, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1
    omega
  rw [wrap_same h3]
  omega

theorem range_spec {a : Tm} {l h : Int} (hr : range T.types a = some (l, h)) :
    l ≤ (a.eval F T φ).toInt ∧ (a.eval F T φ).toInt ≤ h := by
  unfold range at hr
  split at hr
  · rename_i op ty u y d
    split at hr
    · rename_i w hn
      split at hr
      · rename_i hp
        simp only [Bool.and_eq_true, beq_iff_eq] at hp
        obtain ⟨⟨h1, h2⟩, rfl⟩ := hp
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hr
        obtain ⟨m, hm, rfl, rfl⟩ := hr
        obtain ⟨t, rfl, ht⟩ := num_key hn
        have k := kind_wrap (T := T.types) (u := some t) (t := ⟨false, w.bits⟩) (by unfold kind; dsimp only; rw [ht]) ((Tm.evals F T φ y).getD 0 (.int 0))
        simp only [IT.lo, IT.hi, Bool.false_eq_true, ite_false] at k
        obtain ⟨r, e, r1, r2⟩ := most_spec hm k.1 k.2
        rw [Tm.eval, got_plain h1.1 h1.2, num_run (r := r) hn (by
          simp only [Tm.evals, List.getD_cons_zero, List.getD_cons_succ, Tm.eval, got_plain h2 rfl, runScalar, Got.out]
          exact e)]
        exact ⟨r1, r2⟩
      · cases hr
    · cases hr
  · rename_i ty u y
    split at hr
    · rename_i s w k hn hk
      split at hr
      · rename_i hp
        cases hr
        simp only [Bool.and_eq_true] at hp
        obtain ⟨⟨h1, h2⟩, h3⟩ := hp
        obtain ⟨r1, r2⟩ := kind_wrap hk ((Tm.evals F T φ y).getD 0 (.int 0))
        obtain ⟨t, rfl, ht⟩ := num_key hn
        simp only [Tm.eval, got_plain h1 rfl, got_plain h2 rfl, runScalar, Got.out, Tm.evals, List.getD_cons_zero]
        generalize Cast.wrap.run T.types (u.getD 0) ((Tm.evals F T φ y).getD 0 (.int 0)) = v at r1 r2 ⊢
        have e : (Cast.exact.run T.types ((some t).getD 0) v).toInt = v.toInt := by
          simp only [Option.getD_some, Cast.run, ht, Key.isInt, ite_true, Key.val, Key.it]
          exact wrap_same (within_fits h3 r1 r2)
        rw [e]; exact ⟨r1, r2⟩
      · cases hr
    · cases hr
  · rename_i ty y c _
    split at hr
    · rename_i s w hn
      split at hr
      · rename_i hp
        cases hr
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
        obtain ⟨⟨h1, h2⟩, h3⟩ := hp
        rw [Tm.eval, got_plain h1 rfl, num_run (r := (IT.mk s w.bits).wrap (Nat.land ((IT.mk s w.bits).rep (y.eval F T φ).toInt) ((IT.mk s w.bits).rep h))) hn rfl]
        exact and_range h2 h3 _
      · cases hr
    · cases hr
  · rename_i ty c y _
    split at hr
    · rename_i s w hn
      split at hr
      · rename_i hp
        cases hr
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
        obtain ⟨⟨h1, h2⟩, h3⟩ := hp
        rw [Tm.eval, got_plain h1 rfl, num_run (r := (IT.mk s w.bits).wrap (Nat.land ((IT.mk s w.bits).rep h) ((IT.mk s w.bits).rep (y.eval F T φ).toInt))) hn rfl]
        rw [show Nat.land ((IT.mk s w.bits).rep h) ((IT.mk s w.bits).rep (y.eval F T φ).toInt) = Nat.land ((IT.mk s w.bits).rep (y.eval F T φ).toInt) ((IT.mk s w.bits).rep h) from Nat.and_comm _ _]
        exact and_range h2 h3 _
      · cases hr
    · cases hr
  · cases hr

def exactly : Op → Bool | .arith .mul | .total .mulSat => true | _ => false

def closeRun (T : Tables) (op : Op) (ty : Option Ty) (tys : List (Option Ty)) (as : List Tm) : Option Tm :=
  if exactly op && T.types.plain op ty tys then match num T.types ty, as with
    | some (s, w), [a, .int k] | some (s, w), [.int k, a] => match power w.bits k.toNat, range T.types a with
      | some n, some (l, h) =>
        if decide (0 ≤ k) && (IT.mk s w.bits).fits (l * k) && (IT.mk s w.bits).fits (h * k) then slimmed T.types (.total .shlWrap) ty [a, .int n] else none
      | _, _ => none
    | _, _ => none
  else none

theorem close_eval {s : Bool} {w : IntW} {op : Op} {k z l h : Int} {n : Nat} (ho : exactly op = true) (hn : power w.bits k.toNat = some n)
    (h0 : 0 ≤ k) (h1 : (IT.mk s w.bits).fits (l * k) = true) (h2 : (IT.mk s w.bits).fits (h * k) = true) (h3 : l ≤ z) (h4 : z ≤ h) :
    eval ⟨s, w.bits⟩ op z k = some (z * k) ∧ eval ⟨s, w.bits⟩ op k z = some (z * k) ∧
      eval ⟨s, w.bits⟩ (.total .shlWrap) z n = some (z * k) := by
  have hf : (IT.mk s w.bits).fits (z * k) = true := by
    simp only [IT.fits, Bool.and_eq_true, decide_eq_true_eq] at h1 h2 ⊢
    have a := Int.mul_le_mul_of_nonneg_right h3 h0
    have b := Int.mul_le_mul_of_nonneg_right h4 h0
    omega
  have g := List.find?_some hn
  have g2 := List.mem_range.mp (List.mem_of_find?_eq_some hn)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at g
  have hk : k = 2 ^ n := by
    have : (k.toNat : Int) = ((2 ^ n : Nat) : Int) := by rw [g.2]
    rw [Int.toNat_of_nonneg h0] at this
    simpa using this
  refine ⟨?_, ?_, ?_⟩
  · unfold exactly at ho
    split at ho <;> first | (cases ho; done) | simp only [eval, Arith.run, Total.int, keep_same hf, clamp_same hf]
  · unfold exactly at ho
    split at ho <;> first | (cases ho; done) | simp only [eval, Arith.run, Total.int, Int.mul_comm k z, keep_same hf, clamp_same hf]
  · simp only [eval, Total.int]
    rw [show ((n : Int)) = ((n : Nat) : Int) from rfl, masked_lt (t := ⟨s, w.bits⟩) g2, ← hk, wrap_same hf]

def closeRule : Rule where
  run := closeRun
  sound {F T φ op ty tys as t} h k := by
    unfold closeRun at k
    split at k
    · rename_i hp
      rw [Bool.and_eq_true] at hp
      obtain ⟨ho, hp⟩ := hp
      have hs : op.scalar = true := by unfold exactly at ho; split at ho <;> first | rfl | cases ho
      have hp' : (T.types.plain op ty tys && op.scalar) = true := by rw [hp, hs]; rfl
      split at k
      · rename_i s w a c hn
        split at k
        · rename_i n l u hw hr
          split at k
          · rename_i hc
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            obtain ⟨r1, r2⟩ := range_spec (F := F) (φ := φ) hr
            obtain ⟨e1, _, e3⟩ := close_eval (op := op) ho hw hc.1.1 hc.1.2 hc.2 r1 r2
            exact slimmed_got (got_num hp' hn e1) rfl k (num_run hn e3)
          · cases k
        · cases k
      · rename_i s w c a _ hn
        split at k
        · rename_i n l u hw hr
          split at k
          · rename_i hc
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            obtain ⟨r1, r2⟩ := range_spec (F := F) (φ := φ) hr
            obtain ⟨_, e2, e3⟩ := close_eval (op := op) ho hw hc.1.1 hc.1.2 hc.2 r1 r2
            exact slimmed_got (got_num hp' hn e2) rfl k (num_run hn e3)
          · cases k
        · cases k
      · cases k
    · cases k

def pickBoolRun (T : Tables) (op : Op) (ty : Option Ty) (tys : List (Option Ty)) (as : List Tm) : Option Tm :=
  match op, as with
  | .select, [c, a, b] =>
    if T.types.plain op ty tys && truth T.types (tys.getD 0 none) then match a, b with
      | .bool true, .bool false => some c
      | .bool false, .bool true => negate T.types ty c
      | .int 1, .int 0 => if (num T.types ty).isSome then widen T.types ty (tys.getD 0 none) c else none
      | .int 0, .int 1 => if (num T.types ty).isSome then (negate T.types (tys.getD 0 none) c).bind (widen T.types ty (tys.getD 0 none)) else none
      | _, _ => none
    else none
  | _, _ => none

def pickBoolRule : Rule where
  run := pickBoolRun
  sound {F T φ op ty tys as t} h k := by
    unfold pickBoolRun at k
    split at k
    · rename_i c a b
      split at k
      · rename_i hp
        rw [Bool.and_eq_true] at hp
        obtain ⟨h1, h2⟩ := hp
        obtain ⟨x, hx⟩ := typed_bool h (k := 0) h2 (v := c.eval F T φ) rfl
        have e : got F T .select ty tys (Tm.evals F T φ [c, a, b]) = .val (some (if x then a.eval F T φ else b.eval F T φ)) := by
          rw [got_plain h1 rfl]
          simp only [runScalar, Tm.evals, List.getD_cons_zero, List.getD_cons_succ, hx, Val.isTrue]
        split at k
        · cases k; rw [e, hx]; cases x <;> rfl
        · rw [e, negate_eval k hx]; cases x <;> rfl
        · split at k
          · rename_i hn
            obtain ⟨v, hv, hb⟩ := truth_key h2
            rw [hv] at k
            obtain ⟨⟨s, w⟩, hn⟩ := Option.isSome_iff_exists.mp hn
            obtain ⟨u, rfl, hu⟩ := num_key hn
            refine widen_got (k := ⟨false, 1⟩) e (by unfold kind; dsimp only; rw [hb]) (by rw [hx]; unfold Types.ok Types.depth Types.has; rw [hb]) k ?_
            simp only [hx, Option.getD_some, Cast.run, hu, Key.isInt, ite_true, Key.val, Key.it, Tm.eval]
            cases x
            · exact congrArg Val.int (wrap_same (fits_zero s w))
            · exact congrArg Val.int (wrap_same (fits_one s w))
          · cases k
        · split at k
          · rename_i hn
            obtain ⟨d, hd, k⟩ := Option.bind_eq_some_iff.mp k
            obtain ⟨v, hv, hb⟩ := truth_key h2
            rw [hv] at k
            have hy := negate_eval hd hx
            obtain ⟨⟨s, w⟩, hn⟩ := Option.isSome_iff_exists.mp hn
            obtain ⟨u, rfl, hu⟩ := num_key hn
            refine widen_got (k := ⟨false, 1⟩) e (by unfold kind; dsimp only; rw [hb]) (by rw [hy]; unfold Types.ok Types.depth Types.has; rw [hb]) k ?_
            simp only [hy, Option.getD_some, Cast.run, hu, Key.isInt, ite_true, Key.val, Key.it, Tm.eval]
            cases x
            · exact congrArg Val.int (wrap_same (fits_one s w))
            · exact congrArg Val.int (wrap_same (fits_zero s w))
          · cases k
        · cases k
      · cases k
    · cases k

theorem boolRun_and {ty : Option Ty} {tys : List (Option Ty)} {a : Tm} {x b : Bool} (hk : T.types.key (ty.getD 0) = .bool)
    (hx : a.eval F T φ = .bool x) :
    runScalar T.types (.total .and) ty tys (Tm.evals F T φ [a, .bool b]) = .val (some ((if b then a else Tm.bool false).eval F T φ)) ∧
    runScalar T.types (.total .and) ty tys (Tm.evals F T φ [.bool b, a]) = .val (some ((if b then a else Tm.bool false).eval F T φ)) := by
  simp only [runScalar, Total.run, hk, Tm.evals, List.getD_cons_zero, List.getD_cons_succ, hx, Tm.eval]
  cases b <;> simp only [ite_true, ite_false, Bool.false_eq_true, hx, Tm.eval] <;> cases x <;> exact ⟨rfl, rfl⟩

theorem boolRun_or {ty : Option Ty} {tys : List (Option Ty)} {a : Tm} {x b : Bool} (hk : T.types.key (ty.getD 0) = .bool)
    (hx : a.eval F T φ = .bool x) :
    runScalar T.types (.total .or) ty tys (Tm.evals F T φ [a, .bool b]) = .val (some ((if b then Tm.bool true else a).eval F T φ)) ∧
    runScalar T.types (.total .or) ty tys (Tm.evals F T φ [.bool b, a]) = .val (some ((if b then Tm.bool true else a).eval F T φ)) := by
  simp only [runScalar, Total.run, hk, Tm.evals, List.getD_cons_zero, List.getD_cons_succ, hx, Tm.eval]
  cases b <;> simp only [ite_true, ite_false, Bool.false_eq_true, hx, Tm.eval] <;> cases x <;> exact ⟨rfl, rfl⟩

theorem boolRun_xor {ty : Option Ty} {tys : List (Option Ty)} {a : Tm} {x : Bool} (hk : T.types.key (ty.getD 0) = .bool)
    (hx : a.eval F T φ = .bool x) :
    runScalar T.types (.total .xor) ty tys (Tm.evals F T φ [a, .bool false]) = .val (some (a.eval F T φ)) ∧
    runScalar T.types (.total .xor) ty tys (Tm.evals F T φ [.bool false, a]) = .val (some (a.eval F T φ)) := by
  simp only [runScalar, Total.run, hk, Tm.evals, List.getD_cons_zero, List.getD_cons_succ, hx, Tm.eval]
  cases x <;> exact ⟨rfl, rfl⟩

def boolRun (T : Tables) (op : Op) (ty : Option Ty) (tys : List (Option Ty)) (as : List Tm) : Option Tm :=
  if T.types.plain op ty tys && isBool T.types ty && truth T.types (tys.getD 0 none) && truth T.types (tys.getD 1 none) then
    match op, as with
    | .total .and, [a, .bool b] | .total .and, [.bool b, a] => some (if b then a else .bool false)
    | .total .or, [a, .bool b] | .total .or, [.bool b, a] => some (if b then .bool true else a)
    | .total .xor, [a, .bool false] | .total .xor, [.bool false, a] => some a
    | _, _ => none
  else none

def boolRule : Rule where
  run := boolRun
  sound {F T φ op ty tys as t} h k := by
    unfold boolRun at k
    split at k
    · rename_i hp
      simp only [Bool.and_eq_true, isBool, beq_iff_eq] at hp
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hp
      have at0 : ∀ {a b : Tm}, as = [a, b] → ∃ x, a.eval F T φ = .bool x := fun e => typed_bool h (k := 0) h3 (by rw [e]; rfl)
      have at1 : ∀ {a b : Tm}, as = [a, b] → ∃ x, b.eval F T φ = .bool x := fun e => typed_bool h (k := 1) h4 (by rw [e]; rfl)
      split at k
      · rename_i a b; obtain ⟨x, hx⟩ := at0 rfl; cases k; rw [got_plain h1 rfl]; exact boolRun_and h2 hx |>.1
      · rename_i b a _; obtain ⟨x, hx⟩ := at1 rfl; cases k; rw [got_plain h1 rfl]; exact boolRun_and h2 hx |>.2
      · rename_i a b; obtain ⟨x, hx⟩ := at0 rfl; cases k; rw [got_plain h1 rfl]; exact boolRun_or h2 hx |>.1
      · rename_i b a _; obtain ⟨x, hx⟩ := at1 rfl; cases k; rw [got_plain h1 rfl]; exact boolRun_or h2 hx |>.2
      · rename_i a; obtain ⟨x, hx⟩ := at0 rfl; cases k; rw [got_plain h1 rfl]; exact boolRun_xor h2 hx |>.1
      · rename_i a _; obtain ⟨x, hx⟩ := at1 rfl; cases k; rw [got_plain h1 rfl]; exact boolRun_xor h2 hx |>.2
      · cases k
    · cases k

def beyond (t : IT) (o : Total) (k : Int) : Option Bool :=
  match o with
  | .lt => if k ≤ t.lo then some false else if t.hi < k then some true else none
  | .le => if t.hi ≤ k then some true else if k < t.lo then some false else none
  | .gt => if t.hi ≤ k then some false else if k < t.lo then some true else none
  | .ge => if k ≤ t.lo then some true else if t.hi < k then some false else none
  | _ => none

def across : Total → Total | .lt => .gt | .gt => .lt | .le => .ge | .ge => .le | o => o

theorem one_if {p : Prop} [Decidable p] : ((if p then (1 : Int) else 0) != 0) = decide p := by by_cases h : p <;> simp [h]

theorem beyond_run {T : Types} {t : IT} {o : Total} {k z : Int} {c : Bool} {ty arg : Ty} (h : beyond t o k = some c) (hk : T.key ty = .bool)
    (hz : t.fits z = true) : o.run T ty arg (.int z) (.int k) = .bool c := by
  simp only [IT.fits, Bool.and_eq_true, decide_eq_true_eq] at hz
  unfold beyond at h
  split at h
  case h_5 => cases h
  all_goals
    simp only [Total.run, hk, Key.val, Total.int, Val.bool.injEq]
    split at h
    · cases h; first | exact one_if.trans (decide_eq_true (by simp only [Val.toInt]; omega)) | exact one_if.trans (decide_eq_false (by simp only [Val.toInt]; omega))
    · split at h
      · cases h; first | exact one_if.trans (decide_eq_true (by simp only [Val.toInt]; omega)) | exact one_if.trans (decide_eq_false (by simp only [Val.toInt]; omega))
      · cases h

theorem across_run {T : Types} {t : IT} {o : Total} {k z : Int} {c : Bool} {ty arg : Ty} (h : beyond t (across o) k = some c) (hk : T.key ty = .bool)
    (hz : t.fits z = true) : o.run T ty arg (.int k) (.int z) = .bool c := by
  have := beyond_run (arg := arg) h hk hz
  cases o <;> first | (cases h; done) | (simp only [across, Total.run, hk, Key.val, Total.int, Val.toInt] at this ⊢; exact this)

def beyondRun (T : Tables) (op : Op) (ty : Option Ty) (tys : List (Option Ty)) (as : List Tm) : Option Tm :=
  match op, as with
  | .total o, [_, .int k] => if T.types.plain (.total o) ty tys && isBool T.types ty then
      (num T.types (tys.getD 0 none)).bind fun q => (beyond ⟨q.1, q.2.bits⟩ o k).map .bool else none
  | .total o, [.int k, _] => if T.types.plain (.total o) ty tys && isBool T.types ty then
      (num T.types (tys.getD 1 none)).bind fun q => (beyond ⟨q.1, q.2.bits⟩ (across o) k).map .bool else none
  | _, _ => none

def beyondRule : Rule where
  run := beyondRun
  sound {F T φ op ty tys as t} h k := by
    unfold beyondRun at k
    split at k
    · rename_i o a c
      split at k
      · rename_i hp
        simp only [Bool.and_eq_true, isBool, beq_iff_eq] at hp
        obtain ⟨⟨s, w⟩, hn, k⟩ := Option.bind_eq_some_iff.mp k
        obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp k
        obtain ⟨z, hz, hf⟩ := typed_int h (k := 0) hn (v := a.eval F T φ) rfl
        rw [got_plain hp.1 rfl]
        simp only [runScalar, Tm.evals, List.getD_cons_zero, List.getD_cons_succ, Tm.eval, hz]
        rw [beyond_run hb hp.2 hf]
      · cases k
    · rename_i o c a _
      split at k
      · rename_i hp
        simp only [Bool.and_eq_true, isBool, beq_iff_eq] at hp
        obtain ⟨⟨s, w⟩, hn, k⟩ := Option.bind_eq_some_iff.mp k
        obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp k
        obtain ⟨z, hz, hf⟩ := typed_int h (k := 1) hn (v := a.eval F T φ) rfl
        rw [got_plain hp.1 rfl]
        simp only [runScalar, Tm.evals, List.getD_cons_zero, List.getD_cons_succ, Tm.eval, hz]
        rw [across_run hb hp.2 hf]
      · cases k
    · cases k

def variant (T : Types) (t : Ty) (v : Nat) : Option Nat :=
  match T.key t with
  | .adt _ _ => match T.shape t with | .enum vs => some (vs.getD v []).length | .struct _ => none
  | _ => none

theorem ok_variant {T : Types} {t : Ty} {v : Val} {k n : Nat} (h : T.ok t v) (hk : variant T t k = some n) :
    ∃ j vs, v = .enm j vs ∧ (j = k → vs.length = n) := by
  unfold variant at hk
  split at hk
  · rename_i d as hd
    split at hk
    · rename_i ts hs
      cases hk
      unfold Types.ok Types.depth Types.has at h
      rw [hd] at h
      cases v <;> dsimp only at h <;> first | (cases h; done) | skip
      · rw [hs] at h; cases h
      · rw [hs] at h
        rw [Bool.and_eq_true] at h
        exact ⟨_, _, rfl, fun e => e ▸ all2_length h.2⟩
    · cases hk
  · cases hk

def sureField : Sure where
  run T _ _ op _ tys as := match op, tys, as with
    | .enumGet v f, some t :: _, [_] => match variant T.types t v with | some n => decide (f < n) | none => false
    | _, _, _ => false
  sound {F T _ φ _ op ty tys as} _ _ _ ht h := by
    split at h
    · rename_i v f t tl a _
      split at h
      · rename_i n hn
        have hf : f < n := of_decide_eq_true h
        obtain ⟨j, vs, e, hl⟩ := ok_variant (ht 0 t (a.eval F T φ) rfl rfl) hn
        have e : Tm.evals F T φ [a] = [.enm j vs] := by simp only [Tm.evals, e]
        have key : ∃ w, act F T ⟨∅, [], 0⟩ (fun _ => 0) (.enumGet v f) ty (some t :: tl) [.enm j vs] = .val (some w) ⟨∅, [], 0⟩ := by
          by_cases c : j = v
          · refine ⟨vs[f]'(by rw [hl c]; exact hf), ?_⟩
            show (if j = v then match vs[f]? with
                | some x => Act.val (some x) _
                | none => .wrong .stuck
              else _) = _
            rw [ite_eq_left c, List.getElem?_eq_getElem (by rw [hl c]; exact hf)]
          · refine ⟨T.types.load (ty.getD 0) (F.other (.enm j vs) v f), ?_⟩
            show (if j = v then _ else Act.val (some (T.types.load (ty.getD 0) (F.other (.enm j vs) v f))) _) = _
            rw [ite_eq_right c]
        rw [e]
        obtain ⟨w, hw⟩ := key
        exact ⟨some w, by unfold got; rw [hw]⟩
      · cases h
    · cases h

theorem got_param {op : Op} {ty : Option Ty} {tys : List (Option Ty)} {vs : List Val}
    (h : T.types.param op (ty.getD 0) (tys.map fun u => match u with | some u => T.types.key u | none => .int true .w64) = true)
    (ht : op.mayTrap = false) : ∃ v, got F T op ty tys vs = .val v := by
  have e : act F T ⟨∅, [], 0⟩ (fun _ => 0) op ty tys vs = F.lanes T.types op (ty.getD 0)
      (tys.map fun u => match u with | some u => T.types.key u | none => .int true .w64) vs ⟨∅, [], 0⟩ := by
    unfold act
    exact ite_eq_left h
  unfold Fixed.lanes at e
  simp only [ht, Bool.false_eq_true, ite_false] at e
  exact ⟨_, by unfold got; rw [e]⟩

def sureParam : Sure where
  run T _ _ op ty tys _ := !op.mayTrap && T.types.param op (ty.getD 0) (tys.map fun u => match u with | some u => T.types.key u | none => .int true .w64)
  sound _ _ _ _ h := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact got_param h.2 h.1

def sureSet : Sure where
  run T _ _ op _ tys as := match op, tys, as with
    | .set, some t :: _, [_, .int z, _] => match T.types.fields t with | some n => decide (z.toNat < n) | none => false
    | _, _, _ => false
  sound {F T _ φ _ op ty tys as} _ _ _ ht h := by
    split at h
    · rename_i t tl a z b _
      split at h
      · rename_i n hn
        have hz : z.toNat < n := of_decide_eq_true h
        obtain ⟨vs, hv, hl⟩ := ok_fields (ht 0 t (a.eval F T φ) rfl rfl) hn
        have e : act F T ⟨∅, [], 0⟩ (fun _ => 0) .set ty (some t :: tl) (Tm.evals F T φ [a, .int z, b]) =
            .val (some (.agg (vs.set z.toNat (b.eval F T φ)))) ⟨∅, [], 0⟩ := by
          simp only [Tm.evals, hv]
          show (if z.toNat < vs.length then Act.val (some (.agg (vs.set z.toNat (b.eval F T φ)))) _ else .trap .bounds) = _
          rw [ite_eq_left (by rw [hl]; exact hz)]
        exact ⟨_, by unfold got; rw [e]⟩
      · cases h
    · cases h

def sures : List Sure := baseSures ++ [sureField, sureSet, sureParam]

def rules : List Rule := baseRules ++ [unitRule, notRule, shiftRule, pickBoolRule, boolRule, widenRule, floorRule, closeRule, beyondRule]

end Ir.Arms
