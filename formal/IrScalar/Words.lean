import IrArms.Bound
set_option autoImplicit false

namespace Ir.Scalar

open Arms

variable {F : Fixed} {T : Tables} {φ : Nat → Val}

def lowest (T : Types) (M : Nat) : Nat → Tm → Tm
  | n + 1, .app op u tys as => match op, num T u, as with
    | .total .and, some (s, w), [a, .int k] => if T.plain (.total .and) u tys && (IT.mk s w.bits).rep k % M == M - 1 then lowest T M n a else .app op u tys as
    | .cast .exact, some _, [a] => if T.plain (.cast .exact) u tys then .app (.cast .exact) u tys [lowest T M n a] else .app op u tys as
    | .cast .wrap, some _, [a] => if T.plain (.cast .wrap) u tys then .app (.cast .wrap) u tys [lowest T M n a] else .app op u tys as
    | _, _, _ => .app op u tys as
  | _, t => t

theorem int_toInt (z : Int) : (Val.int z).toInt = z := rfl

theorem wrap_part (s : Bool) (w : IntW) (z : Int) : (IT.mk s w.bits).wrap z % 64 = z % 64 := by
  unfold IT.wrap IT.rep
  cases s <;> cases w <;> simp [IntW.bits] <;> first | omega | (split <;> omega)

def Step (M : Nat) : Prop := ∃ n, n ≤ 6 ∧ M = 2 ^ n

theorem step_of (w : IntW) : Step w.bits := by
  cases w <;> first | exact ⟨3, by decide, rfl⟩ | exact ⟨4, by decide, rfl⟩ | exact ⟨5, by decide, rfl⟩ | exact ⟨6, by decide, rfl⟩

theorem step_le {M : Nat} (hM : Step M) {a b : Int} (h : a % 64 = b % 64) : a % M = b % M := by
  obtain ⟨n, hn, rfl⟩ := hM
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => simp only [Nat.reducePow, Int.cast_ofNat_Int] <;> omega

theorem land_part {M : Nat} (hM : Step M) {x k : Nat} (h : k % M = M - 1) : Nat.land x k % M = x % M := by
  obtain ⟨n, _, rfl⟩ := hM
  rw [show Nat.land x k = x &&& k from rfl, Nat.and_mod_two_pow, h, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]

theorem rep_part (s : Bool) (w : IntW) (z : Int) : ((IT.mk s w.bits).rep z : Int) % 64 = z % 64 := by
  unfold IT.rep
  cases w <;> simp [IntW.bits] <;> omega

theorem lowest_spec {M : Nat} (hM : Step M) : ∀ (n : Nat) (t : Tm), ((lowest T.types M n t).eval F T φ).toInt % M = (t.eval F T φ).toInt % M
  | 0, t => by unfold lowest; rfl
  | n + 1, t => by
    unfold lowest
    split
    · rename_i m op u tys as e
      cases e
      split
      · rename_i s w a k hn
        split
        · rename_i hp
          rw [Bool.and_eq_true, beq_iff_eq] at hp
          rw [lowest_spec hM n a, Tm.eval, got_plain hp.1 rfl, num_run (r := (IT.mk s w.bits).wrap (Nat.land ((IT.mk s w.bits).rep (a.eval F T φ).toInt) ((IT.mk s w.bits).rep k))) hn rfl]
          simp only [Got.out, int_toInt]
          rw [step_le hM (wrap_part s w _), ← step_le hM (rep_part s w (a.eval F T φ).toInt), ← Int.natCast_emod, ← Int.natCast_emod, land_part hM hp.2]
        · rfl
      · rename_i q a hn
        split
        · rename_i hp
          obtain ⟨v, rfl, hv⟩ := num_key (s := q.1) (w := q.2) hn
          have ih := lowest_spec hM n a
          simp only [Tm.eval, got_plain hp rfl, runScalar, Got.out, Tm.evals, List.getD_cons_zero, Option.getD_some, Cast.run, hv, Key.isInt, ite_true, Key.val, Key.it, int_toInt]
          rw [step_le hM (wrap_part _ _ _), step_le hM (wrap_part _ _ (a.eval F T φ).toInt), ih]
        · rfl
      · rename_i q a hn
        split
        · rename_i hp
          obtain ⟨v, rfl, hv⟩ := num_key (s := q.1) (w := q.2) hn
          have ih := lowest_spec hM n a
          simp only [Tm.eval, got_plain hp rfl, runScalar, Got.out, Tm.evals, List.getD_cons_zero, Option.getD_some, Cast.run, hv, Key.val, Key.it, int_toInt]
          rw [step_le hM (wrap_part _ _ _), step_le hM (wrap_part _ _ (a.eval F T φ).toInt), ih]
        · rfl
      · rfl
    · rfl

theorem masked_part (s : Bool) (w : IntW) {a b : Int} (h : a % w.bits = b % w.bits) : (IT.mk s w.bits).masked a = (IT.mk s w.bits).masked b := by
  unfold IT.masked; dsimp only; rw [h]

def under (T : Types) : Nat → Tm → Option Int
  | _, .int k => if 0 ≤ k then some k else none
  | n + 1, .app op u tys as => match op, num T u, as with
    | .total .and, some (s, w), [_, .int k] => if T.plain (.total .and) u tys && decide (0 ≤ k) && (IT.mk s w.bits).fits k then some k else none
    | .cast .exact, some _, [a] => if T.plain (.cast .exact) u tys then (under T n a).filter (· ≤ 127) else none
    | .cast .wrap, some _, [a] => if T.plain (.cast .wrap) u tys then (under T n a).filter (· ≤ 127) else none
    | _, _, _ => none
  | _, _ => none

theorem wrap_small (s : Bool) (w : IntW) {z : Int} (h0 : 0 ≤ z) (h1 : z ≤ 127) : (IT.mk s w.bits).wrap z = z :=
  wrap_same (by unfold IT.fits IT.lo IT.hi; cases s <;> cases w <;> simp [IntW.bits] <;> omega)

theorem under_spec : ∀ (n : Nat) {t : Tm} {k : Int}, under T.types n t = some k → 0 ≤ (t.eval F T φ).toInt ∧ (t.eval F T φ).toInt ≤ k := by
  intro n
  induction n with
  | zero =>
    intro t k h
    unfold under at h
    split at h
    · split at h
      · cases h; rename_i h0; exact ⟨h0, Int.le_refl _⟩
      · cases h
    · rename_i e; cases e
    · cases h
  | succ n ih =>
    intro t k h
    unfold under at h
    split at h
    · split at h
      · cases h; rename_i h0; exact ⟨h0, Int.le_refl _⟩
      · cases h
    · rename_i m op u tys as e
      cases e
      split at h
      · rename_i s w a c hn
        split at h
        · rename_i hp
          cases h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
          rw [Tm.eval, got_plain hp.1.1 rfl, num_run (r := (IT.mk s w.bits).wrap (Nat.land ((IT.mk s w.bits).rep (a.eval F T φ).toInt) ((IT.mk s w.bits).rep k))) hn rfl]
          exact and_range hp.1.2 hp.2 _
        · cases h
      · rename_i q a hn
        split at h
        · rename_i hp
          rw [Option.filter_eq_some_iff] at h
          obtain ⟨h1, h2⟩ := h
          have h2 := of_decide_eq_true h2
          obtain ⟨v, rfl, hv⟩ := num_key (s := q.1) (w := q.2) hn
          have i := ih h1
          simp only [Tm.eval, got_plain hp rfl, runScalar, Got.out, Tm.evals, List.getD_cons_zero, Option.getD_some, Cast.run, hv, Key.isInt, ite_true, Key.val, Key.it, int_toInt]
          rw [wrap_small q.1 q.2 i.1 (Int.le_trans i.2 h2)]; exact i
        · cases h
      · rename_i q a hn
        split at h
        · rename_i hp
          rw [Option.filter_eq_some_iff] at h
          obtain ⟨h1, h2⟩ := h
          have h2 := of_decide_eq_true h2
          obtain ⟨v, rfl, hv⟩ := num_key (s := q.1) (w := q.2) hn
          have i := ih h1
          simp only [Tm.eval, got_plain hp rfl, runScalar, Got.out, Tm.evals, List.getD_cons_zero, Option.getD_some, Cast.run, hv, Key.val, Key.it, int_toInt]
          rw [wrap_small q.1 q.2 i.1 (Int.le_trans i.2 h2)]; exact i
        · cases h
      · cases h
    · cases h

def freely : Op → Option Op
  | .arith .shl => some (.total .shlWrap)
  | .arith .shr => some (.total .shrWrap)
  | _ => none

def turning : Op → Bool | .total .shlWrap | .total .shrWrap | .total .rotl | .total .rotr => true | _ => false

def isInt : Tm → Bool | .int _ => true | _ => false

def amountRun (T : Tables) (op : Op) (ty : Option Ty) (tys : List (Option Ty)) (as : List Tm) : Option Tm :=
  match num T.types ty, as with
  | some (_, w), [x, y] => if !isInt y && T.types.plain op ty tys then match freely op with
      | some o => (under T.types 4 y).bind fun k => if k < w.bits then slimmed T.types o ty [x, lowest T.types w.bits 4 y] else none
      | none => if turning op && !(lowest T.types w.bits 4 y).same y then slimmed T.types op ty [x, lowest T.types w.bits 4 y] else none
    else none
  | _, _ => none

def amountRule : Rule where
  run := amountRun
  sound {F T φ op ty tys as t} ht h := by
    unfold amountRun at h
    split at h
    · rename_i s w x y hn
      split at h
      · rename_i hp
        rw [Bool.and_eq_true] at hp
        have same : (IT.mk s w.bits).masked ((lowest T.types w.bits 4 y).eval F T φ).toInt = (IT.mk s w.bits).masked (y.eval F T φ).toInt :=
          masked_part s w (lowest_spec (step_of w) 4 y)
        split at h
        · rename_i o ho
          rw [Option.bind_eq_some_iff] at h
          obtain ⟨k, hk, h⟩ := h
          split at h
          · rename_i hw
            obtain ⟨u0, u1⟩ := under_spec (F := F) (φ := φ) 4 hk
            have am : (IT.mk s w.bits).amount (y.eval F T φ).toInt = some (y.eval F T φ).toInt.toNat := by
              unfold IT.amount; exact ite_eq_left ⟨u0, by dsimp only; omega⟩
            have ma : (IT.mk s w.bits).masked (y.eval F T φ).toInt = (y.eval F T φ).toInt.toNat := by
              unfold IT.masked; dsimp only; rw [Int.emod_eq_of_lt u0 (by omega)]
            unfold freely at ho
            split at ho <;> cases ho
            · refine slimmed_got (got_num (r := (IT.mk s w.bits).wrap ((x.eval F T φ).toInt * 2 ^ (y.eval F T φ).toInt.toNat)) (by rw [hp.2]; rfl) hn ?_) rfl h (num_run hn ?_)
              · simp only [Arms.eval, Arith.run, am]
              · simp only [Arms.eval, Total.int, Tm.evals, List.getD_cons_zero, List.getD_cons_succ, same, ma]
            · refine slimmed_got (got_num (r := (x.eval F T φ).toInt / 2 ^ (y.eval F T φ).toInt.toNat) (by rw [hp.2]; rfl) hn ?_) rfl h (num_run hn ?_)
              · simp only [Arms.eval, Arith.run, am]
              · simp only [Arms.eval, Total.int, Tm.evals, List.getD_cons_zero, List.getD_cons_succ, same, ma]
          · cases h
        · split at h
          · rename_i hq
            rw [Bool.and_eq_true] at hq
            have hq := hq.1
            unfold turning at hq
            split at hq <;> first | (cases hq; done) | skip
            all_goals
              refine slimmed_got (got_num (by rw [hp.2]; rfl) hn rfl) rfl h (num_run hn ?_)
              simp only [Arms.eval, Total.int, Tm.evals, List.getD_cons_zero, List.getD_cons_succ, same]
          · cases h
      · cases h
    · cases h

theorem ofBits_get (bs : List Bool) (i : Nat) : (ofBits bs).testBit i = bs.getD i false := by
  induction bs generalizing i with
  | nil => simp [ofBits]
  | cons b bs ih =>
    simp only [ofBits, List.foldr_cons]
    change ((if b then 1 else 0) + 2 * ofBits bs).testBit i = (b :: bs).getD i false
    cases i with
    | zero => cases b <;> simp [Nat.testBit_zero]
    | succ k =>
      have : ((if b then 1 else 0) + 2 * ofBits bs) / 2 = ofBits bs := by
        cases b
        · simp only [Bool.false_eq_true, ite_false]; omega
        · simp only [ite_true]; omega
      rw [Nat.testBit_succ, this, ih k]; rfl

theorem bitsOf_get (n x i : Nat) : (bitsOf n x).getD i false = (decide (i < n) && x.testBit i) := by
  unfold bitsOf
  by_cases hi : i < n <;> simp [List.getD_eq_getElem?_getD, hi]

theorem rolled {n x k i : Nat} (hk : k < n) (hi : i < n) :
    (ofBits ((bitsOf n x).drop k ++ (bitsOf n x).take k)).testBit i = if i < n - k then x.testBit (i + k) else x.testBit (i - (n - k)) := by
  rw [ofBits_get]
  have hl : (bitsOf n x).length = n := by simp [bitsOf]
  have hd : ((bitsOf n x).drop k).length = n - k := by simp [hl]
  by_cases h : i < n - k
  · rw [ite_eq_left h, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), List.getElem?_drop, ← List.getD_eq_getElem?_getD, bitsOf_get]
    simp [show k + i < n by omega, Nat.add_comm]
  · rw [ite_eq_right h, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hd, List.getElem?_take_of_lt (by omega),
      ← List.getD_eq_getElem?_getD, bitsOf_get]
    simp [show i - (n - k) < n by omega]

theorem rolled_parts {n x k l : Nat} (hx : x < 2 ^ n) (h0 : 0 < k) (h1 : 0 < l) (h : k + l = n) :
    ofBits ((bitsOf n x).drop k ++ (bitsOf n x).take k) % 2 ^ n = (x / 2 ^ k ||| x * 2 ^ l % 2 ^ n) ∧
      (x / 2 ^ k ^^^ x * 2 ^ l % 2 ^ n) = (x / 2 ^ k ||| x * 2 ^ l % 2 ^ n) := by
  have hi (i : Nat) (hn : ¬ i < n) : x.testBit (k + i) = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))
  have hj (i : Nat) (hn : ¬ i < l) : x.testBit (k + i) = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))
  constructor
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_mod_two_pow, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftLeft_eq, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
    by_cases a : i < n
    · rw [rolled (by omega) a, show n - k = l by omega]
      by_cases b : i < l
      · simp [a, b, show ¬ l ≤ i by omega, Nat.add_comm]
      · simp [a, b, show l ≤ i by omega, hj i b]
    · simp [a, hi i a]
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_mod_two_pow, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftLeft_eq, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
    by_cases b : i < l
    · simp [show ¬ l ≤ i by omega]
    · simp [hj i b]

def parted (T : Types) (ty : Option Ty) (a b : Tm) : Option (Tm × Int × Int) :=
  match a, b with
  | .app (.arith .shr) u [] [.app (.cast .wrap) v [] [x], .int k], .app (.total .shlWrap) q [] [y, .int l] =>
    if u == ty && v == ty && q == ty && (x.same y || (Tm.app (.cast .wrap) ty [] [x]).same y) && T.plain (.arith .shr) ty [] && T.plain (.cast .wrap) ty [] && T.plain (.total .shlWrap) ty [] then some (x, k, l) else none
  | _, _ => none

def rollRun (T : Tables) (op : Op) (ty : Option Ty) (tys : List (Option Ty)) (as : List Tm) : Option Tm :=
  match op, num T.types ty, as with
  | .total o, some (false, w), [a, b] => if (o == .or || o == .xor) && T.types.plain (.total o) ty tys then
      match (parted T.types ty a b).or (parted T.types ty b a) with
      | some (x, k, l) => if 0 < k ∧ 0 < l ∧ k + l = w.bits then slimmed T.types (.total .rotr) ty [x, .int k] else none
      | none => none
    else none
  | _, _, _ => none

theorem parted_spec {ty : Option Ty} {a b x : Tm} {k l : Int} {w : IntW} (hn : num T.types ty = some (false, w)) (h : parted T.types ty a b = some (x, k, l))
    (h0 : 0 < k) (h1 : 0 < l) (hw : k + l = w.bits) :
    (a.eval F T φ).toInt = (((IT.mk false w.bits).rep (x.eval F T φ).toInt / 2 ^ k.toNat : Nat) : Int) ∧
      (IT.mk false w.bits).rep (b.eval F T φ).toInt = (IT.mk false w.bits).rep (x.eval F T φ).toInt * 2 ^ l.toNat % 2 ^ w.bits := by
  unfold parted at h
  split at h
  · split at h
    · rename_i u v x' k' q y l' hc
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hs⟩, p1⟩, p2⟩, p3⟩ := hc
      obtain ⟨t, rfl, ht⟩ := num_key hn
      have ak : (IT.mk false w.bits).amount k = some k.toNat := by unfold IT.amount; exact ite_eq_left ⟨by omega, by dsimp only; omega⟩
      have al : (IT.mk false w.bits).masked l = l.toNat := by unfold IT.masked; dsimp only; rw [Int.emod_eq_of_lt (by omega) (by omega)]
      constructor
      · rw [Tm.eval, got_plain p1 rfl, num_run (r := (IT.mk false w.bits).wrap (x.eval F T φ).toInt / 2 ^ k.toNat) hn (by
          simp only [Arms.eval, Arith.run, Tm.evals, List.getD_cons_zero, List.getD_cons_succ, Tm.eval, int_toInt, ak, got_plain p2 rfl, runScalar, Got.out,
            Option.getD_some, Cast.run, ht, Key.val, Key.it])]
        simp only [Got.out, int_toInt, IT.wrap, Bool.false_eq_true, false_and, ite_false]
        simp
      · rw [Tm.eval, got_plain p3 rfl, num_run (r := (IT.mk false w.bits).wrap ((y.eval F T φ).toInt * 2 ^ l.toNat)) hn (by
          simp only [Arms.eval, Total.int, Tm.evals, List.getD_cons_zero, List.getD_cons_succ, Tm.eval, int_toInt, al])]
        have hy : (IT.mk false w.bits).wrap ((y.eval F T φ).toInt * 2 ^ l.toNat) = (IT.mk false w.bits).wrap ((x.eval F T φ).toInt * 2 ^ l.toNat) := by
          rcases Bool.or_eq_true_iff.mp hs with hs | hs
          · rw [← Tm.same_eq hs]
          · rw [← Tm.same_eq hs]
            simp only [Tm.eval, got_plain p2 rfl, runScalar, Got.out, Tm.evals, List.getD_cons_zero, Option.getD_some, Cast.run, ht, Key.val, Key.it, int_toInt]
            apply wrap_congr
            simp only [IT.wrap, Bool.false_eq_true, false_and, ite_false]
            rw [rep_val, Int.mul_emod, Int.emod_emod_of_dvd _ (Int.dvd_refl _), ← Int.mul_emod]
        rw [hy]
        simp only [Got.out, int_toInt, IT.wrap, Bool.false_eq_true, false_and, ite_false]
        have e1 := rep_val (IT.mk false w.bits) ((x.eval F T φ).toInt * 2 ^ l.toNat)
        have e2 := rep_val (IT.mk false w.bits) (x.eval F T φ).toInt
        have e3 : (IT.mk false w.bits).rep ((IT.mk false w.bits).rep ((x.eval F T φ).toInt * 2 ^ l.toNat) : Int) = (IT.mk false w.bits).rep ((x.eval F T φ).toInt * 2 ^ l.toNat) :=
          rep_congr (by rw [e1]; exact Int.emod_emod_of_dvd _ (Int.dvd_refl _))
        rw [e3]
        apply Int.ofNat_inj.mp
        rw [e1, Int.natCast_emod, Int.natCast_mul, e2]
        dsimp only
        rw [Int.mul_emod ((x.eval F T φ).toInt % _), Int.emod_emod_of_dvd _ (Int.dvd_refl _), ← Int.mul_emod]
        simp
    · cases h
  · cases h

theorem rep_nat {n x : Nat} (h : x < 2 ^ n) : (IT.mk false n).rep (x : Int) = x := by
  unfold IT.rep; dsimp only
  rw [← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt h]

theorem roll_eval {w : IntW} {z p q : Int} {k l : Int} (h0 : 0 < k) (h1 : 0 < l) (hw : k + l = w.bits)
    (hp : p = (((IT.mk false w.bits).rep z / 2 ^ k.toNat : Nat) : Int)) (hq : (IT.mk false w.bits).rep q = (IT.mk false w.bits).rep z * 2 ^ l.toNat % 2 ^ w.bits)
    {o : Total} (ho : o = .or ∨ o = .xor) :
    Arms.eval ⟨false, w.bits⟩ (.total o) p q = Arms.eval ⟨false, w.bits⟩ (.total .rotr) z k ∧
      Arms.eval ⟨false, w.bits⟩ (.total o) q p = Arms.eval ⟨false, w.bits⟩ (.total .rotr) z k := by
  have hx := rep_lt (IT.mk false w.bits) z
  dsimp only at hx
  obtain ⟨r1, r2⟩ := rolled_parts (k := k.toNat) (l := l.toNat) hx (by omega) (by omega) (by omega)
  have mk : (IT.mk false w.bits).masked k = k.toNat := by unfold IT.masked; dsimp only; rw [Int.emod_eq_of_lt (by omega) (by omega)]
  have hp' : (IT.mk false w.bits).rep p = (IT.mk false w.bits).rep z / 2 ^ k.toNat := by
    rw [hp]; exact rep_nat (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx)
  have wr : ∀ n : Nat, (IT.mk false w.bits).wrap (n : Int) = ((n % 2 ^ w.bits : Nat) : Int) := by
    intro n; unfold IT.wrap IT.rep; simp only [Bool.false_eq_true, false_and, ite_false]; rw [← Int.natCast_emod, Int.toNat_natCast]
  have key : (IT.mk false w.bits).map (fun l => l.drop k.toNat ++ l.take k.toNat) z =
      (((IT.mk false w.bits).rep z / 2 ^ k.toNat ||| (IT.mk false w.bits).rep z * 2 ^ l.toNat % 2 ^ w.bits : Nat) : Int) := by
    unfold IT.map; rw [wr]; dsimp only; rw [r1]
  have lt : ((IT.mk false w.bits).rep z / 2 ^ k.toNat ||| (IT.mk false w.bits).rep z * 2 ^ l.toNat % 2 ^ w.bits) < 2 ^ w.bits := by
    rw [← r1]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  rcases ho with rfl | rfl <;> simp only [Arms.eval, Total.int, hp', hq, mk, key, wr, Option.some.injEq]
  · rw [show ∀ a b, Nat.lor a b = a ||| b from fun _ _ => rfl, show ∀ a b, Nat.lor a b = a ||| b from fun _ _ => rfl,
      Nat.or_comm ((IT.mk false w.bits).rep z * 2 ^ l.toNat % 2 ^ w.bits), Nat.mod_eq_of_lt lt]
    exact ⟨rfl, rfl⟩
  · rw [show ∀ a b, Nat.xor a b = a ^^^ b from fun _ _ => rfl, show ∀ a b, Nat.xor a b = a ^^^ b from fun _ _ => rfl,
      Nat.xor_comm ((IT.mk false w.bits).rep z * 2 ^ l.toNat % 2 ^ w.bits), r2, Nat.mod_eq_of_lt lt]
    exact ⟨rfl, rfl⟩

def rollRule : Rule where
  run := rollRun
  sound {F T φ op ty tys as t} ht h := by
    unfold rollRun at h
    split at h
    · rename_i o w a b hn
      split at h
      · rename_i hp
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hp
        split at h
        · rename_i x k l hh
          split at h
          · rename_i hk
            rw [Option.or_eq_some_iff] at hh
            have ev : Arms.eval ⟨false, w.bits⟩ (.total o) (a.eval F T φ).toInt (b.eval F T φ).toInt =
                Arms.eval ⟨false, w.bits⟩ (.total .rotr) (x.eval F T φ).toInt k := by
              rcases hh with hh | ⟨_, hh⟩
              · obtain ⟨e1, e2⟩ := parted_spec (F := F) (φ := φ) hn hh hk.1 hk.2.1 hk.2.2
                exact (roll_eval hk.1 hk.2.1 hk.2.2 e1 e2 hp.1).1
              · obtain ⟨e1, e2⟩ := parted_spec (F := F) (φ := φ) hn hh hk.1 hk.2.1 hk.2.2
                exact (roll_eval hk.1 hk.2.1 hk.2.2 e1 e2 hp.1).2
            refine slimmed_got (got_num (r := (IT.mk false w.bits).map (fun l => l.drop ((IT.mk false w.bits).masked k) ++ l.take ((IT.mk false w.bits).masked k)) (x.eval F T φ).toInt)
              (by rw [hp.2]; rfl) hn ev) rfl h (num_run hn rfl)
          · cases h
        · cases h
      · cases h
    · cases h

def fixedRun (T : Tables) (op : Op) (ty : Option Ty) (tys : List (Option Ty)) (as : List Tm) : Option Tm :=
  match op, num T.types ty, as with
  | .arith .shl, some (_, w), [x, .int k] => if T.types.plain (.arith .shl) ty tys && decide (0 ≤ k) && decide (k < w.bits) then
      slimmed T.types (.total .shlWrap) ty [if (T.types.plain (.cast .wrap) ty [] && num T.types (tys.getD 0 none) == num T.types ty) && !isWrap ty x then .app (.cast .wrap) ty [] [x] else x, .int k] else none
  | .total .shrWrap, some (false, w), [x, .int k] =>
    if T.types.plain (.total .shrWrap) ty tys && T.types.plain (.cast .wrap) ty [] && num T.types (tys.getD 0 none) == some (false, w) && decide (0 ≤ k) && decide (k < w.bits)
    then slimmed T.types (.arith .shr) ty [if isWrap ty x then x else .app (.cast .wrap) ty [] [x], .int k] else none
  | _, _, _ => none

def fixedRule : Rule where
  run := fixedRun
  sound {F T φ op ty tys as t} ht h := by
    unfold fixedRun at h
    split at h
    · rename_i s w x k hn
      split at h
      · rename_i hp
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
        have am : (IT.mk s w.bits).amount k = some k.toNat := by unfold IT.amount; exact ite_eq_left ⟨hp.1.2, by dsimp only; omega⟩
        have ma : (IT.mk s w.bits).masked k = k.toNat := by unfold IT.masked; dsimp only; rw [Int.emod_eq_of_lt hp.1.2 hp.2]
        have hx : ((if (T.types.plain (.cast .wrap) ty [] && num T.types (tys.getD 0 none) == num T.types ty) && !isWrap ty x then .app (.cast .wrap) ty [] [x] else x : Tm).eval F T φ).toInt =
            (x.eval F T φ).toInt := by
          split
          · rename_i hq
            simp only [Bool.and_eq_true, beq_iff_eq] at hq
            obtain ⟨z, hz, hf⟩ := typed_int ht (k := 0) (hq.1.2.trans hn) (v := x.eval F T φ) rfl
            obtain ⟨u, rfl, hu⟩ := num_key hn
            simp only [Tm.eval, got_plain hq.1.1 rfl, runScalar, Got.out, Tm.evals, List.getD_cons_zero, Option.getD_some, Cast.run, hu, Key.val, Key.it, hz, int_toInt]
            exact wrap_same hf
          · rfl
        refine slimmed_got (got_num (r := (IT.mk s w.bits).wrap ((x.eval F T φ).toInt * 2 ^ k.toNat)) (by rw [hp.1.1]; rfl) hn ?_) rfl h (num_run hn ?_)
        · simp only [Arms.eval, Arith.run, Tm.eval, int_toInt, am]
        · simp only [Arms.eval, Total.int, Tm.evals, List.getD_cons_zero, List.getD_cons_succ, hx, Tm.eval, int_toInt, ma]
      · cases h
    · rename_i w x k hn
      split at h
      · rename_i hp
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
        obtain ⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩ := hp
        have am : (IT.mk false w.bits).amount k = some k.toNat := by unfold IT.amount; exact ite_eq_left ⟨p4, by dsimp only; omega⟩
        have ma : (IT.mk false w.bits).masked k = k.toNat := by unfold IT.masked; dsimp only; rw [Int.emod_eq_of_lt p4 p5]
        obtain ⟨z, hz, hf⟩ := typed_int ht (k := 0) p3 (v := x.eval F T φ) rfl
        obtain ⟨u, rfl, hu⟩ := num_key hn
        have hx : ((if isWrap (some u) x then x else .app (.cast .wrap) (some u) [] [x] : Tm).eval F T φ).toInt = (x.eval F T φ).toInt := by
          split
          · rfl
          · simp only [Tm.eval, got_plain p2 rfl, runScalar, Got.out, Tm.evals, List.getD_cons_zero, Option.getD_some, Cast.run, hu, Key.val, Key.it, hz, int_toInt]
            exact wrap_same hf
        refine slimmed_got (got_num (r := (x.eval F T φ).toInt / 2 ^ k.toNat) (by rw [p1]; rfl) hn ?_) rfl h (num_run hn ?_)
        · simp only [Arms.eval, Total.int, Tm.eval, int_toInt, ma]
        · simp only [Arms.eval, Arith.run, Tm.evals, List.getD_cons_zero, List.getD_cons_succ, hx, Tm.eval, int_toInt, am]
      · cases h
    · cases h

def lifted (T : Types) (ty : Option Ty) (w : IntW) (D : Nat) : Tm → Bool
  | .app (.total .shlWrap) u [] [_, .int l] => u == ty && T.plain (.total .shlWrap) ty [] && decide (0 ≤ l) && decide (l < w.bits) && decide (D < 2 ^ l.toNat)
  | _ => false

def joins : Total → Bool | .or | .xor => true | _ => false

def cut (T : Types) (ty : Option Ty) (w : IntW) (D : Nat) : Nat → Tm → Tm
  | n + 1, .app op u tys as => match op, as with
    | .total o, [a, b] =>
      if joins o && u == ty && tys.isEmpty && T.plain (.total o) ty [] then
        if lifted T ty w D a then cut T ty w D n b else if lifted T ty w D b then cut T ty w D n a else .app (.total o) ty [] [cut T ty w D n a, cut T ty w D n b]
      else .app op u tys as
    | _, _ => .app op u tys as
  | _, t => t

theorem rep_wrap (s : Bool) (w : IntW) (z : Int) : (IT.mk s w.bits).rep ((IT.mk s w.bits).wrap z) = (IT.mk s w.bits).rep z := by
  unfold IT.wrap IT.rep
  cases s <;> cases w <;> simp [IntW.bits] <;> first | omega | (split <;> omega)

theorem rep_small {s : Bool} {w : IntW} {n : Nat} (h : n < 2 ^ w.bits) : (IT.mk s w.bits).rep (n : Int) = n := by
  unfold IT.rep
  rw [← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt h]

theorem lifted_spec {ty : Option Ty} {s : Bool} {w : IntW} {D : Nat} (hn : num T.types ty = some (s, w)) {a : Tm} (h : lifted T.types ty w D a = true) :
    (IT.mk s w.bits).rep (a.eval F T φ).toInt &&& D = 0 := by
  unfold lifted at h
  split at h
  · rename_i u x l
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨rfl, hp⟩, h0⟩, h1⟩, hd⟩ := h
    have ml : (IT.mk s w.bits).masked l = l.toNat := by unfold IT.masked; dsimp only; rw [Int.emod_eq_of_lt h0 h1]
    rw [Tm.eval, got_plain hp rfl, num_run (r := (IT.mk s w.bits).wrap ((x.eval F T φ).toInt * 2 ^ l.toNat)) hn (by
      simp only [Arms.eval, Total.int, Tm.evals, List.getD_cons_zero, List.getD_cons_succ, Tm.eval, int_toInt, ml])]
    simp only [Got.out, int_toInt]
    rw [rep_wrap]
    have key : ∃ q, (IT.mk s w.bits).rep ((x.eval F T φ).toInt * 2 ^ l.toNat) = 2 ^ l.toNat * q := by
      refine ⟨(IT.mk s w.bits).rep ((x.eval F T φ).toInt * 2 ^ l.toNat) / 2 ^ l.toNat, (Nat.mul_div_cancel' ?_).symm⟩
      apply Int.ofNat_dvd.mp
      rw [rep_val]
      rw [Int.emod_def]
      refine Int.dvd_sub ?_ (Int.dvd_trans (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 2 (show l.toNat ≤ w.bits by omega))) (Int.dvd_mul_right _ _))
      rw [Int.natCast_pow]; exact Int.dvd_mul_left _ _
    obtain ⟨q, hq⟩ := key
    rw [hq]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.zero_testBit]
    by_cases c : l.toNat ≤ i
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hd (Nat.pow_le_pow_right (by omega) c)), Bool.and_false]
    · simp [c]
  · cases h

theorem cut_spec {ty : Option Ty} {s : Bool} {w : IntW} {D : Nat} (hn : num T.types ty = some (s, w)) : ∀ (n : Nat) (t : Tm),
    (IT.mk s w.bits).rep ((cut T.types ty w D n t).eval F T φ).toInt &&& D = (IT.mk s w.bits).rep (t.eval F T φ).toInt &&& D
  | 0, t => by unfold cut; rfl
  | n + 1, t => by
    unfold cut
    split
    · rename_i m op u tys as e
      cases e
      split
      · rename_i o a b
        split
        · rename_i hp
          simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hp
          obtain ⟨⟨⟨ho, rfl⟩, rfl⟩, hp⟩ := hp
          have ia := cut_spec (D := D) hn n a
          have ib := cut_spec (D := D) hn n b
          have one : ∀ x y : Tm, ∃ f : Nat → Nat → Nat, (IT.mk s w.bits).rep ((Tm.app (.total o) u [] [x, y]).eval F T φ).toInt =
              f ((IT.mk s w.bits).rep (x.eval F T φ).toInt) ((IT.mk s w.bits).rep (y.eval F T φ).toInt) ∧
              ((o = .or ∧ f = fun p q => p ||| q) ∨ (o = .xor ∧ f = fun p q => p ^^^ q)) := by
            intro x y
            have lx := rep_lt (IT.mk s w.bits) (x.eval F T φ).toInt
            have ly := rep_lt (IT.mk s w.bits) (y.eval F T φ).toInt
            unfold joins at ho
            split at ho
            · refine ⟨fun p q => p ||| q, ?_, .inl ⟨rfl, rfl⟩⟩
              rw [Tm.eval, got_plain hp rfl, num_run (r := (IT.mk s w.bits).wrap (Nat.lor ((IT.mk s w.bits).rep (x.eval F T φ).toInt) ((IT.mk s w.bits).rep (y.eval F T φ).toInt))) hn rfl]
              simp only [Got.out, int_toInt]
              rw [rep_wrap]; exact rep_small (Nat.or_lt_two_pow lx ly)
            · refine ⟨fun p q => p ^^^ q, ?_, .inr ⟨rfl, rfl⟩⟩
              rw [Tm.eval, got_plain hp rfl, num_run (r := (IT.mk s w.bits).wrap (Nat.xor ((IT.mk s w.bits).rep (x.eval F T φ).toInt) ((IT.mk s w.bits).rep (y.eval F T φ).toInt))) hn rfl]
              simp only [Got.out, int_toInt]
              rw [rep_wrap]; exact rep_small (Nat.xor_lt_two_pow lx ly)
            · cases ho
          have spread : ∀ {f : Nat → Nat → Nat}, ((o = .or ∧ f = fun p q => p ||| q) ∨ (o = .xor ∧ f = fun p q => p ^^^ q)) → ∀ p q : Nat, f p q &&& D = f (p &&& D) (q &&& D) := by
            intro f hf p q
            rcases hf with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> dsimp only <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
              simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor] <;> cases p.testBit i <;> cases q.testBit i <;> cases D.testBit i <;> rfl
          have zero : ∀ {f : Nat → Nat → Nat}, ((o = .or ∧ f = fun p q => p ||| q) ∨ (o = .xor ∧ f = fun p q => p ^^^ q)) → ∀ p : Nat, f 0 p = p ∧ f p 0 = p := by
            intro f hf p
            rcases hf with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
          split
          · rename_i hl
            obtain ⟨f, e, hf⟩ := one a b
            rw [ib, e, spread hf, lifted_spec hn hl, (zero hf _).1]
          · split
            · rename_i hl
              obtain ⟨f, e, hf⟩ := one a b
              rw [ia, e, spread hf, lifted_spec hn hl, (zero hf _).2]
            · obtain ⟨f, e, hf⟩ := one a b
              obtain ⟨g, k, hg⟩ := one (cut T.types u w D n a) (cut T.types u w D n b)
              have : f = g := by
                rcases hf with ⟨r, rfl⟩ | ⟨r, rfl⟩ <;> rcases hg with ⟨q, rfl⟩ | ⟨q, rfl⟩ <;> first | rfl | (rw [r] at q; cases q)
              subst this
              rw [e, k, spread hf, spread hf, ia, ib]
        · rfl
      · rfl
    · rfl

def cutRun (T : Tables) (op : Op) (ty : Option Ty) (tys : List (Option Ty)) (as : List Tm) : Option Tm :=
  match op, num T.types ty, as with
  | .total .and, some (s, w), [x, .int k] =>
    if T.types.plain (.total .and) ty tys && !(cut T.types ty w ((IT.mk s w.bits).rep k) 4 x).same x then
      slimmed T.types (.total .and) ty [cut T.types ty w ((IT.mk s w.bits).rep k) 4 x, .int k] else none
  | _, _, _ => none

def cutRule : Rule where
  run := cutRun
  sound {F T φ op ty tys as t} ht h := by
    unfold cutRun at h
    split at h
    · rename_i s w x k hn
      split at h
      · rename_i hp
        rw [Bool.and_eq_true] at hp
        refine slimmed_got (got_num (by rw [hp.1]; rfl) hn rfl) rfl h (num_run hn ?_)
        simp only [Arms.eval, Total.int, Tm.evals, List.getD_cons_zero, List.getD_cons_succ, Tm.eval, int_toInt, Option.some.injEq]
        have := cut_spec (F := F) (φ := φ) (D := (IT.mk s w.bits).rep k) hn 4 x
        rw [show ∀ a b, Nat.land a b = a &&& b from fun _ _ => rfl, show ∀ a b, Nat.land a b = a &&& b from fun _ _ => rfl, this]
      · cases h
    · cases h

theorem shifted {ty : Option Ty} {x : Tm} {j : Int} {w : IntW} (hn : num T.types ty = some (false, w)) (p1 : T.types.plain (.arith .shr) ty [] = true)
    (p2 : T.types.plain (.cast .wrap) ty [] = true) (h0 : 0 ≤ j) (h1 : j < w.bits) :
    (Tm.app (.arith .shr) ty [] [.app (.cast .wrap) ty [] [x], .int j]).eval F T φ = .int (((IT.mk false w.bits).rep (x.eval F T φ).toInt / 2 ^ j.toNat : Nat) : Int) := by
  obtain ⟨t, rfl, ht⟩ := num_key hn
  have ak : (IT.mk false w.bits).amount j = some j.toNat := by unfold IT.amount; exact ite_eq_left ⟨h0, by dsimp only; omega⟩
  rw [Tm.eval, got_plain p1 rfl, num_run (r := (IT.mk false w.bits).wrap (x.eval F T φ).toInt / 2 ^ j.toNat) hn (by
    simp only [Arms.eval, Arith.run, Tm.evals, List.getD_cons_zero, List.getD_cons_succ, Tm.eval, int_toInt, ak, got_plain p2 rfl, runScalar, Got.out,
      Option.getD_some, Cast.run, ht, Key.val, Key.it])]
  simp only [Got.out, IT.wrap, Bool.false_eq_true, false_and, ite_false]
  simp

def wholeRun (T : Tables) (op : Op) (ty : Option Ty) (tys : List (Option Ty)) (as : List Tm) : Option Tm :=
  match op, num T.types ty, as with
  | .total .and, some (false, w), [.app (.arith .shr) u [] [.app (.cast .wrap) v [] [x], .int j], .int k] =>
    if u == ty && v == ty && T.types.plain (.total .and) ty tys && T.types.plain (.arith .shr) ty [] && T.types.plain (.cast .wrap) ty [] && decide (0 ≤ j) &&
        decide (j < w.bits) && (IT.mk false w.bits).rep k % 2 ^ (w.bits - j.toNat) == 2 ^ (w.bits - j.toNat) - 1
    then some (.app (.arith .shr) ty [] [.app (.cast .wrap) ty [] [x], .int j]) else none
  | _, _, _ => none

def wholeRule : Rule where
  run := wholeRun
  sound {F T φ op ty tys as t} ht h := by
    unfold wholeRun at h
    split at h
    · rename_i w u v x j k hn
      split at h
      · rename_i hp
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
        obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, p0⟩, p1⟩, p2⟩, h0⟩, h1⟩, hk⟩ := hp
        have e := shifted (F := F) (φ := φ) (x := x) hn p1 p2 h0 h1
        have lt : (IT.mk false w.bits).rep (x.eval F T φ).toInt / 2 ^ j.toNat < 2 ^ (w.bits - j.toNat) := by
          apply Nat.div_lt_of_lt_mul
          rw [← Nat.pow_add, show j.toNat + (w.bits - j.toNat) = w.bits by omega]
          exact rep_lt (IT.mk false w.bits) _
        have small := Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) (Nat.sub_le w.bits j.toNat))
        rw [e]
        refine got_num (by rw [p0]; rfl) hn ?_
        rw [e]
        simp only [Arms.eval, Total.int, int_toInt, Tm.eval, Option.some.injEq]
        rw [rep_small small, show ∀ a b, Nat.land a b = a &&& b from fun _ _ => rfl, ← Nat.mod_eq_of_lt lt]
        rw [show ∀ n a b : Nat, a % 2 ^ n &&& b = a &&& b % 2 ^ n from fun n a b => by
          apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_mod_two_pow]; cases decide (i < n) <;> simp]
        rw [hk, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt lt]
        unfold IT.wrap; simp only [Bool.false_eq_true, false_and, ite_false]
        rw [rep_small small]
      · cases h
    · cases h

def rim (T : Types) : Nat → Tm → Option Arms.Bound.Rim
  | _, .int z => some (z, z)
  | n + 1, t => Arms.Bound.shape T (rim T n) t
  | _, _ => none

theorem rim_spec : ∀ (n : Nat) (t : Tm), Arms.Bound.Told (rim T.types n t) (t.eval F T φ).toInt
  | n, .int z => by cases n <;> exact Arms.Bound.told_some ⟨Int.le_refl _, Int.le_refl _⟩
  | 0, .name _ | 0, .bool _ | 0, .word _ | 0, .cst _ | 0, .app .. | 0, .elem .. | 0, .off .. => Arms.Bound.told_none
  | n + 1, .name _ | n + 1, .bool _ | n + 1, .word _ | n + 1, .cst _ | n + 1, .app .. | n + 1, .elem .. | n + 1, .off .. =>
    fun r h => Arms.Bound.shape_spec (F := F) (φ := φ) (rim_spec n) _ r h

def numeric (T : Types) : Tm → Bool
  | .app (.cast c) u tys [_] => Arms.Bound.wraps c && T.plain (.cast c) u tys && (num T u).isSome
  | .app (.arith o) u tys [_, _] => T.plain (.arith o) u tys && (num T u).isSome
  | _ => false

theorem numeric_spec {t : Tm} (h : numeric T.types t = true) : t.eval F T φ = .int (t.eval F T φ).toInt := by
  unfold numeric at h
  split at h
  · rename_i c u tys a
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
    obtain ⟨⟨h1, h2⟩, ⟨s, w⟩, hn⟩ := h
    obtain ⟨v, rfl, hv⟩ := num_key hn
    rw [Tm.eval, got_plain h2 rfl]
    cases c <;> simp only [Arms.Bound.wraps, Bool.false_eq_true] at h1 <;>
      simp only [runScalar, Got.out, Tm.evals, List.getD_cons_zero, Option.getD_some, Cast.run, hv, Key.isInt, ite_true, Key.val, Key.it, int_toInt]
  · rename_i o u tys a b
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
    obtain ⟨h2, ⟨s, w⟩, hn⟩ := h
    obtain ⟨v, rfl, hv⟩ := num_key hn
    rw [Tm.eval, got_plain h2 rfl]
    simp only [runScalar, Option.getD_some, hv, Key.it, Tm.evals, List.getD_cons_zero, List.getD_cons_succ]
    cases o.run ⟨s, w.bits⟩ (a.eval F T φ).toInt (b.eval F T φ).toInt <;> rfl
  · cases h

def maskRun (T : Tables) (op : Op) (ty : Option Ty) (tys : List (Option Ty)) (as : List Tm) : Option Tm :=
  match op, num T.types ty, as with
  | .total .and, some (s, w), [x, .int k] => match rim T.types 4 x with
    | some r =>
      let n := Nat.log2 r.2.toNat + 1
      if T.types.plain (.total .and) ty tys && numeric T.types x && decide (0 ≤ r.1) && decide (r.2 < 2 ^ n) && (IT.mk s w.bits).fits r.2 && decide (n ≤ w.bits) &&
          (IT.mk s w.bits).rep k % 2 ^ n == 2 ^ n - 1 then some x else none
    | none => none
  | _, _, _ => none

def maskRule : Rule where
  run := maskRun
  sound {F T φ op ty tys as t} ht h := by
    unfold maskRun at h
    split at h
    · rename_i s w x k hn
      split at h
      · rename_i r hr
        dsimp only at h
        split at h
        · rename_i hp
          cases h
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
          obtain ⟨⟨⟨⟨⟨⟨p0, p1⟩, p2⟩, p3⟩, p4⟩, p5⟩, p6⟩ := hp
          obtain ⟨r1, r2⟩ := rim_spec (F := F) (φ := φ) 4 _ r hr
          rw [numeric_spec p1]
          refine got_num (by rw [p0]; rfl) hn ?_
          generalize hz : (Tm.eval F T φ _).toInt = z at r1 r2 ⊢
          have z0 : 0 ≤ z := Int.le_trans p2 r1
          obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le z0
          generalize Nat.log2 r.2.toNat + 1 = n at p3 p5 p6
          have small : m < 2 ^ n := by
            have : (m : Int) < 2 ^ n := Int.lt_of_le_of_lt r2 p3
            exact_mod_cast this
          have fit : (IT.mk s w.bits).fits (m : Int) = true := by
            unfold IT.fits IT.lo IT.hi at p4 ⊢
            simp only [Bool.and_eq_true, decide_eq_true_eq] at p4 ⊢
            cases s <;> simp only [Bool.false_eq_true, ite_true, ite_false] at p4 ⊢ <;> omega
          simp only [Arms.eval, Total.int, int_toInt, Tm.eval, Option.some.injEq]
          rw [rep_small (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) p5)), show ∀ a b, Nat.land a b = a &&& b from fun _ _ => rfl]
          have e : m &&& (IT.mk s w.bits).rep k = m := by
            rw [← Nat.mod_eq_of_lt small]
            rw [show ∀ n a b : Nat, a % 2 ^ n &&& b = a &&& b % 2 ^ n from fun n a b => by
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_mod_two_pow]; cases decide (i < n) <;> simp]
            rw [p6, Nat.and_two_pow_sub_one_eq_mod]
          rw [e]
          exact wrap_same fit
        · cases h
      · cases h
    · cases h

end Ir.Scalar
