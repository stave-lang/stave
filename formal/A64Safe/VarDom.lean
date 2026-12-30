import A64Safe.UbNext

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Var

open A64 A64Run

structure Env where
  s0 : State
  J : Int
  K : Int

def spOf (s0 : State) : Int := (s0.sp.toNat : Int)

def countOf (s0 : State) : Nat := (gpr s0 0).toNat % 4294967296

def Env.S (E : Env) : Int := spOf E.s0

def Env.n (E : Env) : Int := (countOf E.s0 : Int)

def Env.val (E : Env) (a b c z : Int) : Int := a * E.J + b * E.K + c * E.S + z

structure Env.Ok (E : Env) (D : Nat) (t : Int) : Prop where
  j : 0 ≤ E.J
  k : 0 ≤ E.K
  n : E.J + E.K + t = E.n
  al : E.S % 16 = 0
  room : (D : Int) ≤ E.S
  top : E.S + 8 * (E.n - 7) ≤ 18446744073709551616

inductive V where
  | junk
  | old (r : Nat)
  | lin (d : Bool) (a b c z : Int)
  deriving DecidableEq, Repr, Inhabited

def V.Has (E : Env) : V → BitVec 64 → Prop
  | .junk, _ => True
  | .old r, v => v = gpr E.s0 r
  | .lin false a b c z, v => (18446744073709551616 : Int) ∣ E.val a b c z - v.toNat
  | .lin true a b c z, v => (4294967296 : Int) ∣ E.val a b c z - v.toNat

theorem n_lt (E : Env) : 0 ≤ E.n ∧ E.n < 4294967296 := by
  unfold Env.n countOf
  omega

theorem s_lt (E : Env) : 0 ≤ E.S ∧ E.S < 18446744073709551616 := by
  unfold Env.S spOf
  have := E.s0.sp.isLt
  omega

theorem val_add (E : Env) (a b c z a' b' c' z' : Int) : E.val (a + a') (b + b') (c + c') (z + z') = E.val a b c z + E.val a' b' c' z' := by
  unfold Env.val
  rw [Int.add_mul, Int.add_mul, Int.add_mul]
  omega

theorem val_sub (E : Env) (a b c z a' b' c' z' : Int) : E.val (a - a') (b - b') (c - c') (z - z') = E.val a b c z - E.val a' b' c' z' := by
  unfold Env.val
  rw [Int.sub_mul, Int.sub_mul, Int.sub_mul]
  omega

theorem low_dvd {E : Env} {d : Bool} {a b c z : Int} {v : BitVec 64} (h : (V.lin d a b c z).Has E v) : (4294967296 : Int) ∣ E.val a b c z - v.toNat := by
  cases d with
  | false =>
    have h : (18446744073709551616 : Int) ∣ E.val a b c z - v.toNat := h
    omega
  | true => exact h

def num (v : BitVec 64) : V := .lin false 0 0 0 v.toInt

theorem val_num (E : Env) (z : Int) : E.val 0 0 0 z = z := by
  unfold Env.val
  omega

theorem lit_has {E : Env} {z : Int} {v : BitVec 64} (h : (18446744073709551616 : Int) ∣ z - v.toNat) : (V.lin false 0 0 0 z).Has E v := by
  show (18446744073709551616 : Int) ∣ E.val 0 0 0 z - v.toNat
  rw [val_num]
  exact h

theorem num_has (E : Env) (v : BitVec 64) : (num v).Has E v := by
  apply lit_has
  have := BitVec.toInt_eq_toNat_cond v
  split at this <;> omega

def V.known : V → Option (BitVec 64)
  | .lin false a b c z => if a = 0 ∧ b = 0 ∧ c = 0 then some (BitVec.ofInt 64 z) else none
  | _ => none

theorem known_ok {E : Env} {x : V} {u v : BitVec 64} (h : x.known = some u) (hx : x.Has E v) : v = u := by
  unfold V.known at h
  split at h
  · next a b c z =>
    split at h
    · next e =>
      obtain ⟨rfl, rfl, rfl⟩ := e
      cases h
      have hx : (18446744073709551616 : Int) ∣ E.val 0 0 0 z - v.toNat := hx
      rw [val_num] at hx
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofInt]
      have := v.isLt
      omega
    · cases h
  · cases h

def small (t a b c z : Int) : Bool := decide (c = 0 ∧ 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧ 0 ≤ z ∧ z ≤ t)

theorem small_ok {E : Env} {D : Nat} {t a b c z : Int} (hE : E.Ok D t) (h : small t a b c z = true) : 0 ≤ E.val a b c z ∧ E.val a b c z < 4294967296 := by
  obtain ⟨rfl, h1, h2, h3, h4, h5, h6⟩ := of_decide_eq_true h
  have hj := hE.j
  have hk := hE.k
  have hn := hE.n
  have := n_lt E
  have ha : a = 0 ∨ a = 1 := by omega
  have hb : b = 0 ∨ b = 1 := by omega
  unfold Env.val
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega

def w32 (t a b c z : Int) : V :=
  if a = 0 ∧ b = 0 ∧ c = 0 then .lin false 0 0 0 (z % 4294967296)
  else if small t a b c z then .lin false a b c z
  else .junk

theorem w32_ok {E : Env} {D : Nat} {t a b c z : Int} (hE : E.Ok D t) {v : BitVec 64} (hv : v.toNat < 4294967296)
    (h : (4294967296 : Int) ∣ E.val a b c z - v.toNat) : (w32 t a b c z).Has E v := by
  unfold w32
  split
  · next e =>
    obtain ⟨rfl, rfl, rfl⟩ := e
    rw [val_num] at h
    apply lit_has
    omega
  · split
    · next hs =>
      have := small_ok hE hs
      show (18446744073709551616 : Int) ∣ E.val a b c z - v.toNat
      omega
    · trivial

def V.low (t : Int) : V → V
  | .lin _ a b c z => w32 t a b c z
  | _ => .junk

theorem low_ok {E : Env} {D : Nat} {t : Int} (hE : E.Ok D t) {x : V} {v : BitVec 64} (h : x.Has E v) : (x.low t).Has E (zx .w (of64 .w v)) := by
  cases x with
  | junk => trivial
  | old r => trivial
  | lin d a b c z =>
    have h1 := low_dvd h
    have h2 := Ub.low32 v
    refine w32_ok hE ?_ ?_
    · omega
    · rw [h2]
      omega

def V.at (t : Int) (w : Width) (x : V) : V := match w with | .x => x | .w => x.low t

theorem at_ok {E : Env} {D : Nat} {t : Int} (hE : E.Ok D t) {x : V} {v : BitVec 64} (h : x.Has E v) (w : Width) : (x.at t w).Has E (zx w (of64 w v)) := by
  cases w with
  | x => exact h
  | w => exact low_ok hE h

def V.add (t : Int) (w : Width) : V → V → V
  | .lin d a b c z, .lin d' a' b' c' z' => match w with
    | .w => w32 t (a + a') (b + b') (c + c') (z + z')
    | .x => if d = false ∧ d' = false then .lin false (a + a') (b + b') (c + c') (z + z') else .junk
  | _, _ => .junk

def V.sub (t : Int) (w : Width) : V → V → V
  | .lin d a b c z, .lin d' a' b' c' z' => match w with
    | .w => w32 t (a - a') (b - b') (c - c') (z - z')
    | .x => if d = false ∧ d' = false then .lin false (a - a') (b - b') (c - c') (z - z') else .junk
  | _, _ => .junk

theorem sum_w (u v : BitVec 64) : (zx .w (of64 .w u + of64 .w v)).toNat = (u.toNat + v.toNat) % 4294967296 := by
  rw [zx_toNat, BitVec.toNat_add]
  show ((u.setWidth 32).toNat + (v.setWidth 32).toNat) % 4294967296 = _
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  omega

theorem diff_w (u v : BitVec 64) : ((zx .w (of64 .w u - of64 .w v)).toNat : Int) = ((u.toNat : Int) - v.toNat) % 4294967296 := by
  rw [zx_toNat, BitVec.toNat_sub]
  show (((4294967296 - (v.setWidth 32).toNat + (u.setWidth 32).toNat) % 4294967296 : Nat) : Int) = _
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  omega

theorem add_ok {E : Env} {D : Nat} {t : Int} (hE : E.Ok D t) {x y : V} {u v : BitVec 64} (hx : x.Has E u) (hy : y.Has E v) (w : Width) :
    (x.add t w y).Has E (zx w (of64 w u + of64 w v)) := by
  cases x <;> cases y <;> try trivial
  next d a b c z d' a' b' c' z' =>
  cases w with
  | w =>
    have h1 := low_dvd hx
    have h2 := low_dvd hy
    have h3 := sum_w u v
    refine w32_ok hE ?_ ?_
    · omega
    · rw [h3, val_add]
      omega
  | x =>
    show V.Has E (if d = false ∧ d' = false then .lin false (a + a') (b + b') (c + c') (z + z') else .junk) (u + v)
    split
    · next e =>
      obtain ⟨rfl, rfl⟩ := e
      have h1 : (18446744073709551616 : Int) ∣ E.val a b c z - u.toNat := hx
      have h2 : (18446744073709551616 : Int) ∣ E.val a' b' c' z' - v.toNat := hy
      show (18446744073709551616 : Int) ∣ E.val _ _ _ _ - (u + v).toNat
      rw [val_add, BitVec.toNat_add]
      omega
    · trivial

theorem sub_ok {E : Env} {D : Nat} {t : Int} (hE : E.Ok D t) {x y : V} {u v : BitVec 64} (hx : x.Has E u) (hy : y.Has E v) (w : Width) :
    (x.sub t w y).Has E (zx w (of64 w u - of64 w v)) := by
  cases x <;> cases y <;> try trivial
  next d a b c z d' a' b' c' z' =>
  cases w with
  | w =>
    have h1 := low_dvd hx
    have h2 := low_dvd hy
    have h3 := diff_w u v
    refine w32_ok hE ?_ ?_
    · omega
    · rw [h3, val_sub]
      omega
  | x =>
    show V.Has E (if d = false ∧ d' = false then .lin false (a - a') (b - b') (c - c') (z - z') else .junk) (u - v)
    split
    · next e =>
      obtain ⟨rfl, rfl⟩ := e
      have h1 : (18446744073709551616 : Int) ∣ E.val a b c z - u.toNat := hx
      have h2 : (18446744073709551616 : Int) ∣ E.val a' b' c' z' - v.toNat := hy
      show (18446744073709551616 : Int) ∣ E.val _ _ _ _ - (u - v).toNat
      rw [val_sub, BitVec.toNat_sub]
      have := v.isLt
      omega
    · trivial

def V.down8 : V → V
  | .lin false a b c z => if a % 8 = 0 ∧ b % 8 = 0 then .lin false a b c (z - z % 8) else .junk
  | _ => .junk

theorem mask8 (v : BitVec 64) : (v &&& 0xfffffffffffffff8#64).toNat = v.toNat - v.toNat % 8 := by
  have e : v &&& 0xfffffffffffffff8#64 = (v >>> 3) <<< 3 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have k : ∀ j : Fin 64, (0xfffffffffffffff8#64).getLsbD j.val = decide (3 ≤ j.val) := by decide
    rw [BitVec.getLsbD_and, k ⟨i, hi⟩, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases h : i < 3
    · simp [h, show ¬ 3 ≤ i by omega]
    · simp [h, hi, show 3 ≤ i by omega, show 3 + (i - 3) = i by omega]
  rw [e, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have := v.isLt
  omega

theorem mul_mod8 {a : Int} (h : a % 8 = 0) (x : Int) : a * x % 8 = 0 := by
  obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero h
  rw [Int.mul_assoc]
  exact Int.mul_emod_right _ _

theorem down8_ok {E : Env} {D : Nat} {t : Int} (hE : E.Ok D t) {x : V} {v : BitVec 64} (h : x.Has E v) : x.down8.Has E (v &&& 0xfffffffffffffff8#64) := by
  unfold V.down8
  split
  · next a b c z =>
    split
    · next e =>
      have h : (18446744073709551616 : Int) ∣ E.val a b c z - v.toNat := h
      show (18446744073709551616 : Int) ∣ E.val a b c (z - z % 8) - (v &&& 0xfffffffffffffff8#64).toNat
      have h1 := mul_mod8 e.1 E.J
      have h2 := mul_mod8 e.2 E.K
      have h3 : E.S * c % 8 = 0 := mul_mod8 (by have := hE.al; omega) c
      rw [Int.mul_comm] at h3
      rw [mask8]
      unfold Env.val at h ⊢
      have := v.isLt
      omega
    · trivial
  · trivial

inductive Kc where
  | same | zero | succ
  deriving DecidableEq, Repr

def Kc.Is (E : Env) : Kc → Prop
  | .same => True
  | .zero => E.K = 0
  | .succ => 1 ≤ E.K

def Kc.t (t : Int) : Kc → Int
  | .succ => t + 1
  | _ => t

def Env.by (E : Env) : Kc → Env
  | .succ => { E with K := E.K - 1 }
  | _ => E

def V.kc (k : Kc) : V → V
  | .lin d a b c z => match k with
    | .same => .lin d a b c z
    | .zero => .lin d a 0 c z
    | .succ => .lin d a b c (z + b)
  | v => v

theorem by_s0 (E : Env) (k : Kc) : (E.by k).s0 = E.s0 ∧ (E.by k).J = E.J := by cases k <;> exact ⟨rfl, rfl⟩

theorem by_ok {E : Env} {D : Nat} {t : Int} {k : Kc} (hE : E.Ok D t) (hk : k.Is E) : (E.by k).Ok D (k.t t) := by
  cases k with
  | same => exact hE
  | zero => exact hE
  | succ =>
    have hk : 1 ≤ E.K := hk
    exact ⟨hE.j, by show 0 ≤ E.K - 1; omega, by show E.J + (E.K - 1) + (t + 1) = E.n; have := hE.n; omega, hE.al, hE.room, hE.top⟩

theorem val_kc {E : Env} {k : Kc} (hk : k.Is E) (d : Bool) (a b c z : Int) :
    ∃ b' z', (V.lin d a b c z).kc k = .lin d a b' c z' ∧ (E.by k).val a b' c z' = E.val a b c z := by
  cases k with
  | same => exact ⟨b, z, rfl, rfl⟩
  | zero =>
    have hk : E.K = 0 := hk
    refine ⟨0, z, rfl, ?_⟩
    show E.val a 0 c z = E.val a b c z
    unfold Env.val
    rw [hk]
    omega
  | succ =>
    refine ⟨b, z + b, rfl, ?_⟩
    show a * E.J + b * (E.K - 1) + c * E.S + (z + b) = E.val a b c z
    unfold Env.val
    rw [Int.mul_sub]
    omega

theorem kc_ok {E : Env} {k : Kc} (hk : k.Is E) {x : V} {v : BitVec 64} (h : x.Has E v) : (x.kc k).Has (E.by k) v := by
  cases x with
  | junk => trivial
  | old r => show v = gpr (E.by k).s0 r; rw [(by_s0 E k).1]; exact h
  | lin d a b c z =>
    obtain ⟨b', z', h1, h2⟩ := val_kc hk d a b c z
    rw [h1]
    cases d with
    | false => show (18446744073709551616 : Int) ∣ _; rw [h2]; exact h
    | true => show (4294967296 : Int) ∣ _; rw [h2]; exact h

def fits (t : Int) : V → Bool
  | .lin false a b c z => small t a b c z || decide (a = 0 ∧ b = 0 ∧ c = 0 ∧ 0 ≤ z ∧ z < 4294967296)
  | _ => false

theorem fits_val {E : Env} {D : Nat} {t : Int} (hE : E.Ok D t) {x : V} (h : fits t x = true) {u : BitVec 64} (hx : x.Has E u) (hu : u.toNat < 4294967296) :
    ∃ a b z, x = .lin false a b 0 z ∧ E.val a b 0 z = u.toNat := by
  unfold fits at h
  split at h
  · next a b c z =>
    have hx : (18446744073709551616 : Int) ∣ E.val a b c z - u.toNat := hx
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · have h1 := small_ok hE h
      have h2 : c = 0 := (of_decide_eq_true h).1
      subst h2
      exact ⟨a, b, z, rfl, by omega⟩
    · obtain ⟨rfl, rfl, rfl, h1, h2⟩ := of_decide_eq_true h
      rw [val_num] at hx
      exact ⟨0, 0, z, rfl, by rw [val_num]; omega⟩
  · cases h

def OrdIs : Ordering → Int → Int → Prop
  | .lt, x, y => x < y
  | .eq, x, y => x = y
  | .gt, x, y => y < x

def cmp3 : V → V → Option (List (Ordering × Kc))
  | .lin _ a b _ z, .lin _ a' b' _ z' =>
    if a ≠ a' then none
    else if b = b' then some [(if z < z' then .lt else if z = z' then .eq else .gt, .same)]
    else if b = b' + 1 then (if z' < z then some [(.gt, .same)] else if z = z' then some [(.eq, .zero), (.gt, .succ)] else none)
    else if b' = b + 1 then (if z < z' then some [(.lt, .same)] else if z = z' then some [(.eq, .zero), (.lt, .succ)] else none)
    else none
  | _, _ => none

theorem cmp3_ok {E : Env} {D : Nat} {t : Int} (hE : E.Ok D t) {d d' : Bool} {a b z a' b' z' : Int} {l : List (Ordering × Kc)}
    (h : cmp3 (.lin d a b 0 z) (.lin d' a' b' 0 z') = some l) : ∃ p, p ∈ l ∧ p.2.Is E ∧ OrdIs p.1 (E.val a b 0 z) (E.val a' b' 0 z') := by
  have hk := hE.k
  unfold cmp3 at h
  simp only [] at h
  split at h
  · cases h
  · next ha =>
    have ha : a = a' := Classical.not_not.mp ha
    subst ha
    split at h
    · next hb =>
      subst hb
      cases h
      refine ⟨_, List.mem_singleton.mpr rfl, trivial, ?_⟩
      unfold Env.val
      simp only []
      split
      · show _ < _; omega
      · split
        · show _ = _; omega
        · show _ < _; omega
    · split at h
      · next hb =>
        subst hb
        have e : (b' + 1) * E.K = b' * E.K + E.K := by rw [Int.add_mul, Int.one_mul]
        split at h
        · cases h
          refine ⟨_, List.mem_singleton.mpr rfl, trivial, ?_⟩
          show _ < _
          unfold Env.val
          omega
        · split at h
          · next hz =>
            subst hz
            cases h
            by_cases h0 : E.K = 0
            · refine ⟨(.eq, .zero), by simp, h0, ?_⟩
              show _ = _
              unfold Env.val
              omega
            · refine ⟨(.gt, .succ), by simp, by show 1 ≤ E.K; omega, ?_⟩
              show _ < _
              unfold Env.val
              omega
          · cases h
      · split at h
        · next hb =>
          subst hb
          have e : (b + 1) * E.K = b * E.K + E.K := by rw [Int.add_mul, Int.one_mul]
          split at h
          · cases h
            refine ⟨_, List.mem_singleton.mpr rfl, trivial, ?_⟩
            show _ < _
            unfold Env.val
            omega
          · split at h
            · next hz =>
              subst hz
              cases h
              by_cases h0 : E.K = 0
              · refine ⟨(.eq, .zero), by simp, h0, ?_⟩
                show _ = _
                unfold Env.val
                omega
              · refine ⟨(.lt, .succ), by simp, by show 1 ≤ E.K; omega, ?_⟩
                show _ < _
                unfold Env.val
                omega
            · cases h
        · cases h

def ordB : Cond → Ordering → Option Bool
  | .eq, o => some (o == .eq)
  | .ne, o => some (o != .eq)
  | .hs, o => some (o != .lt)
  | .lo, o => some (o == .lt)
  | .hi, o => some (o == .gt)
  | .ls, o => some (o != .gt)
  | _, _ => none

theorem ordB_ok {n : Nat} {u v : BitVec n} {o : Ordering} (h : OrdIs o u.toNat v.toNat) {c : Cond} {b : Bool} (hb : ordB c o = some b) :
    Nzcv.condHolds c (subFlags u v) = b := by
  have hz : (subFlags u v).z = decide (u.toNat = v.toNat) := by
    show (u == v) = _
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    exact BitVec.toNat_eq
  have hc : (subFlags u v).c = decide (v.toNat ≤ u.toNat) := rfl
  cases o with
  | lt =>
    have h : (u.toNat : Int) < v.toNat := h
    have h1 : (subFlags u v).z = false := by rw [hz, decide_eq_false_iff_not]; omega
    have h2 : (subFlags u v).c = false := by rw [hc, decide_eq_false_iff_not]; omega
    cases c <;> simp only [ordB, Option.some.injEq, reduceCtorEq] at hb <;> subst hb <;> simp only [Nzcv.condHolds, h1, h2] <;> rfl
  | eq =>
    have h : (u.toNat : Int) = v.toNat := h
    have h1 : (subFlags u v).z = true := by rw [hz, decide_eq_true_iff]; omega
    have h2 : (subFlags u v).c = true := by rw [hc, decide_eq_true_iff]; omega
    cases c <;> simp only [ordB, Option.some.injEq, reduceCtorEq] at hb <;> subst hb <;> simp only [Nzcv.condHolds, h1, h2] <;> rfl
  | gt =>
    have h : (v.toNat : Int) < u.toNat := h
    have h1 : (subFlags u v).z = false := by rw [hz, decide_eq_false_iff_not]; omega
    have h2 : (subFlags u v).c = true := by rw [hc, decide_eq_true_iff]; omega
    cases c <;> simp only [ordB, Option.some.injEq, reduceCtorEq] at hb <;> subst hb <;> simp only [Nzcv.condHolds, h1, h2] <;> rfl

inductive Fl where
  | no
  | nz (n : Nzcv)
  | sub (x y : V)
  deriving DecidableEq, Repr, Inhabited

def FlOk (E : Env) : Fl → Nzcv → Prop
  | .no, _ => True
  | .nz m, n => n = m
  | .sub x y, n => ∃ u v : BitVec 64, x.Has E u ∧ y.Has E v ∧ u.toNat < 4294967296 ∧ v.toNat < 4294967296 ∧ n = subFlags (of64 .w u) (of64 .w v)

def flagsV (t : Int) (w : Width) (sb : Bool) (x y : V) : Fl :=
  match x.known, y.known with
  | some u, some v => .nz (if sb then subFlags (of64 w u) (of64 w v) else addFlags (of64 w u) (of64 w v))
  | _, _ => if sb = true ∧ w = .w ∧ fits t x = true ∧ fits t y = true then .sub x y else .no

theorem flagsV_ok {E : Env} {t : Int} {w : Width} {sb : Bool} {x y : V} {u v : BitVec 64} (hx : x.Has E (zx w (of64 w u))) (hy : y.Has E (zx w (of64 w v))) :
    FlOk E (flagsV t w sb x y) (if sb then subFlags (of64 w u) (of64 w v) else addFlags (of64 w u) (of64 w v)) := by
  unfold flagsV
  split
  · next a b ha hb =>
    have h1 := known_ok ha hx
    have h2 := known_ok hb hy
    show _ = _
    rw [← h1, ← h2, of64_zx, of64_zx]
  · split
    · next e =>
      obtain ⟨rfl, rfl, _, _⟩ := e
      refine ⟨_, _, hx, hy, ?_, ?_, ?_⟩
      · rw [Ub.low32]; omega
      · rw [Ub.low32]; omega
      · rw [of64_zx, of64_zx]; rfl
    · trivial

def Fl.kc (k : Kc) : Fl → Fl
  | .sub x y => .sub (x.kc k) (y.kc k)
  | f => f

theorem fl_kc {E : Env} {k : Kc} (hk : k.Is E) {f : Fl} {n : Nzcv} (h : FlOk E f n) : FlOk (E.by k) (f.kc k) n := by
  cases f with
  | no => trivial
  | nz m => exact h
  | sub x y =>
    obtain ⟨u, v, h1, h2, h3⟩ := h
    exact ⟨u, v, kc_ok hk h1, kc_ok hk h2, h3⟩

def split3 (t : Int) (f : Fl) (c : Cond) : Option (List (Kc × Bool)) :=
  match f with
  | .no => none
  | .nz n => some [(.same, Nzcv.condHolds c n)]
  | .sub x y => if fits t x = true ∧ fits t y = true then (cmp3 x y).bind fun l => l.mapM fun p => (ordB c p.1).map fun b => (p.2, b) else none

theorem mapM_mem {α β : Type} {f : α → Option β} {l : List α} {m : List β} (h : l.mapM f = some m) {a : α} (ha : a ∈ l) : ∃ b, f a = some b ∧ b ∈ m := by
  induction l generalizing m with
  | nil => cases ha
  | cons x l ih =>
    rw [List.mapM_cons] at h
    simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨y, h1, ys, h2, rfl⟩ := h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨y, h1, List.mem_cons_self ..⟩
    · obtain ⟨b, h3, h4⟩ := ih h2 ha
      exact ⟨b, h3, List.mem_cons_of_mem _ h4⟩

theorem split3_ok {E : Env} {D : Nat} {t : Int} (hE : E.Ok D t) {f : Fl} {n : Nzcv} (hf : FlOk E f n) {c : Cond} {l : List (Kc × Bool)} (h : split3 t f c = some l) :
    ∃ k b, (k, b) ∈ l ∧ k.Is E ∧ Nzcv.condHolds c n = b := by
  cases f with
  | no => cases h
  | nz m =>
    cases h
    have hf : n = m := hf
    subst hf
    exact ⟨.same, _, List.mem_singleton.mpr rfl, trivial, rfl⟩
  | sub x y =>
    obtain ⟨u, v, hx, hy, hu, hv, rfl⟩ := hf
    unfold split3 at h
    simp only [] at h
    split at h
    · next e =>
      rw [Option.bind_eq_some_iff] at h
      obtain ⟨m, h1, h2⟩ := h
      obtain ⟨a, b, z, rfl, e1⟩ := fits_val hE e.1 hx hu
      obtain ⟨a', b', z', rfl, e2⟩ := fits_val hE e.2 hy hv
      obtain ⟨p, h3, h4, h5⟩ := cmp3_ok hE h1
      obtain ⟨q, h6, h7⟩ := mapM_mem h2 h3
      rw [Option.map_eq_some_iff] at h6
      obtain ⟨b0, h8, rfl⟩ := h6
      refine ⟨_, _, h7, h4, ordB_ok ?_ h8⟩
      have k (x : BitVec 64) (hx : x.toNat < 4294967296) : (of64 .w x).toNat = x.toNat := by
        show (x.setWidth 32).toNat = _
        rw [BitVec.toNat_setWidth]
        omega
      rw [k u hu, k v hv, ← e1, ← e2]
      exact h5
    · cases h

end A64Safe.Var
