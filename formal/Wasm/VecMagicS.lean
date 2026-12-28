import Wasm.VecMagic

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes

theorem half_div {P K M d n : Nat} (hd : 0 < d) (h1 : P ≤ M * d) (h2 : M * d ≤ P + 2 * K) (hn : n * (2 * K) < P) : n / d * P ≤ n * M ∧ n * M < (n / d + 1) * P := by
  constructor
  · calc n / d * P ≤ n / d * (M * d) := Nat.mul_le_mul_left _ h1
      _ = d * (n / d) * M := by ac_rfl
      _ ≤ n * M := Nat.mul_le_mul_right _ (Nat.mul_div_le n d)
  · refine Nat.lt_of_mul_lt_mul_right (a := d) ?_
    calc n * M * d = n * (M * d) := Nat.mul_assoc ..
      _ ≤ n * (P + 2 * K) := Nat.mul_le_mul_left _ h2
      _ = n * P + n * (2 * K) := Nat.mul_add ..
      _ < n * P + P := Nat.add_lt_add_left hn _
      _ = (n + 1) * P := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ d * (n / d + 1) * P := Nat.mul_le_mul_right _ (Nat.lt_mul_div_succ n hd)
      _ = (n / d + 1) * P * d := by ac_rfl

theorem half_down {P K M d n : Nat} (hd : 0 < d) (h1 : P < M * d) (h2 : M * d ≤ P + 2 * K) (h0 : 0 < n) (hn : n * (2 * K) ≤ P) : n / d * P < n * M ∧ n * M ≤ (n / d + 1) * P := by
  have hM : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · subst h; omega
    · exact h
  constructor
  · rcases Nat.eq_zero_or_pos (n / d) with h | h
    · rw [h, Nat.zero_mul]; exact Nat.mul_pos h0 hM
    · calc n / d * P < n / d * (M * d) := Nat.mul_lt_mul_of_pos_left h1 h
        _ = d * (n / d) * M := by ac_rfl
        _ ≤ n * M := Nat.mul_le_mul_right _ (Nat.mul_div_le n d)
  · refine Nat.le_of_mul_le_mul_right (c := d) ?_ hd
    calc n * M * d = n * (M * d) := Nat.mul_assoc ..
      _ ≤ n * (P + 2 * K) := Nat.mul_le_mul_left _ h2
      _ = n * P + n * (2 * K) := Nat.mul_add ..
      _ ≤ n * P + P := Nat.add_le_add_left hn _
      _ = (n + 1) * P := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ d * (n / d + 1) * P := Nat.mul_le_mul_right _ (Nat.lt_mul_div_succ n hd)
      _ = (n / d + 1) * P * d := by ac_rfl

theorem magic_signed {W K M d : Nat} (hW : 0 < W) (hK : 0 < K) (hd : 0 < d) (h1 : W * K < M * d) (h2 : M * d ≤ W * K + 2 * K) {a : Int} (ha1 : -(W : Int) ≤ 2 * a) (ha2 : 2 * a < W) :
    a * M / W / K + (if a < 0 then 1 else 0) = a.tdiv d := by
  have hP : 0 < W * K := Nat.mul_pos hW hK
  rw [Int.ediv_ediv_of_nonneg (by omega), ← Int.natCast_mul W K]
  by_cases h : a < 0
  · obtain ⟨n, rfl⟩ : ∃ n : Nat, a = -(n : Int) := ⟨a.natAbs, by omega⟩
    have hn : 2 * n ≤ W := by omega
    obtain ⟨e1, e2⟩ := half_down (P := W * K) (K := K) (M := M) (d := d) (n := n) hd h1 h2 (by omega) (by rw [← Nat.mul_assoc, Nat.mul_comm n 2]; exact Nat.mul_le_mul_right _ hn)
    rw [ite_eq_left h, Int.neg_tdiv, ← Int.ofNat_tdiv]
    have hp : (0 : Int) < ((W * K : Nat) : Int) := by omega
    have g1 : -(((n / d : Nat) : Int) + 1) ≤ -(n : Int) * M / ((W * K : Nat) : Int) := by
      rw [Int.le_ediv_iff_mul_le hp, Int.neg_mul, Int.neg_mul]
      exact Int.neg_le_neg (by exact_mod_cast e2)
    have g2 : -(n : Int) * M / ((W * K : Nat) : Int) < -((n / d : Nat) : Int) := by
      rw [Int.ediv_lt_iff_lt_mul hp, Int.neg_mul, Int.neg_mul]
      exact Int.neg_lt_neg (by exact_mod_cast e1)
    omega
  · obtain ⟨n, rfl⟩ : ∃ n : Nat, a = (n : Int) := ⟨a.natAbs, by omega⟩
    have hn : 2 * n < W := by omega
    obtain ⟨e1, e2⟩ := half_div (P := W * K) (K := K) (M := M) (d := d) (n := n) hd (Nat.le_of_lt h1) h2 (by rw [← Nat.mul_assoc, Nat.mul_comm n 2]; exact Nat.mul_lt_mul_of_pos_right hn hK)
    rw [ite_eq_right h, Int.add_zero, ← Int.ofNat_tdiv, ← Int.natCast_mul, ← Int.natCast_ediv, Nat.div_eq_of_lt_le e1 e2]

section

variable {T : Ir.Types} {k kb : Ir.Key} {s : Shape}

theorem sign_bit (s : Shape) (x : BitVec s.bits) : x >>> (s.bits - 1) = BitVec.ofInt s.bits (if num true x < 0 then 1 else 0) := by
  have h : num true x = x.toInt := rfl
  have h2 := x.isLt
  rw [h, BitVec.toInt_eq_toNat_cond]
  refine BitVec.eq_of_toNat_eq ?_
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofInt]
  by_cases c : 2 * x.toNat < 2 ^ s.bits
  · rw [ite_eq_left c, ite_eq_right (by omega)]
    clear h
    cases s <;> simp only [Shape.bits] at x h2 c ⊢ <;> omega
  · rw [ite_eq_right c, ite_eq_left (by omega)]
    clear h
    cases s <;> simp only [Shape.bits] at x h2 c ⊢ <;> omega

theorem between {W M : Nat} (hW : 0 < W) (hM : M ≤ W) (z : Int) : (0 ≤ z → 0 ≤ z * M / W ∧ z * M / W ≤ z) ∧ (z < 0 → z ≤ z * M / W ∧ z * M / W ≤ 0) := by
  have hw : (0 : Int) < W := by omega
  constructor
  · intro h
    refine ⟨Int.ediv_nonneg (Int.mul_nonneg h (by omega)) (by omega), Int.ediv_le_of_le_mul hw ?_⟩
    exact Int.mul_le_mul_of_nonneg_left (by omega) h
  · intro h
    refine ⟨(Int.le_ediv_iff_mul_le hw).mpr ?_, Int.ediv_le_of_le_mul hw ?_⟩
    · exact Int.mul_le_mul_of_nonpos_left (by omega) (by omega)
    · rw [Int.zero_mul]; exact Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)

def highTerm (s : Shape) (M : BitVec s.bits) (add : Bool) : Term :=
  if add then .op2 (.bin s .add) (products s true true (.arg 0) (.const (splat s M))) (.arg 0) else products s true true (.arg 0) (.const (splat s M))

def divSigned (s : Shape) (M : BitVec s.bits) (add : Bool) (n : Nat) : Term :=
  .op2 (.bin s .add) (.shift s .shrS (highTerm s M add) n) (.shift s .shrU (.arg 0) (s.bits - 1))

theorem high_at (hs : s ≠ .b64) {M : BitVec s.bits} {N : Nat} (add : Bool) (hM : num true M = (N : Int) - if add then (2 ^ s.bits : Nat) else 0) (a : BitVec 128) {i : Nat} (hi : i < s.count) :
    at_ s ((highTerm s M add).eval (two a a)) i = BitVec.ofInt s.bits (num true (at_ s a i) * N / (2 ^ s.bits : Nat)) := by
  have hw : ((2 ^ s.bits : Nat) : Int) ≠ 0 := by have := Nat.two_pow_pos s.bits; omega
  have e : at_ s ((products s true true (.arg 0) (.const (splat s M))).eval (two a a)) i = BitVec.ofInt s.bits (num true (at_ s a i) * num true M / (2 ^ s.bits : Nat)) := by
    rw [at_products hs true true _ _ _ hi, half_high hs, at_constT s _ M hi, Int.natCast_pow]; rfl
  unfold highTerm
  cases add with
  | false => rw [ite_eq_right (by decide), e, hM, ite_eq_right (by decide), show ((0 : Nat) : Int) = 0 from rfl, Int.sub_zero]
  | true =>
    rw [ite_eq_left rfl, at_bin s .add _ _ _ hi, e, hM, ite_eq_left rfl]
    show _ + at_ s a i = _
    rw [show num true (at_ s a i) * ((N : Int) - (2 ^ s.bits : Nat)) = num true (at_ s a i) * N + (-num true (at_ s a i)) * (2 ^ s.bits : Nat) by rw [Int.mul_sub, Int.neg_mul]; rfl, Int.add_mul_ediv_right _ _ hw]
    refine Eq.trans (congrArg (_ + ·) (ofInt_num true (at_ s a i)).symm) ?_
    rw [← BitVec.ofInt_add]
    congr 1
    omega

theorem lane_divS (hk : Ir.Soft.shape T k = ⟨laneTy true s, s.count⟩) {d : Nat} (hd : 0 < d) (hdw : 2 * d < 2 ^ s.bits) (a : BitVec 128) :
    Ir.Soft.lane T .vecDivConst [k, k, kb] [.bits (bytesOf a), .int d] = .ok (row s.count s.bytes fun i => (BitVec.ofInt s.bits ((num true (at_ s a i)).tdiv d)).toNat) := by
  rw [lane_divConst hk]
  have h0 : num true (BitVec.ofInt s.bits (d : Int)) = d := by
    show (BitVec.ofInt s.bits (d : Int)).toInt = d
    rw [BitVec.ofInt_natCast, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ite_eq_left hdw]
  rw [mapM_ok (g := fun i => (BitVec.ofInt s.bits ((num true (at_ s a i)).tdiv d)).toNat) fun i hi => by
    rw [cell_of s a (List.mem_range.mp hi), laneTy, arith_div s.pos true, h0, ite_eq_right (by omega), ite_eq_right (by omega)]]
  exact congrArg Except.ok (List.flatMap_map ..)

theorem divSigned_sound (hs : s ≠ .b64) (hk : Ir.Soft.shape T k = ⟨laneTy true s, s.count⟩) {d n N : Nat} {M : BitVec s.bits} (add : Bool) (hM : num true M = (N : Int) - if add then (2 ^ s.bits : Nat) else 0)
    (hN : N ≤ 2 ^ s.bits) (hd : 0 < d) (hdw : 2 * d < 2 ^ s.bits) (hn : n < s.bits) (h1 : 2 ^ s.bits * 2 ^ n < N * d) (h2 : N * d ≤ 2 ^ s.bits * 2 ^ n + 2 * 2 ^ n) (a : BitVec 128) :
    Ir.Soft.lane T .vecDivConst [k, k, kb] [.bits (bytesOf a), .int d] = .ok (bytesOf ((divSigned s M add n).eval (two a a))) := by
  rw [lane_divS hk hd hdw]
  refine congrArg _ (row_of s fun i hi => ?_)
  have hw := Nat.two_pow_pos s.bits
  have hx := num_range s.pos true (at_ s a i)
  have h0 := num_range s.pos true (0 : BitVec s.bits)
  have hz : num true (0 : BitVec s.bits) = 0 := by show (0 : BitVec s.bits).toInt = 0; exact BitVec.toInt_zero
  rw [hz] at h0
  have hb := between hw hN (num true (at_ s a i))
  have hv : num true (BitVec.ofInt s.bits (num true (at_ s a i) * N / (2 ^ s.bits : Nat))) = num true (at_ s a i) * N / (2 ^ s.bits : Nat) := by
    refine num_ofInt s.pos true ?_ ?_ <;> (rcases Int.lt_or_le (num true (at_ s a i)) 0 with h | h) <;> first | (have := hb.2 h; omega) | (have := hb.1 h; omega)
  unfold divSigned
  rw [at_bin s .add _ _ _ hi, at_shift s .shrS _ _ n hi, at_shift s .shrU _ _ _ hi, high_at hs add hM a hi]
  show _ = ((BitVec.ofInt s.bits (num true (at_ s a i) * N / (2 ^ s.bits : Nat))).sshiftRight (n % s.bits) + at_ s a i >>> ((s.bits - 1) % s.bits)).toNat
  have hp := s.pos
  rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (show s.bits - 1 < s.bits by omega), sign_bit]
  have q := shr_ofInt true (BitVec.ofInt s.bits (num true (at_ s a i) * N / (2 ^ s.bits : Nat))) n
  rw [ite_eq_left rfl, hv] at q
  rw [← q, ← BitVec.ofInt_add]
  have h3 : -((2 ^ s.bits : Nat) : Int) ≤ 2 * num true (at_ s a i) ∧ 2 * num true (at_ s a i) < ((2 ^ s.bits : Nat) : Int) := by
    have e1 := BitVec.toInt_lt (x := at_ s a i)
    have e2 := BitVec.le_toInt (x := at_ s a i)
    have e3 : 2 ^ s.bits = 2 * 2 ^ (s.bits - 1) := by rw [← Nat.pow_succ']; congr 1; omega
    have e4 : num true (at_ s a i) = (at_ s a i).toInt := rfl
    rw [e4, e3]; push_cast; omega
  have g := magic_signed (W := 2 ^ s.bits) (K := 2 ^ n) (M := N) (d := d) hw (Nat.two_pow_pos n) hd h1 h2 h3.1 h3.2
  rw [← g, Int.natCast_pow 2 n]
  rfl

variable {most : Nat} {ls st : List Value} {m : Memory}

theorem assign {u : Term} {x y z : Nat} {a b : BitVec 128} {p : List Instr} (hx : ls[x]? = some (.v128 a)) (hy : ls[y]? = some (.v128 b)) (hz : z < ls.length) (hp : u.code (gets x y) = some p) :
    line most (p ++ [.localSet z]) ⟨ls, st, m⟩ = some ⟨ls.set z (.v128 (u.eval (two a b))), st, m⟩ := by
  rw [line_append, Term.runs most (gets_line hx hy m) u st hp, Option.bind_some, line_set hz]

def tailSum (s : Shape) : Term := .op2 (.bin s .add) (.arg 0) (.shift s .shrU (.arg 1) (s.bits - 1))

def divSignedCode (s : Shape) (M : BitVec s.bits) (add : Bool) (n x t y : Nat) : Option (List Instr) := do
  let p ← (products s true true (.arg 0) (.arg 1)).code (gets t y)
  let q ← (Term.op2 (.bin s .add) (.arg 0) (.arg 1)).code (gets t x)
  let r ← (Term.shift s .shrS (.arg 0) n).code (gets t t)
  let u ← (tailSum s).code (gets t x)
  some ([.localGet x, .localSet t] ++ ([.vec (.const (splat s M)), .localSet y] ++ ((p ++ [.localSet t]) ++ ((if add then q ++ [.localSet t] else []) ++ ((r ++ [.localSet t]) ++ (u ++ [.localSet x]))))))

theorem divSigned_line {M : BitVec s.bits} (add : Bool) {n x t y : Nat} {a : BitVec 128} {is : List Instr} (hx : ls[x]? = some (.v128 a)) (ht : t < ls.length) (hy : y < ls.length) (hxt : x ≠ t) (hxy : x ≠ y) (hty : t ≠ y)
    (hc : divSignedCode s M add n x t y = some is) :
    ∃ ls', line most is ⟨ls, st, m⟩ = some ⟨ls', st, m⟩ ∧ ls'.length = ls.length ∧ ls'[x]? = some (.v128 ((divSigned s M add n).eval (two a a))) := by
  unfold divSignedCode at hc
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hc
  obtain ⟨p, hp, q, hq, r, hr, u, hu, rfl⟩ := hc
  have hxl : x < ls.length := (List.getElem?_eq_some_iff.mp hx).1
  let t1 := (products s true true (.arg 0) (.arg 1)).eval (two a (splat s M))
  let t2 := if add then (Term.op2 (.bin s .add) (.arg 0) (.arg 1)).eval (two t1 a) else t1
  let t3 := (Term.shift s .shrS (.arg 0) n).eval (two t2 t2)
  let l1 := (ls.set t (.v128 a)).set y (.v128 (splat s M))
  have g1 : l1.length = ls.length := by simp only [l1, List.length_set]
  have b1 : l1[x]? = some (.v128 a) := by simp only [l1]; rw [List.getElem?_set_ne hxy.symm, List.getElem?_set_ne hxt.symm]; exact hx
  have keep : ∀ (v : BitVec 128), (l1.set t (.v128 v))[x]? = some (.v128 a) := fun v => by rw [List.getElem?_set_ne hxt.symm]; exact b1
  have own : ∀ (v : BitVec 128), (l1.set t (.v128 v))[t]? = some (.v128 v) := fun v => List.getElem?_set_self (by rw [g1]; exact ht)
  have size : ∀ (v : BitVec 128), (l1.set t (.v128 v)).length = ls.length := fun v => by rw [List.length_set, g1]
  have e0 : line most [.localGet x, .localSet t] ⟨ls, st, m⟩ = some ⟨ls.set t (.v128 a), st, m⟩ := by
    rw [line_cons (line_get (c := ⟨ls, st, m⟩) hx), line_set ht]
  have e1 : line most [.vec (.const (splat s M)), .localSet y] ⟨ls.set t (.v128 a), st, m⟩ = some ⟨l1, st, m⟩ := by
    rw [line_cons (c' := ⟨ls.set t (.v128 a), .v128 (splat s M) :: st, m⟩) rfl, line_set (by rw [List.length_set]; exact hy)]
  have e2 : line most (p ++ [.localSet t]) ⟨l1, st, m⟩ = some ⟨l1.set t (.v128 t1), st, m⟩ :=
    assign (by simp only [l1]; rw [List.getElem?_set_ne hty.symm]; exact List.getElem?_set_self ht) (List.getElem?_set_self (by rw [List.length_set]; exact hy)) (by rw [g1]; exact ht) hp
  have e3 : line most (if add then q ++ [.localSet t] else []) ⟨l1.set t (.v128 t1), st, m⟩ = some ⟨l1.set t (.v128 t2), st, m⟩ := by
    cases add with
    | false => rfl
    | true =>
      have h := assign (most := most) (st := st) (m := m) (own t1) (keep t1) (z := t) (by rw [size]; exact ht) hq
      rw [List.set_set] at h; exact h
  have e4 : line most (r ++ [.localSet t]) ⟨l1.set t (.v128 t2), st, m⟩ = some ⟨l1.set t (.v128 t3), st, m⟩ := by
    have h := assign (most := most) (st := st) (m := m) (own t2) (own t2) (z := t) (by rw [size]; exact ht) hr
    rw [List.set_set] at h; exact h
  have e5 := assign (most := most) (st := st) (m := m) (own t3) (keep t3) (z := x) (by rw [size]; exact hxl) hu
  refine ⟨(l1.set t (.v128 t3)).set x (.v128 ((tailSum s).eval (two t3 a))), ?_, by rw [List.length_set, size], (List.getElem?_set_self (by rw [size]; exact hxl)).trans ?_⟩
  · rw [line_append, e0, Option.bind_some, line_append, e1, Option.bind_some, line_append, e2, Option.bind_some, line_append, e3, Option.bind_some, line_append, e4, Option.bind_some]
    exact e5
  · cases add <;> rfl

end

end Wasm.VecIr
