import Wasm.VecKept
import Wasm.VecEachShift

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes

theorem magic_div {W K M d a : Nat} (hd : 0 < d) (hK : 0 < K) (h1 : W * K ≤ M * d) (h2 : M * d ≤ W * K + K) (ha : a < W) : a * M / W / K = a / d := by
  rw [Nat.div_div_eq_div_mul]
  have e1 : a / d * (W * K) ≤ a * M := by
    calc a / d * (W * K) ≤ a / d * (M * d) := Nat.mul_le_mul_left _ h1
      _ = d * (a / d) * M := by ac_rfl
      _ ≤ a * M := Nat.mul_le_mul_right _ (Nat.mul_div_le a d)
  have e2 : a * M < (a / d + 1) * (W * K) := by
    refine Nat.lt_of_mul_lt_mul_right (a := d) ?_
    calc a * M * d = a * (M * d) := Nat.mul_assoc ..
      _ ≤ a * (W * K + K) := Nat.mul_le_mul_left _ h2
      _ = a * (W * K) + a * K := Nat.mul_add ..
      _ < a * (W * K) + W * K := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right ha hK) _
      _ = (a + 1) * (W * K) := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ d * (a / d + 1) * (W * K) := Nat.mul_le_mul_right _ (Nat.lt_mul_div_succ a hd)
      _ = (a / d + 1) * (W * K) * d := by ac_rfl
  exact Nat.div_eq_of_lt_le e1 e2

theorem magic_add {W K M d a : Nat} (hd : 0 < d) (hK : 0 < K) (hM : M < W) (h1 : W * (2 * K) ≤ (W + M) * d) (h2 : (W + M) * d ≤ W * (2 * K) + 2 * K) (ha : a < W) :
    a * M / W ≤ a ∧ ((a - a * M / W) / 2 + a * M / W) / K = a / d := by
  have hW : 0 < W := by omega
  have q := magic_div (W := W) (K := 2 * K) (M := W + M) (d := d) (a := a) hd (by omega) h1 h2 ha
  have h : a * M / W ≤ a := Nat.div_le_of_le_mul (by rw [Nat.mul_comm W a]; exact Nat.mul_le_mul_left _ (by omega))
  refine ⟨h, ?_⟩
  rw [← q, Nat.mul_add, Nat.add_comm (a * W), Nat.add_mul_div_right _ _ hW, ← Nat.div_div_eq_div_mul]
  congr 1
  omega

section

variable {T : Ir.Types} {k kb : Ir.Key} {s : Shape}

def divMul (s : Shape) (M : BitVec s.bits) (n : Nat) : Term := .shift s .shrU (products s true false (.arg 0) (.const (splat s M))) n

theorem lane_divU (hk : Ir.Soft.shape T k = ⟨laneTy false s, s.count⟩) {d : Nat} (hd : 0 < d) (hdw : d < 2 ^ s.bits) (a : BitVec 128) :
    Ir.Soft.lane T .vecDivConst [k, k, kb] [.bits (bytesOf a), .int d] = .ok (row s.count s.bytes fun i => (at_ s a i).toNat / d) := by
  rw [lane_divConst hk]
  have hy : (BitVec.ofInt s.bits (d : Int)).toNat = d := by rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdw]
  rw [mapM_ok (g := fun i => (at_ s a i).toNat / d) fun i hi => by
    rw [cell_of s a (List.mem_range.mp hi), laneTy, arith_div s.pos false]
    have h0 : num false (BitVec.ofInt s.bits (d : Int)) = d := by show ((BitVec.ofInt s.bits (d : Int)).toNat : Int) = d; rw [hy]
    rw [h0, ite_eq_right (by omega), ite_eq_right (by simp)]
    have h1 : num false (at_ s a i) = ((at_ s a i).toNat : Int) := rfl
    rw [h1, ← Int.ofNat_tdiv, BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self ..) (at_ s a i).isLt)]]
  exact congrArg Except.ok (List.flatMap_map ..)

theorem divMul_sound (hs : s ≠ .b64) (hk : Ir.Soft.shape T k = ⟨laneTy false s, s.count⟩) {d n : Nat} {M : BitVec s.bits} (hd : 0 < d) (hdw : d < 2 ^ s.bits) (hn : n < s.bits)
    (h1 : 2 ^ s.bits * 2 ^ n ≤ M.toNat * d) (h2 : M.toNat * d ≤ 2 ^ s.bits * 2 ^ n + 2 ^ n) (a : BitVec 128) :
    Ir.Soft.lane T .vecDivConst [k, k, kb] [.bits (bytesOf a), .int d] = .ok (bytesOf ((divMul s M n).eval (two a a))) := by
  rw [lane_divU hk hd hdw]
  refine congrArg _ (row_of s fun i hi => ?_)
  unfold divMul
  rw [at_shift s .shrU _ _ n hi, at_products hs true false _ _ _ hi, half_high hs, at_constT s _ M hi]
  show _ = (BitVec.ofInt s.bits (((at_ s a i).toNat : Int) * (M.toNat : Int) / 2 ^ s.bits) >>> (n % s.bits)).toNat
  rw [show ((at_ s a i).toNat : Int) * (M.toNat : Int) / 2 ^ s.bits = (((at_ s a i).toNat * M.toNat / 2 ^ s.bits : Nat) : Int) by push_cast; rfl, BitVec.ofInt_natCast, BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt hn,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt, Nat.shiftRight_eq_div_pow]
  · exact (magic_div hd (Nat.two_pow_pos n) h1 h2 (at_ s a i).isLt).symm
  · refine Nat.div_lt_of_lt_mul ?_
    exact Nat.mul_lt_mul'' (at_ s a i).isLt M.isLt

def divAdd (s : Shape) (M : BitVec s.bits) (n : Nat) : Term :=
  let t := products s true false (.arg 0) (.const (splat s M))
  .shift s .shrU (.op2 (.bin s .add) (.shift s .shrU (.op2 (.bin s .sub) (.arg 0) t) 1) t) n

theorem divAdd_sound (hs : s ≠ .b64) (hk : Ir.Soft.shape T k = ⟨laneTy false s, s.count⟩) {d n : Nat} {M : BitVec s.bits} (hd : 0 < d) (hdw : d < 2 ^ s.bits) (hn : n < s.bits)
    (h1 : 2 ^ s.bits * (2 * 2 ^ n) ≤ (2 ^ s.bits + M.toNat) * d) (h2 : (2 ^ s.bits + M.toNat) * d ≤ 2 ^ s.bits * (2 * 2 ^ n) + 2 * 2 ^ n) (a : BitVec 128) :
    Ir.Soft.lane T .vecDivConst [k, k, kb] [.bits (bytesOf a), .int d] = .ok (bytesOf ((divAdd s M n).eval (two a a))) := by
  rw [lane_divU hk hd hdw]
  refine congrArg _ (row_of s fun i hi => ?_)
  have ht : at_ s ((products s true false (.arg 0) (.const (splat s M))).eval (two a a)) i = BitVec.ofNat s.bits ((at_ s a i).toNat * M.toNat / 2 ^ s.bits) := by
    rw [at_products hs true false _ _ _ hi, half_high hs, at_constT s _ M hi, ← BitVec.ofInt_natCast]
    refine congrArg _ ?_
    push_cast; rfl
  obtain ⟨h3, h4⟩ := magic_add hd (Nat.two_pow_pos n) M.isLt h1 h2 (at_ s a i).isLt
  have hx := (at_ s a i).isLt
  have hb : 1 < s.bits := by cases s <;> decide
  unfold divAdd
  dsimp only
  rw [at_shift s .shrU _ _ n hi, at_bin s .add _ _ _ hi, at_shift s .shrU _ _ 1 hi, at_bin s .sub _ _ _ hi, ht]
  show _ = ((((at_ s a i - BitVec.ofNat s.bits ((at_ s a i).toNat * M.toNat / 2 ^ s.bits)) >>> (1 % s.bits)) + BitVec.ofNat s.bits ((at_ s a i).toNat * M.toNat / 2 ^ s.bits)) >>> (n % s.bits)).toNat
  generalize hq : (at_ s a i).toNat * M.toNat / 2 ^ s.bits = h at h3 h4 ⊢
  have e1 : (at_ s a i - BitVec.ofNat s.bits h).toNat = (at_ s a i).toNat - h := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact h3), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hn, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ushiftRight, e1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show h < 2 ^ s.bits by omega), Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.mod_eq_of_lt (by omega)]
  exact h4.symm

theorem divPow_sound (hk : Ir.Soft.shape T k = ⟨laneTy false s, s.count⟩) {n : Nat} (hn : n < s.bits) (a : BitVec 128) :
    Ir.Soft.lane T .vecDivConst [k, k, kb] [.bits (bytesOf a), .int (2 ^ n : Nat)] = .ok (bytesOf ((Term.shift s .shrU (.arg 0) n).eval (two a a))) := by
  rw [lane_divU hk (Nat.two_pow_pos n) (Nat.pow_lt_pow_right (by decide) hn)]
  refine congrArg _ (row_of s fun i hi => ?_)
  rw [at_shift s .shrU _ _ n hi]
  show _ = (at_ s a i >>> (n % s.bits)).toNat
  rw [Nat.mod_eq_of_lt hn, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

variable {most : Nat} {ls st : List Value} {m : Memory}

def divMulCode (s : Shape) (M : BitVec s.bits) (n x y : Nat) : Option (List Instr) :=
  ((products s true false (.arg 0) (.arg 1)).code (gets x y)).bind fun p => ((Term.shift s .shrU (.arg 0) n).code (gets x y)).map fun q =>
    [.vec (.const (splat s M)), .localSet y] ++ (p ++ ([.localSet x] ++ (q ++ [.localSet x])))

theorem divMul_line {M : BitVec s.bits} {n x y : Nat} {a : BitVec 128} {is : List Instr} (hx : ls[x]? = some (.v128 a)) (hy : y < ls.length) (hxy : x ≠ y) (hc : divMulCode s M n x y = some is) :
    ∃ ls', line most is ⟨ls, st, m⟩ = some ⟨ls', st, m⟩ ∧ ls' = ((ls.set y (.v128 (splat s M))).set x (.v128 ((products s true false (.arg 0) (.arg 1)).eval (two a (splat s M))))).set x (.v128 ((divMul s M n).eval (two a a))) := by
  unfold divMulCode at hc
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
  obtain ⟨p, hp, q, hq, rfl⟩ := hc
  have hxl : x < ls.length := (List.getElem?_eq_some_iff.mp hx).1
  refine ⟨_, ?_, rfl⟩
  have e1 : line most [.vec (.const (splat s M)), .localSet y] ⟨ls, st, m⟩ = some ⟨ls.set y (.v128 (splat s M)), st, m⟩ := by
    rw [line_cons (c' := ⟨ls, .v128 (splat s M) :: st, m⟩) rfl, line_set hy]
  rw [line_append, e1, Option.bind_some, line_append,
    Term.runs most (gets_line (a := a) (b := splat s M) (by rw [List.getElem?_set_ne hxy.symm]; exact hx) (List.getElem?_set_self hy) m) _ st hp, Option.bind_some, line_append,
    line_set (by rw [List.length_set]; exact hxl), Option.bind_some, line_append]
  have h1 : ((ls.set y (.v128 (splat s M))).set x (.v128 ((products s true false (.arg 0) (.arg 1)).eval (two a (splat s M)))))[x]? = some (.v128 ((products s true false (.arg 0) (.arg 1)).eval (two a (splat s M)))) :=
    List.getElem?_set_self (by rw [List.length_set]; exact hxl)
  have h2 : ((ls.set y (.v128 (splat s M))).set x (.v128 ((products s true false (.arg 0) (.arg 1)).eval (two a (splat s M)))))[y]? = some (.v128 (splat s M)) := by
    rw [List.getElem?_set_ne hxy]; exact List.getElem?_set_self hy
  rw [Term.runs most (gets_line h1 h2 m) _ st hq, Option.bind_some, line_set (by rw [List.length_set, List.length_set]; exact hxl)]
  rfl

def halfSum (s : Shape) (n : Nat) : Term := .shift s .shrU (.op2 (.bin s .add) (.shift s .shrU (.op2 (.bin s .sub) (.arg 0) (.arg 1)) 1) (.arg 1)) n

def divAddCode (s : Shape) (M : BitVec s.bits) (n x t y : Nat) : Option (List Instr) :=
  ((products s true false (.arg 0) (.arg 1)).code (gets t y)).bind fun p => ((halfSum s n).code (gets x t)).map fun q =>
    [.localGet x, .localSet t] ++ ([.vec (.const (splat s M)), .localSet y] ++ (p ++ ([.localSet t] ++ (q ++ [.localSet x]))))

theorem divAdd_line {M : BitVec s.bits} {n x t y : Nat} {a : BitVec 128} {is : List Instr} (hx : ls[x]? = some (.v128 a)) (ht : t < ls.length) (hy : y < ls.length) (hxt : x ≠ t) (hxy : x ≠ y) (hty : t ≠ y)
    (hc : divAddCode s M n x t y = some is) :
    ∃ h, line most is ⟨ls, st, m⟩ = some ⟨(((ls.set t (.v128 a)).set y (.v128 (splat s M))).set t (.v128 h)).set x (.v128 ((divAdd s M n).eval (two a a))), st, m⟩ := by
  unfold divAddCode at hc
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
  obtain ⟨p, hp, q, hq, rfl⟩ := hc
  have hxl : x < ls.length := (List.getElem?_eq_some_iff.mp hx).1
  refine ⟨(products s true false (.arg 0) (.arg 1)).eval (two a (splat s M)), ?_⟩
  have e0 : line most [.localGet x, .localSet t] ⟨ls, st, m⟩ = some ⟨ls.set t (.v128 a), st, m⟩ := by
    rw [line_cons (line_get (c := ⟨ls, st, m⟩) hx), line_set ht]
  have e1 : line most [.vec (.const (splat s M)), .localSet y] ⟨ls.set t (.v128 a), st, m⟩ = some ⟨(ls.set t (.v128 a)).set y (.v128 (splat s M)), st, m⟩ := by
    rw [line_cons (c' := ⟨ls.set t (.v128 a), .v128 (splat s M) :: st, m⟩) rfl, line_set (by rw [List.length_set]; exact hy)]
  rw [line_append, e0, Option.bind_some, line_append, e1, Option.bind_some, line_append,
    Term.runs most (gets_line (a := a) (b := splat s M) (by rw [List.getElem?_set_ne hty.symm]; exact List.getElem?_set_self ht) (List.getElem?_set_self (by rw [List.length_set]; exact hy)) m) _ st hp, Option.bind_some, line_append,
    line_set (by rw [List.length_set, List.length_set]; exact ht), Option.bind_some, line_append,
    Term.runs most (gets_line (a := a) (b := (products s true false (.arg 0) (.arg 1)).eval (two a (splat s M))) (by rw [List.getElem?_set_ne hxt.symm, List.getElem?_set_ne hxy.symm, List.getElem?_set_ne hxt.symm]; exact hx)
      (List.getElem?_set_self (by rw [List.length_set, List.length_set]; exact ht)) m) _ st hq, Option.bind_some, line_set (by rw [List.length_set, List.length_set, List.length_set]; exact hxl)]
  rfl

end

end Wasm.VecIr
