import Wasm.VecLookup

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes
open Ir (LaneOp TrapKind)
open Ir.Soft (El)

section

variable {R : Regs} {most N n : Nat} {pa pb pc pd : BitVec 32} {w w0 : Value} {T : Ir.Types} {k kr ka kb : Ir.Key} {g : Bool} {s : Shape}
  {ls st : List Value} {m : Memory}

theorem shift_same (left : Bool) (hk : Ir.Soft.shape T k = ⟨laneTy g s, n⟩) (hb : (Ir.Soft.shape T kb).n = 1) (a : List UInt8) {z : Int} (h1 : 0 ≤ z) (h2 : z < s.bits) :
    Ir.Soft.lane T (if left then .vecShl else .vecShr) [k, k, kb] [.bits a, .int z] =
      Ir.Soft.lane T (if left then .vecShlWrap else .vecShrWrap) [k, k, kb] [.bits a, .int z] := by
  have h8 : 8 * (El.int (tyOf g s.bits)).bytes = s.bits := laneTy_bits g s
  have hkI : Ir.Soft.shape T k = ⟨.int (tyOf g s.bits), n⟩ := hk
  rw [lane_shiftWrap (o := if left then .vecShlWrap else .vecShrWrap) (p := if left then .shlWrap else .shrWrap) (by cases left <;> simp) hk hkI hb,
    lane_shift (o := if left then .vecShl else .vecShr) (p := if left then .shl else .shr) (by cases left <;> simp) hk hkI hb a z h1 (by rw [h8]; exact h2)
      (g := fun i => Ir.Soft.total (.int (tyOf g s.bits)) (if left then .shlWrap else .shrWrap) (cell (El.int (tyOf g s.bits)).bytes a i) ((tyOf g s.bits).rep z))]
  intro i hi
  have e : (El.int (tyOf g s.bits)).bytes = s.bytes := laneTy_bytes g s
  rw [e, ← cell_word s a i]
  cases left
  · simp only [Bool.false_eq_true, ite_false]
    rw [arith_shr s.pos g _ h1 h2, total_shr s.pos (bits_dvd s)]
  · simp only [ite_true]
    rw [arith_shl s.pos g _ h1 h2, total_shl s.pos (bits_dvd s)]

theorem small_amount {u b : Nat} (hb : b ≤ 2 ^ (u - 1)) (hu : 0 < u) {z : Int} (h1 : -(2 ^ (u - 1)) ≤ z) (h2 : z < 2 ^ u) :
    ((BitVec.ofInt u z).toNat < b ↔ 0 ≤ z ∧ z < b) ∧ (0 ≤ z → (BitVec.ofInt u z).toNat = z.toNat) := by
  have hh : 2 * 2 ^ (u - 1) = 2 ^ u := by rw [← Nat.pow_succ']; congr 1; omega
  have h1' : -((2 ^ (u - 1) : Nat) : Int) ≤ z := by exact_mod_cast h1
  have h2' : z < ((2 ^ u : Nat) : Int) := by exact_mod_cast h2
  rw [BitVec.toNat_ofInt]
  by_cases h : 0 ≤ z
  · rw [Int.emod_eq_of_lt h h2']
    exact ⟨by omega, fun _ => rfl⟩
  · have k : z % ((2 ^ u : Nat) : Int) = z + ((2 ^ u : Nat) : Int) := by
      rw [← Int.add_emod_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [k]
    exact ⟨by omega, fun h' => absurd h' h⟩

def amountIn (long : Bool) (s : Shape) : List Instr :=
  if long then (if s = .b64 then [] else [.cvt .wrap]) else (if s = .b64 then [.cvt .extendU] else [])

def checkCode (long : Bool) (r t b : Nat) (s : Shape) (trap : List Instr) : List Part :=
  [.do_ [.localGet r, .localTee t, if long then .i64Const (BitVec.ofNat 64 s.bits) else .i32Const (BitVec.ofNat 32 s.bits), .intRel (if long then .i64 else .i32) .geU],
    .when_ trap, .do_ (.localGet t :: (amountIn long s ++ [.localSet b]))]

def amountValue (long : Bool) (z : Int) : Value := if long then .i64 (BitVec.ofInt 64 z) else .i32 (BitVec.ofInt 32 z)

theorem check_line (long : Bool) {r t b : Nat} {trap : List Instr} (ht : trap.all Instr.open_ = true) {z : Int} (hr : ls[r]? = some (amountValue long z)) (hts : t < ls.length)
    (hbs : b < ls.length) (h1 : -(2 ^ ((if long then 64 else 32) - 1)) ≤ z) (h2 : z < 2 ^ (if long then 64 else 32)) :
    if 0 ≤ z ∧ z < s.bits then
      run most (checkCode long r t b s trap) ⟨ls, st, m⟩ =
        some ⟨(ls.set t (amountValue long z)).set b (if s = .b64 then .i64 (BitVec.ofNat 64 z.toNat) else .i32 (BitVec.ofNat 32 z.toNat)), st, m⟩
    else Stops most (checkCode long r t b s trap) ⟨ls, st, m⟩ trap := by
  have hb64 : s.bits ≤ 64 := by cases s <;> decide
  have hsm := small_amount (u := if long then 64 else 32) (b := s.bits) (by cases long <;> cases s <;> decide) (by cases long <;> decide) h1 h2
  have first : line most [.localGet r, .localTee t, if long then .i64Const (BitVec.ofNat 64 s.bits) else .i32Const (BitVec.ofNat 32 s.bits), .intRel (if long then .i64 else .i32) .geU]
      ⟨ls, st, m⟩ = some ⟨ls.set t (amountValue long z), bool (decide (¬ (0 ≤ z ∧ z < s.bits))) :: st, m⟩ := by
    have key : ∀ (u : Nat) (hu : u = if long then 64 else 32), IntRel.geU.eval (BitVec.ofInt u z) (BitVec.ofNat u s.bits) = decide (¬ (0 ≤ z ∧ z < s.bits)) := by
      intro u hu
      rw [← hu] at hsm
      have hsu : s.bits < 2 ^ u := by rw [hu]; cases long <;> cases s <;> decide
      rw [rel_num false (o := .ge) (r := .geU) rfl]
      show decide (((BitVec.ofNat u s.bits).toNat : Int) ≤ ((BitVec.ofInt u z).toNat : Int)) = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsu]
      refine decide_eq_decide.mpr (Int.ofNat_le.trans ?_)
      rw [← hsm.1]; omega
    rw [line_cons (line_get (c := ⟨ls, st, m⟩) hr), line_cons (line_tee hts)]
    cases long
    · rw [← key 32 rfl]; rfl
    · rw [← key 64 rfl]; rfl
  by_cases h : 0 ≤ z ∧ z < s.bits
  · rw [ite_eq_left h]
    rw [decide_eq_false (by exact fun k => k h)] at first
    have hz := hsm.2 h.1
    unfold checkCode
    rw [run_do first]
    have skip : ∀ (ls : List Value) (ps : List Part), run most (.when_ trap :: ps) ⟨ls, bool false :: st, m⟩ = run most ps ⟨ls, st, m⟩ := by
      intro ls ps
      refine run_cons ?_
      show (if trap.all Instr.open_ then _ else none) = _
      rw [ite_eq_left ht]; rfl
    rw [skip, run_one, line_cons (line_get (c := ⟨_, st, m⟩) (List.getElem?_set_self hts)), line_append]
    have mid : line most (amountIn long s) ⟨ls.set t (amountValue long z), amountValue long z :: st, m⟩ =
        some ⟨ls.set t (amountValue long z), (if s = .b64 then .i64 (BitVec.ofNat 64 z.toNat) else .i32 (BitVec.ofNat 32 z.toNat)) :: st, m⟩ := by
      have e : ∀ u, BitVec.ofInt u z = BitVec.ofNat u z.toNat := fun u => by
        conv => lhs; rw [← Int.toNat_of_nonneg h.1]
        exact ofInt_nat _
      have hz64 : z.toNat < 64 := by omega
      unfold amountIn amountValue
      cases long
      · simp only [Bool.false_eq_true, ite_false]
        rw [e]
        by_cases hs : s = .b64
        · rw [ite_eq_left hs, ite_eq_left hs]
          have : (BitVec.ofNat 32 z.toNat).setWidth 64 = BitVec.ofNat 64 z.toNat := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := z.toNat) (b := 2 ^ 32) (by omega)]
          rw [← this]; rfl
        · rw [ite_eq_right hs, ite_eq_right hs]; rfl
      · simp only [ite_true]
        rw [e]
        by_cases hs : s = .b64
        · rw [ite_eq_left hs, ite_eq_left hs]; rfl
        · rw [ite_eq_right hs, ite_eq_right hs]
          have : (BitVec.ofNat 64 z.toNat).setWidth 32 = BitVec.ofNat 32 z.toNat := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := z.toNat) (b := 2 ^ 64) (by omega)]
          rw [← this]; rfl
    rw [mid, Option.bind_some, line_set (by rw [List.length_set]; exact hbs)]
  · rw [ite_eq_right h]
    obtain ⟨v, e, hv⟩ := bool_true (p := decide (¬ (0 ≤ z ∧ z < s.bits))) (decide_eq_true h)
    rw [e] at first
    exact Stops.at_ _ first rfl hv

theorem shiftCheck_plain (left long : Bool) {trap : TrapKind → List Instr} (ht : ∀ e, (trap e).all Instr.open_ = true) (hk : Ir.Soft.shape T k = ⟨laneTy g s, n⟩)
    (hb : (Ir.Soft.shape T kb).n = 1) (hn : 0 < n) (hf : Fits R N n) {r t al ar : Nat} (htf : Free R N t) (hab : R.b ≠ R.a) (hdb : R.b ≠ R.d) {z : Int}
    (ha : Room m pa pd (n * s.bytes) (n * s.bytes)) (hr : ls[r]? = some (amountValue long z)) (hl : Held R N pa w0 pd ls)
    (h1 : -(2 ^ ((if long then 64 else 32) - 1)) ≤ z) (h2 : z < 2 ^ (if long then 64 else 32)) :
    let code := checkCode long r t R.b s (trap .overflow) ++
      [.do_ ((List.range n).flatMap (unLane R (laneLoad g s) (laneStore s) al s.bytes ar s.bytes id (shiftMid R s (shiftOp left g))))]
    let ir := Ir.Soft.lane T (if left then .vecShl else .vecShr) [k, k, kb] [.bits (m.slice pa.toNat (n * s.bytes)), .int z]
    (∃ ls' m' bs w, Held R N pa w pd ls' ∧ run most code ⟨ls, st, m⟩ = some ⟨ls', st, m'⟩ ∧ m.Wrote m' pd.toNat bs ∧ ir = .ok bs) ∨
    (Stops most code ⟨ls, st, m⟩ (trap .overflow) ∧ ir = .error .overflow) := by
  dsimp only
  have hts : t < ls.length := by rw [hl.size]; exact htf.size
  have hbs : R.b < ls.length := by
    rcases Nat.lt_or_ge R.b ls.length with q | q
    · exact q
    · have := hl.b; rw [List.getElem?_eq_none q] at this; cases this
  have chk := check_line (most := most) (st := st) (m := m) (s := s) long (ht .overflow) hr hts hbs h1 h2
  by_cases h : 0 ≤ z ∧ z < s.bits
  · left
    rw [ite_eq_left h] at chk
    rw [shift_same left hk hb _ h.1 h.2]
    have hc : z.toNat = (z % (s.bits : Int)).toNat := by rw [Int.emod_eq_of_lt h.1 h.2]
    have k1 := hl.set htf (amountValue long z)
    have k2 : Held R N pa (if s = .b64 then .i64 (BitVec.ofNat 64 z.toNat) else .i32 (BitVec.ofNat 32 z.toNat)) pd
        ((ls.set t (amountValue long z)).set R.b (if s = .b64 then .i64 (BitVec.ofNat 64 z.toNat) else .i32 (BitVec.ofNat 32 z.toNat))) := by
      refine ⟨by rw [List.length_set]; exact k1.size, ?_, ?_, ?_⟩
      · rw [List.getElem?_set_ne hab]; exact k1.a
      · exact List.getElem?_set_self (by rw [List.length_set]; exact hbs)
      · rw [List.getElem?_set_ne hdb]; exact k1.d
    obtain ⟨ls', m', bs, e1, e2, e3, e4⟩ := shift_plain (most := most) (st := st) (al := al) (ar := ar) left hk hb hf hc rfl ha k2
    exact ⟨ls', m', bs, _, e1, by rw [run_append, chk, Option.bind_some, run_one, e2], e3, e4⟩
  · right
    rw [ite_eq_right h] at chk
    refine ⟨chk.more _, ?_⟩
    have h8 : 8 * (El.int (tyOf g s.bits)).bytes = s.bits := laneTy_bits g s
    have hkI : Ir.Soft.shape T k = ⟨.int (tyOf g s.bits), n⟩ := hk
    exact lane_shift_trap (by cases left <;> simp) hk hkI hb hn _ z (by rw [h8]; exact h)

end

end Wasm.VecIr
