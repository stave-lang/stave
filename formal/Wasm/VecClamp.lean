import Wasm.VecWhen

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes
open Ir (LaneOp TrapKind)
open Ir.Soft (El)

section

variable {R : Regs} {most N n : Nat} {pa pb pd : BitVec 32} {w : Value} {T : Ir.Types} {k kr : Ir.Key} {g : Bool} {s : Shape}
  {ls st : List Value} {m : Memory}

theorem lanes_run {b : Nat} {f : Nat → Nat} {code : Nat → List Part}
    (h : ∀ j, j < n → ∀ ls, Held R N pa w pd ls → ∃ ls', Held R N pa w pd ls' ∧
      run most (code j) ⟨ls, st, m.puts pd.toNat b f j⟩ = some ⟨ls', st, m.puts pd.toNat b f (j + 1)⟩) :
    ∀ k, k ≤ n → ∀ ls, Held R N pa w pd ls → ∃ ls', Held R N pa w pd ls' ∧
      run most ((List.range k).flatMap code) ⟨ls, st, m⟩ = some ⟨ls', st, m.puts pd.toNat b f k⟩
  | 0, _, ls, hl => ⟨ls, hl, rfl⟩
  | k + 1, hk, ls, hl => by
    obtain ⟨l1, h1, e1⟩ := lanes_run h k (by omega) ls hl
    obtain ⟨l2, h2, e2⟩ := h k hk l1 h1
    refine ⟨l2, h2, ?_⟩
    rw [List.range_succ, List.flatMap_append, run_append, e1, Option.bind_some]
    simpa using e2

theorem calc_run {so : StoreOp} {ar b' : Nat} {calc_ : Nat → List Part} {f : Nat → Nat} (hb' : so.bytes = b') (ht : ∀ j, j < n → Free R N (R.t j))
    (hd : pd.toNat + n * b' ≤ m.size)
    (hm : ∀ j, j < n → ∀ ls, Held R N pa w pd ls → ∃ ls' v z, Held R N pa w pd ls' ∧
      run most (calc_ j) ⟨ls, st, m.puts pd.toNat b' f j⟩ = some ⟨ls', v :: st, m.puts pd.toNat b' f j⟩ ∧
      so.number v = some z ∧ z % 256 ^ b' = f j % 256 ^ b') (hl : Held R N pa w pd ls) :
    ∃ ls', Held R N pa w pd ls' ∧
      run most ((List.range n).flatMap fun j => calc_ j ++ [.do_ (laneOut R so ar b' j)]) ⟨ls, st, m⟩ = some ⟨ls', st, m.puts pd.toNat b' f n⟩ := by
  refine lanes_run (fun j hj ls hl => ?_) n (Nat.le_refl n) ls hl
  obtain ⟨l1, v, z, h1, e1, hv, hz⟩ := hm j hj ls hl
  obtain ⟨l2, h2, e2⟩ := laneOut_line (most := most) (st := st) (al := ar) h1 (ht j hj) hb' hj hd hv hz
  exact ⟨l2, h2, by rw [run_append, e1, Option.bind_some, run_one, e2]⟩

def gtOf (g : Bool) : IntRel := if g then .gtS else .gtU

def guard (q : Nat) (r : IntRel) (k : Int) : List Part :=
  [.do_ [.localGet q, .i64Const (BitVec.ofInt 64 k), .intRel .i64 r], .when_ [.i64Const (BitVec.ofInt 64 k), .localSet q]]

theorem set_same {ls : List Value} {q : Nat} {v : Value} (h : ls[q]? = some v) : ls.set q v = ls := by
  obtain ⟨hq, e⟩ := List.getElem?_eq_some_iff.mp h
  rw [← e]; exact List.set_getElem_self hq

theorem guard_run {q : Nat} {r : IntRel} {k : Int} {v : BitVec 64} (hq : ls[q]? = some (.i64 v)) (ps : List Part) :
    run most (guard q r k ++ ps) ⟨ls, st, m⟩ =
      run most ps ⟨ls.set q (.i64 (if r.eval v (BitVec.ofInt 64 k) then BitVec.ofInt 64 k else v)), st, m⟩ := by
  have hs : q < ls.length := (List.getElem?_eq_some_iff.mp hq).1
  show run most (.do_ _ :: .when_ _ :: ps) _ = _
  rw [run_do (c' := ⟨ls, bool (r.eval v (BitVec.ofInt 64 k)) :: st, m⟩) (by rw [line_cons (line_get (c := ⟨ls, st, m⟩) hq)]; rfl)]
  refine run_cons ?_
  cases r.eval v (BitVec.ofInt 64 k) with
  | true =>
    show line most [.i64Const (BitVec.ofInt 64 k), .localSet q] ⟨ls, st, m⟩ = _
    rw [line_cons (c' := ⟨ls, .i64 (BitVec.ofInt 64 k) :: st, m⟩) rfl, line_set hs]; rfl
  | false =>
    show some (Cfg.mk ls st m) = _
    simp only [Bool.false_eq_true, ite_false]
    rw [set_same hq]

def limitCode (q : Nat) (vg : Bool) (hi lo : Option Int) : List Part :=
  hi.elim [] (guard q (gtOf vg)) ++ lo.elim [] (guard q .ltS)

def InView (vg : Bool) (z : Int) : Prop := (tyOf vg 64).lo ≤ z ∧ z ≤ (tyOf vg 64).hi

theorem num_view {vg : Bool} {z : Int} (h : InView vg z) : num vg (BitVec.ofInt 64 z) = z := num_ofInt (by decide) vg h.1 h.2

theorem limit_run {t : Ir.IT} {vg : Bool} {z : Int} {hi lo : Option Int} {q : Nat} (hq : ls[q]? = some (.i64 (BitVec.ofInt 64 z))) (hz : InView vg z)
    (h1 : hi = some t.hi ∧ InView vg t.hi ∨ hi = none ∧ z ≤ t.hi) (h2 : lo = some t.lo ∧ vg = true ∧ InView vg t.lo ∨ lo = none ∧ t.lo ≤ z)
    (ht : t.lo ≤ t.hi) (ps : List Part) :
    run most (limitCode q vg hi lo ++ ps) ⟨ls, st, m⟩ = run most ps ⟨ls.set q (.i64 (BitVec.ofInt 64 (t.clamp z))), st, m⟩ := by
  have hs : q < ls.length := (List.getElem?_eq_some_iff.mp hq).1
  have k1 : ∀ ps, run most (hi.elim [] (guard q (gtOf vg)) ++ ps) ⟨ls, st, m⟩ =
      run most ps ⟨ls.set q (.i64 (BitVec.ofInt 64 (min t.hi z))), st, m⟩ := by
    intro ps
    rcases h1 with ⟨rfl, hh⟩ | ⟨rfl, hh⟩
    · rw [Option.elim_some, guard_run hq]
      have e : (gtOf vg).eval (BitVec.ofInt 64 z) (BitVec.ofInt 64 t.hi) = decide (t.hi < z) := by
        rw [rel_num vg (o := .gt) (by cases vg <;> rfl), num_view hz, num_view hh]
      rw [e]
      by_cases h : t.hi < z
      · rw [ite_eq_left (decide_eq_true h), Int.min_eq_left (Int.le_of_lt h)]
      · rw [ite_eq_right (by simpa using h), Int.min_eq_right (by omega)]
    · rw [Int.min_eq_right hh, set_same hq]; rfl
  unfold limitCode
  rw [List.append_assoc, k1]
  have hv : InView vg (min t.hi z) := by
    refine ⟨?_, Int.le_trans (Int.min_le_right _ _) hz.2⟩
    rcases h1 with ⟨_, hh⟩ | ⟨_, hh⟩
    · have := hh.1; have := hz.1; omega
    · have := hz.1; omega
  have hq' : (ls.set q (.i64 (BitVec.ofInt 64 (min t.hi z))))[q]? = some (.i64 (BitVec.ofInt 64 (min t.hi z))) := by rw [List.getElem?_set_self hs]
  rcases h2 with ⟨rfl, rfl, hh⟩ | ⟨rfl, hh⟩
  · rw [Option.elim_some, guard_run hq', List.set_set]
    have e : IntRel.ltS.eval (BitVec.ofInt 64 (min t.hi z)) (BitVec.ofInt 64 t.lo) = decide (min t.hi z < t.lo) := by
      rw [rel_num true (o := .lt) (r := .ltS) rfl, num_view hv, num_view hh]
    rw [e]
    by_cases h : min t.hi z < t.lo
    · rw [ite_eq_left (decide_eq_true h), Ir.IT.clamp, Int.max_eq_left (Int.le_of_lt h)]
    · rw [ite_eq_right (by simpa using h), Ir.IT.clamp, Int.max_eq_right (by omega)]
  · rw [Ir.IT.clamp, Int.max_eq_right (by omega)]; rfl

theorem word_line (g : Bool) (s : Shape) (x : Nat) : line most (if s = .b64 then [] else [.cvt (if g then .extendS else .extendU)]) ⟨ls, (laneLoad g s).value x :: st, m⟩ =
    some ⟨ls, .i64 (BitVec.ofInt 64 (num g (BitVec.ofNat s.bits x))) :: st, m⟩ := by
  by_cases hs : s = .b64
  · subst hs
    rw [ite_eq_left rfl, laneLoad_word]
    have h : lift g 64 64 x = BitVec.ofInt 64 (num g (BitVec.ofNat Shape.b64.bits x)) := lift_num (s := .b64) (by decide) g x
    rw [h]; rfl
  · have h32 : s.bits ≤ 32 := by cases s <;> first | exact absurd rfl hs | decide
    rw [ite_eq_right hs, laneLoad_value g s hs]
    have e : Vec.ext g 64 (lift g 32 s.bits x) = BitVec.ofInt 64 (num g (BitVec.ofNat s.bits x)) := by
      rw [ext_ofInt g 64 _ (.inr (by decide)), lift, num_lift (by decide) h32]
    rw [← e]
    cases g <;> rfl

def lowCode (g : Bool) (s : Shape) : List Instr :=
  match s, g with
  | .b64, _ => []
  | .b32, _ => [.cvt .wrap]
  | .b16, true => [.cvt .wrap, .cvt .ext16]
  | .b8, true => [.cvt .wrap, .cvt .ext8]
  | .b16, false => [.cvt .wrap, .i32Const 0xffff, .intBin .i32 .and]
  | .b8, false => [.cvt .wrap, .i32Const 0xff, .intBin .i32 .and]

theorem two_low (v : BitVec 64) {k : Nat} (hk : k ≤ 32) : (v.setWidth 32).toNat % 2 ^ k = (v.setWidth k).toNat := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hk)]

theorem and_mod (v : BitVec 64) (k : Nat) (hk : k ≤ 32) : (v.setWidth 32 &&& BitVec.ofNat 32 (2 ^ k - 1)).toNat % 2 ^ k = (v.setWidth k).toNat := by
  have h1 : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hk
  have h2 := Nat.two_pow_pos k
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 2 ^ k - 1 < 2 ^ 32 by omega), Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod, two_low v hk]

theorem ext_mod (v : BitVec 64) (k : Nat) (hk : k ≤ 32) : (((v.setWidth 32).setWidth k).signExtend 32).toNat % 2 ^ k = (v.setWidth k).toNat := by
  refine low_same _ _ ?_
  show (BitVec.ofInt 32 ((v.setWidth 32).setWidth k).toInt).setWidth k = _
  rw [low_ofInt hk, BitVec.ofInt_toInt]
  exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, two_low v hk])

theorem low_line (g : Bool) (s : Shape) (v : BitVec 64) : ∃ r z, line most (lowCode g s) ⟨ls, .i64 v :: st, m⟩ = some ⟨ls, r :: st, m⟩ ∧
    (laneStore s).number r = some z ∧ z % 256 ^ s.bytes = (v.setWidth s.bits).toNat := by
  cases s
  · cases g
    · refine ⟨_, _, rfl, rfl, ?_⟩
      exact and_mod v 8 (by decide)
    · refine ⟨_, _, rfl, rfl, ?_⟩
      exact ext_mod v 8 (by decide)
  · cases g
    · refine ⟨_, _, rfl, rfl, ?_⟩
      exact and_mod v 16 (by decide)
    · refine ⟨_, _, rfl, rfl, ?_⟩
      exact ext_mod v 16 (by decide)
  · refine ⟨_, _, rfl, rfl, ?_⟩
    show (v.setWidth 32).toNat % 4294967296 = _
    exact Nat.mod_eq_of_lt (BitVec.isLt _)
  · refine ⟨_, _, rfl, rfl, ?_⟩
    show v.toNat % 18446744073709551616 = _
    rw [BitVec.toNat_setWidth]; rfl

end

end Wasm.VecIr
