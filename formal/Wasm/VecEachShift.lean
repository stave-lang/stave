import Wasm.VecDivLane

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes
open Ir (LaneOp TrapKind)
open Ir.Soft (El)

section

variable {R : Regs} {most N n : Nat} {pa pb pd : BitVec 32} {w : Value} {T : Ir.Types} {k kr kb : Ir.Key} {g ga gb : Bool} {s : Shape}
  {ls st : List Value} {m : Memory}

def constIn (R : Regs) (g : Bool) (s : Shape) (al : Nat) (c : Int) (j : Nat) : List Instr :=
  (laneIn R.a (laneLoad g s) al s.bytes j ++ [.localSet (R.x j)]) ++ [constI s c, .localSet (R.y j)]

theorem const_brings (hf : Fits R N n) (ha : Room m pa pd (n * s.bytes) (n * s.bytes)) {j al : Nat} (hj : j < n) (c : BitVec s.bits) :
    Brings R most N pa w pd m st s g g (cell s.bytes (m.slice pa.toNat (n * s.bytes))) (fun _ => c.toNat) (constIn R g s al (num g c) j) j := by
  intro f ls hl
  have hv : ∃ v, v = (laneLoad g s).value c.toNat ∧ ∀ (ls st : List Value) (m : Memory), line most [constI s (num g c)] ⟨ls, st, m⟩ = some ⟨ls, v :: st, m⟩ := by
    obtain ⟨u, mk, W, hc, _⟩ := wide_constI (most := most) s
    refine ⟨_, ?_, hc _⟩
    rw [W.load, lift_num W.low g, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨v, rfl, hv⟩ := hv
  have k1 := hl.set (hf.x j hj) ((laneLoad g s).value (cell s.bytes (m.slice pa.toNat (n * s.bytes)) j))
  have k2 := k1.set (hf.y j hj) ((laneLoad g s).value c.toNat)
  have sx : R.x j < ls.length := by rw [hl.size]; exact (hf.x j hj).size
  have sy : R.y j < (ls.set (R.x j) ((laneLoad g s).value (cell s.bytes (m.slice pa.toNat (n * s.bytes)) j))).length := by rw [k1.size]; exact (hf.y j hj).size
  refine ⟨_, k2, ?_, by rw [List.getElem?_set_ne (hf.xy j hj).symm, List.getElem?_set_self sx], by rw [List.getElem?_set_self sy]⟩
  unfold constIn
  rw [line_append, line_append, laneIn_line hl.a (laneLoad_bytes g s) hj ha.a (ha.apart.part (Nat.le_of_lt hj)), Option.bind_some, line_set sx, Option.bind_some,
    line_cons (hv _ _ _), line_set sy]

theorem lane_divConst (hk : Ir.Soft.shape T k = ⟨laneTy g s, n⟩) (a : List UInt8) (c : Int) :
    Ir.Soft.lane T .vecDivConst [k, k, kb] [.bits a, .int c] =
      ((List.range n).mapM fun i => Ir.Soft.arith (laneTy g s) .div (cell s.bytes a i) (BitVec.ofInt s.bits c).toNat).map fun l => l.flatMap (Ir.bytes s.bytes) := by
  have hr : (tyOf g s.bits).rep c = (BitVec.ofInt s.bits c).toNat := rep_eq g c
  simp only [Ir.Soft.lane, List.headD_cons, List.getD_cons_zero, List.getD_cons_succ, hk, lanes_cell, List.mapM_map, laneTy_bytes, pack_lane, Ir.Val.toInt]
  rw [← hr]; rfl

theorem divConst_plain {trap : TrapKind → List Instr} (ht : ∀ e, (trap e).all Instr.open_ = true) (hk : Ir.Soft.shape T k = ⟨laneTy g s, n⟩) (hf : Fits R N n) {al ar : Nat}
    (ha : Room m pa pd (n * s.bytes) (n * s.bytes)) (hl : Held R N pa w pd ls) (c : Int) :
    let code := (List.range n).flatMap fun j => (.do_ (constIn R g s al (num g (BitVec.ofInt s.bits c)) j) :: divCode R s g trap j) ++ [.do_ (laneOut R (laneStore s) ar s.bytes j)]
    let ir := Ir.Soft.lane T .vecDivConst [k, k, kb] [.bits (m.slice pa.toNat (n * s.bytes)), .int c]
    (∃ ls' m' bs, Held R N pa w pd ls' ∧ run most code ⟨ls, st, m⟩ = some ⟨ls', st, m'⟩ ∧ m.Wrote m' pd.toNat bs ∧ ir = .ok bs) ∨
    ∃ e, Stops most code ⟨ls, st, m⟩ (trap e) ∧ ir = .error e := by
  dsimp only
  rw [lane_divConst hk]
  rcases guarded_of (w := w) (most := most) (st := st) (ar := ar) (trap := trap) hf ha.d (fun j hj => const_brings (al := al) hf ha hj (BitVec.ofInt s.bits c)) hl
    (fun j hj => by
      have q := div_lane (most := most) (R := R) (s := s) (g := g) ht j (cell s.bytes (m.slice pa.toNat (n * s.bytes)) j) (BitVec.ofInt s.bits c).toNat
      rw [cell_word, BitVec.ofNat_toNat, BitVec.setWidth_eq] at q
      exact q) with ⟨ls', m', bs, h1, h2, h3, h4⟩ | ⟨e, h1, h2⟩
  · exact .inl ⟨ls', m', bs, h1, h2, h3, h4⟩
  · exact .inr ⟨e, h1, by rw [h2]; rfl⟩

def eachCode (R : Regs) (s : Shape) (left g : Bool) (trap : TrapKind → List Instr) (j : Nat) : List Part :=
  [.do_ [.localGet (R.y j), constI s s.bits, .intRel (wordTy s) .geU], .when_ (trap .overflow),
    .do_ [.localGet (R.x j), .localGet (R.y j), .intBin (wordTy s) (shiftOp left g)]]

theorem amount_some (g : Bool) (y : BitVec s.bits) : (tyOf g s.bits).amount (num g y) = if y.toNat < s.bits then some y.toNat else none := by
  have hb : s.bits ≤ 2 ^ (s.bits - 1) := by cases s <;> decide
  have hy := y.isLt
  have hh : 2 * 2 ^ (s.bits - 1) = 2 ^ s.bits := by cases s <;> decide
  unfold Ir.IT.amount
  by_cases h : y.toNat < s.bits
  · have e : num g y = y.toNat := by
      cases g
      · rfl
      · show y.toInt = _
        rw [BitVec.toInt_eq_toNat_of_lt (by omega)]
    rw [e, ite_eq_left h, ite_eq_left ⟨Int.natCast_nonneg _, by exact_mod_cast h⟩]; rfl
  · rw [ite_eq_right h, ite_eq_right]
    rintro ⟨h1, h2⟩
    cases g
    · have h2' : ((y.toNat : Nat) : Int) < ((s.bits : Nat) : Int) := h2
      exact h (Int.ofNat_lt.mp h2')
    · have h1' : 0 ≤ y.toInt := h1
      have h2' : y.toInt < s.bits := h2
      rw [BitVec.toInt_eq_toNat_cond] at h1' h2'
      split at h1' <;> omega

theorem arith_each (left g : Bool) (x y : BitVec s.bits) : Ir.Soft.arith (laneTy g s) (if left then .shl else .shr) x.toNat y.toNat =
    if y.toNat < s.bits then .ok (if left then x <<< y.toNat else if g then x.sshiftRight y.toNat else x >>> y.toNat).toNat else .error .overflow := by
  have key : Ir.Soft.arith (.int (tyOf g s.bits)) (if left then .shl else .shr) x.toNat y.toNat =
      match (match (tyOf g s.bits).amount (num g y) with
        | some k => Ir.Res.ok (if left then (tyOf g s.bits).wrap (num g x * 2 ^ k) else num g x / 2 ^ k)
        | none => .trap .overflow) with
      | .ok z => .ok ((tyOf g s.bits).rep z)
      | .trap k => .error k := by
    simp only [Ir.Soft.arith]
    rw [wrap_num s.pos, wrap_num s.pos]
    cases left <;> (simp only [Bool.false_eq_true, ite_false, ite_true, Ir.Arith.run]; cases (tyOf g s.bits).amount (num g y) <;> rfl)
  rw [show laneTy g s = .int (tyOf g s.bits) from rfl, key, amount_some]
  by_cases h : y.toNat < s.bits
  · rw [ite_eq_left h, ite_eq_left h]
    dsimp only
    rw [rep_eq]
    refine congrArg _ (congrArg _ ?_)
    cases left
    · simp only [Bool.false_eq_true, ite_false]; exact shr_ofInt g x _
    · simp only [ite_true, ofInt_wrap]; exact shl_ofInt g x _
  · rw [ite_eq_right h, ite_eq_right h]

theorem shift_low {u : Nat} (hp : 0 < u) (hu : s.bits ≤ u) (left g : Bool) (x : BitVec s.bits) (c : Nat) :
    (if left then Vec.ext g u x <<< c else if g then (Vec.ext g u x).sshiftRight c else Vec.ext g u x >>> c).setWidth s.bits =
      if left then x <<< c else if g then x.sshiftRight c else x >>> c := by
  have hv : num g (Vec.ext g u x) = num g x := num_lift hp hu g x
  cases left
  · simp only [Bool.false_eq_true, ite_false]
    have h := shr_ofInt g (Vec.ext g u x) c
    rw [hv] at h
    have h2 := congrArg (fun v => BitVec.setWidth s.bits v) h
    simp only [low_ofInt hu, shr_ofInt] at h2
    exact h2.symm
  · simp only [ite_true]
    have h := shl_ofInt g (Vec.ext g u x) c
    rw [hv] at h
    rw [← h, low_ofInt hu, shl_ofInt]

theorem shiftOp_eval {u : Nat} (left g : Bool) (x y : BitVec u) (h : y.toNat < u) :
    (shiftOp left g).eval x y = .ok (if left then x <<< y.toNat else if g then x.sshiftRight y.toNat else x >>> y.toNat) := by
  have e : y.toNat % u = y.toNat := Nat.mod_eq_of_lt h
  cases left <;> cases g <;> simp only [shiftOp, Bool.false_eq_true, ite_false, ite_true, IntBin.eval, e]

theorem each_lane {trap : TrapKind → List Instr} (ht : ∀ e, (trap e).all Instr.open_ = true) (left : Bool) (j a b : Nat) :
    Lane2 most s R j g false a b trap (eachCode R s left g trap j)
      (Ir.Soft.arith (laneTy g s) (if left then .shl else .shr) (BitVec.ofNat s.bits a).toNat (BitVec.ofNat s.bits b).toNat) := by
  intro ls st m hx hy
  obtain ⟨u, mk, W, hc, _⟩ := wide_constI (most := most) s
  have hp := W.pos
  have hu := W.low
  rw [W.load] at hx hy
  have hY : (lift false u s.bits b).toNat = (BitVec.ofNat s.bits b).toNat := by
    show (BitVec.setWidth u (BitVec.ofNat s.bits b)).toNat = _
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) hu))]
  have hbu : s.bits < 2 ^ u := Nat.lt_of_le_of_lt hu Nat.lt_two_pow_self
  rw [arith_each]
  have first : line most [.localGet (R.y j), constI s s.bits, .intRel (wordTy s) .geU] ⟨ls, st, m⟩ =
      some ⟨ls, bool (decide (s.bits ≤ (BitVec.ofNat s.bits b).toNat)) :: st, m⟩ := by
    have e : IntRel.geU.eval (lift false u s.bits b) (BitVec.ofInt u (s.bits : Int)) = decide (s.bits ≤ (BitVec.ofNat s.bits b).toNat) := by
      rw [rel_num false (o := .ge) (r := .geU) rfl, ofInt_nat]
      show decide (((BitVec.ofNat u s.bits).toNat : Int) ≤ ((lift false u s.bits b).toNat : Int)) = _
      rw [hY, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbu]
      exact decide_eq_decide.mpr Int.ofNat_le
    rw [line_cons (line_get (c := ⟨ls, st, m⟩) hy), line_cons (hc _ _ _ _), ← e]
    exact line_do rfl (W.rel most _ _ _ _ m)
  by_cases h : (BitVec.ofNat s.bits b).toNat < s.bits
  · rw [ite_eq_left h]
    rw [decide_eq_false (by omega)] at first
    refine ⟨mk (if left then lift g u s.bits a <<< (lift false u s.bits b).toNat else if g then (lift g u s.bits a).sshiftRight (lift false u s.bits b).toNat
      else lift g u s.bits a >>> (lift false u s.bits b).toNat), _, ?_, W.store _, ?_⟩
    · unfold eachCode
      rw [run_pass first (ht _), run_one, line_cons (line_get (c := ⟨ls, st, m⟩) hx), line_cons (line_get (c := ⟨ls, _, m⟩) hy)]
      exact line_do rfl (W.bin most _ _ _ _ st m (shiftOp_eval left g _ _ (by rw [hY]; omega)))
    · rw [octet_pow, Nat.mod_eq_of_lt (BitVec.isLt _), hY]
      exact low_same _ _ (shift_low hp hu left g _ _)
  · rw [ite_eq_right h]
    obtain ⟨v, e, hv⟩ := bool_true (p := decide (s.bits ≤ (BitVec.ofNat s.bits b).toNat)) (decide_eq_true (by omega))
    rw [e] at first
    exact Stops.at_ _ first rfl hv

theorem lane_shiftEach (left : Bool) (hn : n ≠ 1) (hk : Ir.Soft.shape T k = ⟨laneTy g s, n⟩) (a b : List UInt8) :
    Ir.Soft.lane T (if left then .vecShl else .vecShr) [k, k, k] [.bits a, .bits b] =
      ((List.range n).mapM fun i => Ir.Soft.arith (laneTy g s) (if left then .shl else .shr) (cell s.bytes a i) (cell s.bytes b i)).map fun l => l.flatMap (Ir.bytes s.bytes) := by
  have key : ∀ F G : Nat → Except TrapKind Nat, (∀ i, i < n → F i = G i) → (List.range n).mapM F = (List.range n).mapM G := by
    intro F G h
    have : ∀ l : List Nat, (∀ i, i ∈ l → i < n) → l.mapM F = l.mapM G := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons x l ih =>
        intro hl
        rw [List.mapM_cons, List.mapM_cons, h x (hl x (by simp)), ih fun i hi => hl i (by simp [hi])]
    exact this _ fun i hi => List.mem_range.mp hi
  cases left
  all_goals
    simp only [Bool.false_eq_true, ite_false, ite_true, Ir.Soft.lane, List.headD_cons, List.getD_cons_zero, List.getD_cons_succ, hk, lanes_cell, zipIdx_range, List.mapM_map,
      hn, decide_false, Bool.false_and, laneTy_bytes, pack_lane]
    refine congrArg _ (key _ _ fun i hi => ?_)
    simp only [Function.comp]
    rw [getD_range hi]

theorem shiftEach_plain (left : Bool) {trap : TrapKind → List Instr} (ht : ∀ e, (trap e).all Instr.open_ = true) (hn : n ≠ 1) (hk : Ir.Soft.shape T k = ⟨laneTy g s, n⟩)
    (hf : Fits R N n) {al ar : Nat} (ha : Room m pa pd (n * s.bytes) (n * s.bytes)) (hb : Room m pb pd (n * s.bytes) (n * s.bytes)) (hl : Held R N pa (.i32 pb) pd ls) :
    let code := (List.range n).flatMap fun j => (.do_ (twoIn R g false s al j) :: eachCode R s left g trap j) ++ [.do_ (laneOut R (laneStore s) ar s.bytes j)]
    let ir := Ir.Soft.lane T (if left then .vecShl else .vecShr) [k, k, k] [.bits (m.slice pa.toNat (n * s.bytes)), .bits (m.slice pb.toNat (n * s.bytes))]
    (∃ ls' m' bs, Held R N pa (.i32 pb) pd ls' ∧ run most code ⟨ls, st, m⟩ = some ⟨ls', st, m'⟩ ∧ m.Wrote m' pd.toNat bs ∧ ir = .ok bs) ∨
    ∃ e, Stops most code ⟨ls, st, m⟩ (trap e) ∧ ir = .error e := by
  dsimp only
  rw [lane_shiftEach left hn hk]
  rcases guarded_of (w := .i32 pb) (most := most) (st := st) (ar := ar) (trap := trap) hf ha.d (fun j hj => two_brings (al := al) hf ha hb hj) hl
    (fun j hj => by
      have q := each_lane (most := most) (R := R) (s := s) (g := g) ht left j (cell s.bytes (m.slice pa.toNat (n * s.bytes)) j) (cell s.bytes (m.slice pb.toNat (n * s.bytes)) j)
      rw [cell_word, cell_word] at q
      exact q) with ⟨ls', m', bs, h1, h2, h3, h4⟩ | ⟨e, h1, h2⟩
  · exact .inl ⟨ls', m', bs, h1, h2, h3, h4⟩
  · exact .inr ⟨e, h1, by rw [h2]; rfl⟩

end

end Wasm.VecIr
