import Wasm.VecDiv

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes
open Ir (LaneOp TrapKind)
open Ir.Soft (El)

section

variable {R : Regs} {most N n : Nat} {pa pb pd : BitVec 32} {w : Value} {T : Ir.Types} {k kr kb : Ir.Key} {g ga gb : Bool} {s : Shape}
  {ls st : List Value} {m : Memory}

def constI (s : Shape) (z : Int) : Instr := if s = .b64 then .i64Const (BitVec.ofInt 64 z) else .i32Const (BitVec.ofInt 32 z)

theorem wide_constI (s : Shape) : ∃ u mk, Wide s u mk ∧ (∀ (z : Int) (ls st : List Value) (m : Memory),
      line most [constI s z] ⟨ls, st, m⟩ = some ⟨ls, mk (BitVec.ofInt u z) :: st, m⟩) ∧
    ∀ (a : BitVec u) (ls st : List Value) (m : Memory), line most [.eqz (wordTy s)] ⟨ls, mk a :: st, m⟩ = some ⟨ls, bool (a == 0) :: st, m⟩ := by
  by_cases hs : s = .b64
  · subst hs; exact ⟨64, .i64, wide64, fun z ls st m => rfl, fun a ls st m => rfl⟩
  · refine ⟨32, .i32, wide32 hs, fun z ls st m => ?_, fun a ls st m => ?_⟩
    · unfold constI; rw [ite_eq_right hs]; rfl
    · unfold wordTy; rw [ite_eq_right hs]; rfl

theorem num_in {u : Nat} (hp : 0 < u) (hu : s.bits ≤ u) (g : Bool) {z : Int} (h1 : (tyOf g s.bits).lo ≤ z) (h2 : z ≤ (tyOf g s.bits).hi) :
    num g (BitVec.ofInt u z) = z := by
  have e := num_ofInt s.pos g h1 h2
  have k := num_lift hp hu g (BitVec.ofInt s.bits z)
  rw [ext_ofInt g u _ (.inr hu), e] at k
  exact k

theorem bools (p q : Bool) : line most [.intBin .i32 .and] ⟨ls, bool q :: bool p :: st, m⟩ = some ⟨ls, bool (p && q) :: st, m⟩ := by
  cases p <;> cases q <;> rfl

def divCode (R : Regs) (s : Shape) (g : Bool) (trap : TrapKind → List Instr) (j : Nat) : List Part :=
  .do_ [.localGet (R.y j), .eqz (wordTy s)] :: .when_ (trap .divByZero) ::
  ((if g then [.do_ [.localGet (R.y j), constI s (-1), .intRel (wordTy s) .eq, .localGet (R.x j), constI s (tyOf g s.bits).lo, .intRel (wordTy s) .eq, .intBin .i32 .and],
    .when_ (trap .overflow)] else []) ++ [.do_ [.localGet (R.x j), .localGet (R.y j), .intBin (wordTy s) (if g then .divS else .divU)]])

theorem bool_true {p : Bool} (h : p = true) : ∃ v : BitVec 32, bool p = .i32 v ∧ v ≠ 0 := by subst h; exact ⟨1, rfl, by decide⟩

theorem run_pass {xs : List Instr} {is : List Instr} {ps : List Part} (h : line most xs ⟨ls, st, m⟩ = some ⟨ls, bool false :: st, m⟩) (ha : is.all Instr.open_ = true) :
    run most (.do_ xs :: .when_ is :: ps) ⟨ls, st, m⟩ = run most ps ⟨ls, st, m⟩ := run_two (d := ⟨ls, st, m⟩) h rfl ha ps

theorem div_lane {trap : TrapKind → List Instr} (ht : ∀ e, (trap e).all Instr.open_ = true) (j a b : Nat) :
    Lane2 most s R j g g a b trap (divCode R s g trap j) (Ir.Soft.arith (laneTy g s) .div (BitVec.ofNat s.bits a).toNat (BitVec.ofNat s.bits b).toNat) := by
  intro ls st m hx hy
  obtain ⟨u, mk, W, hc, hz⟩ := wide_constI (most := most) s
  have hp := W.pos
  have hu := W.low
  rw [W.load] at hx hy
  have eX : lift g u s.bits a = BitVec.ofInt u (num g (BitVec.ofNat s.bits a)) := lift_num hu g a
  have eY : lift g u s.bits b = BitVec.ofInt u (num g (BitVec.ofNat s.bits b)) := lift_num hu g b
  have nX : num g (lift g u s.bits a) = num g (BitVec.ofNat s.bits a) := num_lift hp hu g _
  have nY : num g (lift g u s.bits b) = num g (BitVec.ofNat s.bits b) := num_lift hp hu g _
  have rX := num_range s.pos g (BitVec.ofNat s.bits a)
  generalize hXg : lift g u s.bits a = X at *
  generalize hYg : lift g u s.bits b = Y at *
  generalize BitVec.ofNat s.bits a = x at *
  generalize BitVec.ofNat s.bits b = y at *
  have zero : num g (0 : BitVec u) = 0 := by cases g <;> simp [num]
  have hY0 : (Y == 0) = decide (num g y = 0) := by
    by_cases h : num g y = 0
    · rw [h] at eY; rw [eY, decide_eq_true h]; simp
    · rw [decide_eq_false h, beq_eq_false_iff_ne]
      intro e; apply h; rw [← nY, e, zero]
  rw [show laneTy g s = .int (tyOf g s.bits) from rfl, arith_div s.pos]
  have first : line most [.localGet (R.y j), .eqz (wordTy s)] ⟨ls, st, m⟩ = some ⟨ls, bool (Y == 0) :: st, m⟩ := by
    rw [line_cons (line_get (c := ⟨ls, st, m⟩) hy)]; exact hz _ _ _ _
  by_cases h0 : num g y = 0
  · rw [ite_eq_left h0]
    obtain ⟨v, e, hv⟩ := bool_true (p := (Y == 0)) (by rw [hY0, decide_eq_true h0])
    rw [e] at first
    exact Stops.at_ _ first rfl hv
  rw [ite_eq_right h0]
  have hY0' : (Y == 0) = false := by rw [hY0, decide_eq_false h0]
  rw [hY0'] at first
  have hYn : Y ≠ 0 := by simpa using hY0'
  have second : g = true → line most [.localGet (R.y j), constI s (-1), .intRel (wordTy s) .eq, .localGet (R.x j), constI s (tyOf g s.bits).lo, .intRel (wordTy s) .eq, .intBin .i32 .and]
      ⟨ls, st, m⟩ = some ⟨ls, bool (decide (num g y = -1) && decide (num g x = (tyOf g s.bits).lo)) :: st, m⟩ := by
    intro hg
    have h1 : (tyOf g s.bits).lo ≤ -1 := by subst hg; cases s <;> decide
    have h2 := hi_zero g s.bits
    have e1 : IntRel.eq.eval Y (BitVec.ofInt u (-1)) = decide (num g y = -1) := by
      rw [rel_num g (o := .eq) (r := .eq) rfl, nY, num_in hp hu g h1 (by omega)]
    have e2 : IntRel.eq.eval X (BitVec.ofInt u (tyOf g s.bits).lo) = decide (num g x = (tyOf g s.bits).lo) := by
      rw [rel_num g (o := .eq) (r := .eq) rfl, nX, num_in hp hu g (Int.le_refl _) (lo_hi s g)]
    rw [line_cons (line_get (c := ⟨ls, st, m⟩) hy), line_cons (hc _ _ _ _), line_cons (line_do rfl (W.rel most _ _ _ _ m)), line_cons (line_get (c := ⟨ls, _, m⟩) hx),
      line_cons (hc _ _ _ _), line_cons (line_do rfl (W.rel most _ _ _ _ m)), e1, e2, bools]
  have last : ¬ (g = true ∧ num g y = -1 ∧ num g x = (tyOf g s.bits).lo) → ∃ v z', run most [.do_ [.localGet (R.x j), .localGet (R.y j), .intBin (wordTy s) (if g then .divS else .divU)]]
      ⟨ls, st, m⟩ = some ⟨ls, v :: st, m⟩ ∧ (laneStore s).number v = some z' ∧
      z' % 256 ^ s.bytes = (BitVec.ofInt s.bits ((num g x).tdiv (num g y))).toNat % 256 ^ s.bytes := by
    intro h
    have hev := div_eval g X Y hYn (by
      rintro ⟨rfl, h1, h2⟩
      apply h
      refine ⟨rfl, ?_, ?_⟩
      · rw [← nY, h2]
        show (BitVec.allOnes u).toInt = -1
        rw [BitVec.toInt_allOnes]; simp [hp]
      · have h3 : num true X = -(2 ^ (u - 1)) := by
          rw [h1]
          show (BitVec.intMin u).toInt = _
          rw [BitVec.toInt_intMin_of_pos hp]
        have h4 : (2 : Int) ^ (s.bits - 1) ≤ 2 ^ (u - 1) := by exact_mod_cast Nat.pow_le_pow_right (n := 2) (by decide) (by omega)
        have h5 : (tyOf true s.bits).lo = -(2 ^ (s.bits - 1)) := rfl
        rw [← nX, h3]
        have := rX.1
        rw [← nX, h3] at this
        omega)
    refine ⟨mk (BitVec.ofInt u ((num g X).tdiv (num g Y))), _, ?_, W.store _, ?_⟩
    · rw [run_one, line_cons (line_get (c := ⟨ls, st, m⟩) hx), line_cons (line_get (c := ⟨ls, _, m⟩) hy)]
      exact line_do rfl (W.bin most _ _ _ _ st m hev)
    · rw [octet_pow, Nat.mod_eq_of_lt (BitVec.isLt _)]
      exact low_same _ _ (by rw [low_ofInt hu, nX, nY])
  by_cases h : g = true ∧ num g y = -1 ∧ num g x = (tyOf g s.bits).lo
  · rw [ite_eq_left h]
    obtain ⟨v, e, hv⟩ := bool_true (p := decide (num g y = -1) && decide (num g x = (tyOf g s.bits).lo)) (by rw [decide_eq_true h.2.1, decide_eq_true h.2.2]; rfl)
    have q := second h.1
    rw [e] at q
    refine Stops.after (xs := [.do_ _, .when_ _]) (run_pass first (ht _)) ?_
    rw [ite_eq_left h.1]
    exact Stops.at_ _ q rfl hv
  · rw [ite_eq_right h]
    obtain ⟨v, z', e1, e2, e3⟩ := last h
    refine ⟨v, z', ?_, e2, e3⟩
    unfold divCode
    rw [run_pass first (ht _)]
    by_cases hg : g = true
    · rw [ite_eq_left hg]
      have q := second hg
      have hb : (decide (num g y = -1) && decide (num g x = (tyOf g s.bits).lo)) = false := by
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
        by_cases h1 : num g y = -1
        · exact .inr fun h2 => h ⟨hg, h1, h2⟩
        · exact .inl h1
      rw [hb] at q
      exact (run_pass q (ht _)).trans e1
    · rw [ite_eq_right hg]; exact e1

theorem pack_lane (g : Bool) (s : Shape) (n : Nat) : Ir.Soft.pack ⟨laneTy g s, n⟩ = fun l => l.flatMap (Ir.bytes s.bytes) := by
  funext l
  show l.flatMap (Ir.bytes (laneTy g s).bytes) = _
  rw [laneTy_bytes]

theorem lane_divLanes (hk : Ir.Soft.shape T k = ⟨laneTy g s, n⟩) (a b : List UInt8) :
    Ir.Soft.lane T .vecDivLanes [k, k, k] [.bits a, .bits b] =
      ((List.range n).mapM fun i => Ir.Soft.arith (laneTy g s) .div (cell s.bytes a i) (cell s.bytes b i)).map fun l => l.flatMap (Ir.bytes s.bytes) := by
  simp only [Ir.Soft.lane, List.headD_cons, List.getD_cons_zero, List.getD_cons_succ, hk, lanes_cell, List.zip, zip_range, List.mapM_map, laneTy_bytes, pack_lane]
  rfl

theorem divLanes_plain {trap : TrapKind → List Instr} (ht : ∀ e, (trap e).all Instr.open_ = true) (hk : Ir.Soft.shape T k = ⟨laneTy g s, n⟩) (hf : Fits R N n) {al ar : Nat}
    (ha : Room m pa pd (n * s.bytes) (n * s.bytes)) (hb : Room m pb pd (n * s.bytes) (n * s.bytes)) (hl : Held R N pa (.i32 pb) pd ls) :
    let code := (List.range n).flatMap fun j => (.do_ (twoIn R g g s al j) :: divCode R s g trap j) ++ [.do_ (laneOut R (laneStore s) ar s.bytes j)]
    let ir := Ir.Soft.lane T .vecDivLanes [k, k, k] [.bits (m.slice pa.toNat (n * s.bytes)), .bits (m.slice pb.toNat (n * s.bytes))]
    (∃ ls' m' bs, Held R N pa (.i32 pb) pd ls' ∧ run most code ⟨ls, st, m⟩ = some ⟨ls', st, m'⟩ ∧ m.Wrote m' pd.toNat bs ∧ ir = .ok bs) ∨
    ∃ e, Stops most code ⟨ls, st, m⟩ (trap e) ∧ ir = .error e := by
  dsimp only
  rw [lane_divLanes hk]
  rcases guarded_of (w := .i32 pb) (most := most) (st := st) (ar := ar) (trap := trap) hf ha.d (fun j hj => two_brings (al := al) hf ha hb hj) hl
    (fun j hj => by
      have q := div_lane (most := most) (R := R) (s := s) (g := g) ht j (cell s.bytes (m.slice pa.toNat (n * s.bytes)) j) (cell s.bytes (m.slice pb.toNat (n * s.bytes)) j)
      rw [cell_word, cell_word] at q
      exact q) with ⟨ls', m', bs, h1, h2, h3, h4⟩ | ⟨e, h1, h2⟩
  · exact .inl ⟨ls', m', bs, h1, h2, h3, h4⟩
  · exact .inr ⟨e, h1, by rw [h2]; rfl⟩

end

end Wasm.VecIr
