import Wasm.VecKept
import Wasm.VecNan
import Wasm.VecAsk

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes
open Ir (LaneOp)

section

variable {most : Nat} {ls st s : List Value} {m : Memory} {t : FltTy}

def answer (t : FltTy) : Pick → BitVec t.shape.bits
  | .exact n => BitVec.ofNat _ n
  | _ => match t with | .f32 => (0x7fc00000 : BitVec 32) | .f64 => (0x7ff8000000000000 : BitVec 64)

theorem answer_allowed (t : FltTy) (p : Pick) : p.allows t.fmt (answer t p).toNat = true := by
  cases p with
  | exact n => simp only [answer, Pick.allows, BitVec.toNat_ofNat, flt_bits, beq_self_eq_true]
  | canon => cases t <;> decide
  | quiet => cases t <;> decide

theorem picked_meets {v : Vec} {g : Nat → Pick} {P : Cfg → Prop} (he : v.exec s m = Lanes.picked t.shape t.fmt g st m)
    (hp : ∀ r, (∀ i, i < t.shape.count → (g i).allows t.fmt (at_ t.shape r i).toNat = true) → P ⟨ls, .v128 r :: st, m⟩) : Meets most [.vec v] ⟨ls, s, m⟩ P := by
  have q := picked_gives t g st m
  unfold Lanes.picked at he q
  split at he
  · rename_i h
    rw [ite_eq_left h] at q
    obtain ⟨r, h1, h2, h3⟩ := q
    refine Meets.line (d := ⟨ls, .v128 r :: st, m⟩) (line_vec most v ⟨ls, s, m⟩ (by rw [he]; cases h1; rfl)) (hp r h3)
  · rename_i h
    rw [ite_eq_right h] at q
    have e1 : one most (.vec v) ⟨ls, s, m⟩ = none := by simp only [one, plain, he]
    have e2 : plain most (.vec v) s m = v.exec s m := rfl
    unfold Meets
    rw [e1]
    dsimp only
    rw [e2, he]
    refine ⟨⟨.v128 (Lanes.of t.shape fun i => answer t (g i)), (.v128 (Lanes.of t.shape fun i => answer t (g i)) :: st, m), ?_⟩, fun v p hk => ?_⟩
    · refine ite_eq_left ?_
      refine List.all_eq_true.mpr fun i hi => ?_
      rw [at_of t.shape _ (List.mem_range.mp hi)]
      exact answer_allowed t (g i)
    · obtain ⟨r, h1, h2, h3⟩ := q v p.1 p.2 hk
      show P ⟨ls, p.1, p.2⟩
      rw [h1, h2]; exact hp r h3

theorem binF_step {op : VecFlt} {n : Nat} {a b : BitVec 128} {P : Cfg → Prop} (hn : opNumber (.binF t op) = some n)
    (hp : ∀ r, (∀ i, i < t.shape.count → (op.pick t.fmt (at_ t.shape a i).toNat (at_ t.shape b i).toNat).allows t.fmt (at_ t.shape r i).toNat = true) → P ⟨ls, .v128 r :: st, m⟩) :
    Meets most [.vec (.plain n)] ⟨ls, .v128 b :: .v128 a :: st, m⟩ P := by
  refine picked_meets (g := fun i => op.pick t.fmt (at_ t.shape a i).toNat (at_ t.shape b i).toNat) ?_ hp
  simp only [Vec.exec, opNumber_plain hn]; rfl

theorem unF_step {op : FltUn} {n : Nat} {a : BitVec 128} {P : Cfg → Prop} (hn : opNumber (.unF t op) = some n)
    (hp : ∀ r, (∀ i, i < t.shape.count → (op.pick t.fmt (at_ t.shape a i).toNat).allows t.fmt (at_ t.shape r i).toNat = true) → P ⟨ls, .v128 r :: st, m⟩) :
    Meets most [.vec (.plain n)] ⟨ls, .v128 a :: st, m⟩ P := by
  refine picked_meets (g := fun i => op.pick t.fmt (at_ t.shape a i).toNat) ?_ hp
  simp only [Vec.exec, opNumber_plain hn]; rfl

def pairCode (n x y : Nat) : List Instr := [.localGet x, .localGet y] ++ [.vec (.plain n)]

theorem get_pair {x y : Nat} {a b : BitVec 128} (hx : ls[x]? = some (.v128 a)) (hy : ls[y]? = some (.v128 b)) (st : List Value) :
    line most [.localGet x, .localGet y] ⟨ls, st, m⟩ = some ⟨ls, .v128 b :: .v128 a :: st, m⟩ := by
  rw [line_cons (line_get (c := ⟨ls, st, m⟩) hx)]; exact line_get (c := ⟨ls, _, m⟩) hy

theorem binF_meets {T : Ir.Types} {k : Ir.Key} {o : LaneOp} {op : VecFlt} (ho : fltBin o = some op) (hk : Ir.Soft.shape T k = ⟨fltEl t, t.shape.count⟩) {n x y : Nat} {a b : BitVec 128}
    (hn : opNumber (.binF t op) = some n) (hx : ls[x]? = some (.v128 a)) (hy : ls[y]? = some (.v128 b)) :
    Meets most (pairCode n x y) ⟨ls, st, m⟩ fun c => ∃ r, c = ⟨ls, .v128 r :: st, m⟩ ∧ FltRow t (Ir.Soft.lane T o [k, k, k] [.bits (bytesOf a), .bits (bytesOf b)]) r := by
  refine Meets.append _ _ _ (Meets.line (get_pair hx hy st) (binF_step hn fun r h => ⟨r, rfl, ?_⟩))
  cases o <;> simp only [fltBin] at ho <;> first | contradiction | skip
  all_goals
    cases ho
    refine fltRow2 rfl hk fun i hi => ?_
    exact near_of (h i hi)

def numList (n q x y : Nat) : List Instr :=
  pairCode n x y ++ ([.localGet x] ++ (pairCode q y y ++ ([.vec (.plain 0x52)] ++ ([.localGet y] ++ (pairCode n y y ++ (pairCode q y y ++ ([.vec (.plain 0x52)] ++ (pairCode q x x ++ [.vec (.plain 0x52)]))))))))

theorem same_line {q x : Nat} {a : BitVec 128} (hq : opNumber (.relF t .eq) = some q) (hx : ls[x]? = some (.v128 a)) (st : List Value) :
    line most (pairCode q x x) ⟨ls, st, m⟩ = some ⟨ls, .v128 ((Term.op2 (.relF t .eq) (.arg 0) (.arg 0)).eval (two a a)) :: st, m⟩ := by
  unfold pairCode
  rw [line_append, get_pair hx hx, Option.bind_some]
  exact line_vec most _ _ (Term.exec_op2 (opNumber_plain hq) (by cases t <;> decide) (ρ := two a a) (.arg 0) (.arg 0) st m)

theorem pick_line (a b c : BitVec 128) (st : List Value) : line most [.vec (.plain 0x52)] ⟨ls, .v128 c :: .v128 b :: .v128 a :: st, m⟩ = some ⟨ls, .v128 ((a &&& c) ||| (b &&& ~~~c)) :: st, m⟩ :=
  line_vec most _ _ (Term.exec_select (ρ := three a b c) (.arg 0) (.arg 1) (.arg 2) st m)

theorem minNum_meets {T : Ir.Types} {k : Ir.Key} (less : Bool) (hk : Ir.Soft.shape T k = ⟨fltEl t, t.shape.count⟩) {n q x y : Nat} {a b : BitVec 128}
    (hn : opNumber (.binF t (if less then .min else .max)) = some n) (hq : opNumber (.relF t .eq) = some q) (hx : ls[x]? = some (.v128 a)) (hy : ls[y]? = some (.v128 b)) :
    Meets most (numList n q x y) ⟨ls, st, m⟩ fun c =>
      ∃ r, c = ⟨ls, .v128 r :: st, m⟩ ∧ FltRow t (Ir.Soft.lane T (if less then .vecMinNum else .vecMaxNum) [k, k, k] [.bits (bytesOf a), .bits (bytesOf b)]) r := by
  unfold numList
  refine Meets.append _ _ _ (Meets.append _ _ _ (Meets.line (get_pair hx hy st) (binF_step hn fun r1 h1 => ?_)))
  refine Meets.append _ _ _ (Meets.line (line_get (c := ⟨ls, _, m⟩) hx) ?_)
  refine Meets.append _ _ _ (Meets.line (same_line hq hy _) ?_)
  refine Meets.append _ _ _ (Meets.line (pick_line r1 a _ st) ?_)
  refine Meets.append _ _ _ (Meets.line (line_get (c := ⟨ls, _, m⟩) hy) ?_)
  refine Meets.append _ _ _ (Meets.append _ _ _ (Meets.line (get_pair hy hy _) (binF_step hn fun r2 h2 => ?_)))
  refine Meets.append _ _ _ (Meets.line (same_line hq hy _) ?_)
  refine Meets.append _ _ _ (Meets.line (pick_line b r2 _ _) ?_)
  refine Meets.append _ _ _ (Meets.line (same_line hq hx _) ?_)
  refine Meets.line (pick_line _ _ _ st) ⟨_, rfl, ?_⟩
  refine minNum_sound (x := r1) (y := r2) less hk (fun i hi => ?_) fun i hi => ?_
  · have h := h1 i hi; cases less <;> exact near_of h
  · have h := h2 i hi; cases less <;> exact near_of h

end

end Wasm.VecIr
