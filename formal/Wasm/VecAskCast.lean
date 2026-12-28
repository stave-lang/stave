import Wasm.VecAsk

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes
open Ir (LaneOp)

section

variable {R : Regs} {most N n : Nat} {pa pb pd : BitVec 32} {w : Value} {ls st : List Value} {m : Memory} {t u : FltTy} {T : Ir.Types} {kr k : Ir.Key} {g : Bool} {s : Shape}

def FltTy.turn : FltTy → Cvt | .f32 => .demote | .f64 => .promote

theorem turn_meets (h : t ≠ u) {x : Nat} (hx : x < 2 ^ t.shape.bits) {P : Cfg → Prop}
    (hP : ∀ z, z < 2 ^ u.shape.bits → Near u (t.fmt.convert u.fmt x) z → P ⟨ls, u.value z :: st, m⟩) : Meets most [.cvt (FltTy.turn u)] ⟨ls, t.value x :: st, m⟩ P := by
  have e : ∀ k, x < 2 ^ k → (BitVec.ofNat k x).toNat = x := fun k h => by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  cases t <;> cases u <;> first | exact absurd rfl h | skip
  · refine result_meets (t := .f64) (keeps := false) (loose := FltTy.f32.fmt.loose [x]) ?_ (fun _ _ _ => rfl) hP
    show FltTy.f64.result false (FltTy.f32.fmt.loose [(BitVec.ofNat 32 x).toNat]) (FltTy.f32.fmt.convert FltTy.f64.fmt (BitVec.ofNat 32 x).toNat) st m = _
    rw [e 32 hx]
  · refine result_meets (t := .f32) (keeps := false) (loose := FltTy.f64.fmt.loose [x]) ?_ (fun _ _ _ => rfl) hP
    show FltTy.f32.result false (FltTy.f64.fmt.loose [(BitVec.ofNat 64 x).toNat]) (FltTy.f64.fmt.convert FltTy.f32.fmt (BitVec.ofNat 64 x).toNat) st m = _
    rw [e 64 hx]

theorem castFF_plain {o : LaneOp} (ho : o = .vecCast ∨ o = .vecCastRound) (h : t ≠ u) (hr : Ir.Soft.shape T kr = ⟨fltEl u, n⟩) (hk : Ir.Soft.shape T k = ⟨fltEl t, n⟩) {al ar : Nat}
    (hf : ∀ j, j < n → Free R N (R.t j)) (ha : Room m pa pd (n * t.shape.bytes) (n * u.shape.bytes)) (hl : Held R N pa w pd ls) :
    Meets most ((List.range n).flatMap fun j => (laneIn R.a (FltTy.ld t) al t.shape.bytes j ++ [.cvt (FltTy.turn u)]) ++ laneOut R (FltTy.sd u) ar u.shape.bytes j) ⟨ls, st, m⟩
      fun c => c.stack = st ∧ Held R N pa w pd c.locals ∧ ∃ bs, m.Wrote c.mem pd.toNat bs ∧
        Nears u n (Ir.Soft.lane T o [kr, k] [.bits (m.slice pa.toNat (n * t.shape.bytes))]) bs := by
  let A := cell t.shape.bytes (m.slice pa.toNat (n * t.shape.bytes))
  refine (floats_plain (g := fun i => t.fmt.convert u.fmt (A i)) hf ha.d hl fun j hj ls m' hh hr' => ?_).imp ?_
  · refine Meets.append _ _ _ (Meets.line (read_line (ld_bytes t) hh.a hj ha.a hr' ha.apart) ?_)
    rw [ld_value]
    exact turn_meets h (cell_flt t _ _) fun z hz hn => ⟨ls, z, hh, rfl, hz, hn⟩
  · rintro c ⟨h1, h2, f, h3, h4⟩
    refine ⟨h1, h2, _, h3, fun i => t.fmt.convert u.fmt (A i), f, ?_, rfl, h4⟩
    rcases ho with rfl | rfl
    all_goals
      rw [lane_cell1 rfl hr hk, fltEl_bytes, fltEl_bytes]
      refine congrArg Except.ok (row_congr fun i _ => ?_)
      cases t <;> cases u <;> first | exact absurd rfl h | rfl

def intOf (s : Shape) : IntTy := if s = .b64 then .i64 else .i32

theorem convert_eval (t : FltTy) (g : Bool) (s : Shape) (x : Nat) :
    Cvt.eval (.convert t (intOf s) g) ((laneLoad g s).value x) = some (t.ofInt (num g (BitVec.ofNat s.bits x))) := by
  by_cases hs : s = .b64
  · subst hs
    rw [laneLoad_word, show num g (BitVec.ofNat Shape.b64.bits x) = num g (lift g 64 64 x) from (num_lift (s := .b64) (by decide) (Nat.le_refl _) g _).symm]
    rfl
  · rw [laneLoad_value g s hs, show num g (BitVec.ofNat s.bits x) = num g (lift g 32 s.bits x) from (num_lift (by decide) (by cases s <;> first | decide | exact absurd rfl hs) g _).symm, intOf, ite_eq_right hs]
    rfl

theorem castIF_plain {o : LaneOp} (ho : o = .vecCast ∨ o = .vecCastRound) (hr : Ir.Soft.shape T kr = ⟨fltEl t, n⟩) (hk : Ir.Soft.shape T k = ⟨laneTy g s, n⟩) {al ar : Nat}
    (hf : ∀ j, j < n → Free R N (R.t j)) (ha : Room m pa pd (n * s.bytes) (n * t.shape.bytes)) (hl : Held R N pa w pd ls) :
    Meets most ((List.range n).flatMap fun j => (laneIn R.a (laneLoad g s) al s.bytes j ++ [.cvt (.convert t (intOf s) g)]) ++ laneOut R (FltTy.sd t) ar t.shape.bytes j) ⟨ls, st, m⟩
      fun c => c.stack = st ∧ Held R N pa w pd c.locals ∧ ∃ bs, m.Wrote c.mem pd.toNat bs ∧
        Nears t n (Ir.Soft.lane T o [kr, k] [.bits (m.slice pa.toNat (n * s.bytes))]) bs := by
  let A := cell s.bytes (m.slice pa.toNat (n * s.bytes))
  let F := fun i => let z := num g (BitVec.ofNat s.bits (A i)); t.fmt.round (z < 0) z.natAbs 0
  refine (floats_plain (g := F) hf ha.d hl fun j hj ls m' hh hr' => ?_).imp ?_
  · refine Meets.append _ _ _ (Meets.line (read_line (laneLoad_bytes g s) hh.a hj ha.a hr' ha.apart) ?_)
    refine Meets.line (d := ⟨ls, t.value (F j) :: st, m'⟩) ?_ ⟨ls, F j % 2 ^ t.shape.bits, hh, by rw [← value_mod], Nat.mod_lt _ (Nat.two_pow_pos _), .inl rfl⟩
    have e := convert_eval t g s (A j)
    refine line_plain ?_ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    simp only [plain]
    rw [e]; rfl
  · rintro c ⟨h1, h2, f, h3, h4⟩
    refine ⟨h1, h2, _, h3, F, f, ?_, rfl, h4⟩
    rcases ho with rfl | rfl
    all_goals
      rw [lane_cell1 rfl hr hk, fltEl_bytes, laneTy_bytes]
      refine congrArg Except.ok (row_congr fun i _ => ?_)
      show Ir.Soft.Fmt.round _ _ _ _ = _
      have e := wrap_num s.pos g (BitVec.ofNat s.bits (A i))
      rw [cell_word] at e
      show (Ir.Soft.fmt t.width).round (decide ((tyOf g s.bits).wrap (A i) < 0)) ((tyOf g s.bits).wrap (A i)).natAbs 0 = _
      rw [e]
      cases t <;> rfl

theorem clamp_ir (g : Bool) (s : Shape) (z : Int) : (tyOf g s.bits).rep ((tyOf g s.bits).clamp z) = (clamp s.bits g z).toNat := by
  rw [rep_eq]
  cases s <;> cases g <;> rfl

theorem sat_ir {c : Ir.Cast} (hc : c = .sat ∨ c = .exact ∨ c = .round) (t : FltTy) (g : Bool) (s : Shape) (x : Nat) :
    (Ir.Soft.convert c (fltEl t) (laneTy g s) x).getD 0 = (t.sat g x : BitVec s.bits).toNat := by
  have hl : (tyOf g s.bits).lo = (tyOf g s.bits).clamp (-(2 ^ s.bits : Nat)) := by cases s <;> cases g <;> decide
  have hh : (tyOf g s.bits).hi = (tyOf g s.bits).clamp ((2 ^ s.bits : Nat)) := by cases s <;> cases g <;> decide
  have hf : Ir.Soft.fmt t.width = t.fmt := by cases t <;> rfl
  have hz : (0 : BitVec s.bits).toNat = 0 := by simp
  unfold FltTy.sat Ir.Soft.convert
  simp only [fltEl, laneTy, hf]
  cases hr : t.fmt.read x with
  | nan =>
    have ht : t.fmt.trunc? x = none := by unfold Ir.Soft.Fmt.trunc?; rw [hr]
    rw [ht]
    rcases hc with rfl | rfl | rfl <;> simp
  | inf n =>
    have ht : t.fmt.trunc? x = none := by unfold Ir.Soft.Fmt.trunc?; rw [hr]
    rw [ht]
    rcases hc with rfl | rfl | rfl
    all_goals
      cases n
      · exact (congrArg _ hh).trans (clamp_ir g s _)
      · exact (congrArg _ hl).trans (clamp_ir g s _)
  | fin n q e =>
    cases ht : t.fmt.trunc? x with
    | none => exact absurd ht (trunc_none hr)
    | some p =>
      obtain ⟨z, w⟩ := p
      have hzz : z = Ir.Soft.signed n (if 0 ≤ e then q * 2 ^ e.toNat else q / 2 ^ (-e).toNat) := by
        unfold Ir.Soft.Fmt.trunc? at ht
        rw [hr] at ht
        dsimp only at ht
        split at ht <;> cases ht <;> rename_i h0
        · rw [ite_eq_left h0]
        · rw [ite_eq_right h0]
      subst hzz
      rcases hc with rfl | rfl | rfl <;> exact clamp_ir g s _

end

end Wasm.VecIr
