import Ir.Act
import StaveCore.IntOps
set_option autoImplicit false

namespace Ir.Src
open StaveCore (IntTy toZ ofZ bits signed minZ maxZ inRange binOp negOp)

def core : Bool → IntW → IntTy
  | true, .w8 => .i8 | true, .w16 => .i16 | true, .w32 => .i32 | true, .w64 => .i64 | true, .size => .isize
  | false, .w8 => .u8 | false, .w16 => .u16 | false, .w32 => .u32 | false, .w64 => .u64 | false, .size => .usize

def kindOf : StaveCore.Trap → TrapKind
  | .overflow => .overflow | .divByZero => .divByZero | .bounds => .bounds | .contract => .contract

def meant (o : Arith) (t : IntTy) (a b : BitVec (bits t)) : Except StaveCore.Trap (BitVec (bits t)) :=
  match o with
  | .add => binOp (.arith .add .chk) t a b
  | .sub => binOp (.arith .sub .chk) t a b
  | .mul => binOp (.arith .mul .chk) t a b
  | .div => binOp .div t a b
  | .rem => binOp .rem t a b
  | .shl => binOp .shl t a b
  | .shr => binOp .shr t a b
  | .neg => negOp t a

def result (t : IntTy) : Except StaveCore.Trap (BitVec (bits t)) → Res
  | .ok r => .ok (toZ t r)
  | .error k => .trap (kindOf k)

theorem core_bits (s : Bool) (w : IntW) : bits (core s w) = w.bits := by cases s <;> cases w <;> rfl
theorem core_signed (s : Bool) (w : IntW) : signed (core s w) = s := by cases s <;> cases w <;> rfl

theorem fits_core (s : Bool) (w : IntW) (z : Int) : (IT.mk s w.bits).fits z = inRange (core s w) z := by
  cases s <;> cases w <;> rfl

theorem wrap_core (s : Bool) (w : IntW) (z : Int) : (IT.mk s w.bits).wrap z = toZ (core s w) (ofZ (core s w) z) := by
  unfold IT.wrap IT.rep toZ ofZ
  rw [core_signed]
  cases s
  · simp only [Bool.false_eq_true, false_and, ite_false, BitVec.toNat_ofInt, core_bits]
  · simp only [true_and, ite_true, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofInt, core_bits]
    have hp : 2 * 2 ^ (w.bits - 1) = 2 ^ w.bits := by cases w <;> rfl
    split <;> split <;> omega

theorem keep_core (s : Bool) (w : IntW) (z : Int) :
    (IT.mk s w.bits).keep z = result (core s w) (StaveCore.checkRange (core s w) z) := by
  unfold IT.keep StaveCore.checkRange
  rw [fits_core]
  cases h : inRange (core s w) z
  · rfl
  · simp only [ite_true, result, StaveCore.toZ_ofZ _ _ h]

theorem run_meant (o : Arith) (s : Bool) (w : IntW) (a b : BitVec (bits (core s w))) :
    o.run ⟨s, w.bits⟩ (toZ _ a) (toZ _ b) = result _ (meant o _ a b) := by
  have fa := StaveCore.toZ_inRange _ a
  have fb := StaveCore.toZ_inRange _ b
  cases o with
  | add => exact keep_core s w _
  | sub => exact keep_core s w _
  | mul => exact keep_core s w _
  | neg => exact keep_core s w _
  | div =>
    show (if toZ _ b = 0 then _ else _) = result _ (StaveCore.divOp _ a b)
    cases h : StaveCore.divOp _ a b with
    | error k =>
      rcases k with _ | _ | _ | _
      · obtain ⟨h0, h1, h2, h3⟩ := (StaveCore.div_overflow_iff _ a b).mp h
        rw [ite_eq_right h0, h2, h3]
        revert h1; cases s <;> cases w <;> intro h1 <;> first | rfl | cases h1
      · rw [ite_eq_left ((StaveCore.div_divByZero_iff _ a b).mp h)]; rfl
      · rcases StaveCore.binOp_error .div _ a b _ h with ⟨k, _⟩ | ⟨k, _⟩ <;> cases k
      · rcases StaveCore.binOp_error .div _ a b _ h with ⟨k, _⟩ | ⟨k, _⟩ <;> cases k
    | ok r =>
      have h0 : toZ _ b ≠ 0 := fun e => by rw [(StaveCore.div_divByZero_iff _ a b).mpr e] at h; cases h
      have e := StaveCore.div_ok _ a b r h
      have ed : StaveCore.tdivZ (toZ _ a) (toZ _ b) = (toZ _ a).tdiv (toZ _ b) := by
        generalize toZ _ a = x; generalize toZ _ b = y; cases x <;> cases y <;> rfl
      rw [ite_eq_right h0, IT.keep, fits_core, ← ed, ← e, StaveCore.toZ_inRange]; rfl
  | rem =>
    show (if toZ _ b = 0 then _ else _) = result _ (StaveCore.remOp _ a b)
    cases h : StaveCore.remOp _ a b with
    | error k =>
      rcases k with _ | _ | _ | _
      · obtain ⟨h0, h1, h2, h3⟩ := (StaveCore.rem_overflow_iff _ a b).mp h
        rw [ite_eq_right h0, h2, h3]
        revert h1; cases s <;> cases w <;> intro h1 <;> first | rfl | cases h1
      · rw [ite_eq_left ((StaveCore.rem_divByZero_iff _ a b).mp h)]; rfl
      · rcases StaveCore.binOp_error .rem _ a b _ h with ⟨k, _⟩ | ⟨k, _⟩ <;> cases k
      · rcases StaveCore.binOp_error .rem _ a b _ h with ⟨k, _⟩ | ⟨k, _⟩ <;> cases k
    | ok r =>
      have h0 : toZ _ b ≠ 0 := fun e => by rw [(StaveCore.rem_divByZero_iff _ a b).mpr e] at h; cases h
      have h1 : ¬ (signed (core s w) = true ∧ toZ _ a = minZ (core s w) ∧ toZ _ b = -1) := fun e => by
        rw [(StaveCore.rem_overflow_iff _ a b).mpr ⟨h0, e⟩] at h; cases h
      have hd : StaveCore.divOp (core s w) a b = .ok (ofZ _ (StaveCore.tdivZ (toZ _ a) (toZ _ b))) := by
        unfold StaveCore.divOp; rw [ite_eq_right h0, ite_eq_right h1]
      have ed : StaveCore.tdivZ (toZ _ a) (toZ _ b) = (toZ _ a).tdiv (toZ _ b) := by
        generalize toZ _ a = x; generalize toZ _ b = y; cases x <;> cases y <;> rfl
      have em : StaveCore.tmodZ (toZ _ a) (toZ _ b) = (toZ _ a).tmod (toZ _ b) := by
        generalize toZ _ a = x; generalize toZ _ b = y; cases x <;> cases y <;> rfl
      have q := StaveCore.div_ok _ a b _ hd
      rw [ite_eq_right h0, fits_core, ← ed, ← q, StaveCore.toZ_inRange, ← em]
      exact congrArg Res.ok (StaveCore.rem_ok _ a b r h).symm
  | shl =>
    show (match IT.amount _ _ with | some k => _ | none => _) = result _ (StaveCore.shlOp _ a b)
    have hb : (IT.mk s w.bits).amount (toZ _ b) = StaveCore.shiftAmt (core s w) b := by
      unfold IT.amount StaveCore.shiftAmt; rw [core_bits]
    unfold StaveCore.shlOp
    rw [hb]
    cases StaveCore.shiftAmt (core s w) b with
    | none => rfl
    | some k =>
      refine congrArg Res.ok ?_
      rw [wrap_core]
      refine congrArg (toZ _) ?_
      have ha := StaveCore.ofZ_toZ _ a
      unfold ofZ at ha ⊢
      have h2 : BitVec.ofInt (bits (core s w)) (2 ^ k) = BitVec.twoPow (bits (core s w)) k := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofInt, BitVec.toNat_twoPow]
        rw [show (2 : Int) ^ k = ((2 ^ k : Nat) : Int) by simp, ← Int.natCast_emod, Int.toNat_natCast]
      rw [BitVec.ofInt_mul, ha, h2, BitVec.shiftLeft_eq_mul_twoPow]
  | shr =>
    show (match IT.amount _ _ with | some k => _ | none => _) = result _ (StaveCore.shrOp _ a b)
    have hb : (IT.mk s w.bits).amount (toZ _ b) = StaveCore.shiftAmt (core s w) b := by
      unfold IT.amount StaveCore.shiftAmt; rw [core_bits]
    rw [hb]
    cases hk : StaveCore.shiftAmt (core s w) b with
    | none => unfold StaveCore.shrOp; rw [hk]; rfl
    | some k =>
      have hs : ∃ r, StaveCore.shrOp (core s w) a b = .ok r := by unfold StaveCore.shrOp; rw [hk]; exact ⟨_, rfl⟩
      obtain ⟨r, hr⟩ := hs
      have hn : k = (toZ _ b).toNat := by
        unfold StaveCore.shiftAmt at hk; split at hk
        · cases hk; rfl
        · cases hk
      rw [hr, hn]
      exact congrArg Res.ok (StaveCore.shr_ok _ a b r hr).symm

end Ir.Src
