import Leaf.Arith
import A64Leaf.SymIrMem

set_option autoImplicit false

namespace Leaf

open A64Leaf (SymExpr SymCond exprMemLe condMemLe exprMemLe_const exprMemLe_bin exprMemLe_un exprMemLe_simpConst
  condMemLe_cmp condMemLe_addOv condMemLe_subOv condMemLe_addCarry condMemLe_and condMemLe_tt)

structure OutLe (m : Nat) (o : Out) : Prop where
  traps : ∀ p ∈ o.traps, condMemLe m p.1
  val : exprMemLe m o.val

namespace ArithMem

variable {m : Nat} {a b : SymExpr} {c : SymCond}

theorem over_le (hv : exprMemLe m a) (hc : condMemLe m c) : OutLe m (Arith.over a c) :=
  ⟨fun p hp => by
    simp only [Arith.over, List.mem_singleton] at hp
    subst hp; exact hc, hv⟩

theorem free_le (hv : exprMemLe m a) : OutLe m ⟨[], a⟩ := ⟨fun _ hp => (List.not_mem_nil hp).elim, hv⟩

theorem bin_le (op : A64Leaf.SymBin) (wd : A64.Width) (ha : exprMemLe m a) (hb : exprMemLe m b) :
    exprMemLe m (Arith.bin op wd a b) := exprMemLe_simpConst (exprMemLe_bin op wd ha hb)

theorem ext_le (s : Bool) (n : Nat) (ha : exprMemLe m a) : exprMemLe m (Arith.ext s n a) := exprMemLe_un _ _ ha

theorem low_le (ha : exprMemLe m a) : exprMemLe m (Arith.low a) := exprMemLe_un _ _ ha

theorem norm_le (s : Bool) (n : Nat) (ha : exprMemLe m a) : exprMemLe m (Arith.norm s n a) := by
  unfold Arith.norm
  split
  · exact exprMemLe_simpConst (ext_le s n ha)
  · exact ha

theorem zero_le' : exprMemLe m Arith.zero := exprMemLe_const _

theorem lit_le (z : Int) : exprMemLe m (Arith.lit z) := exprMemLe_const _

theorem outArm_le (s : Bool) (n : Nat) (ha : exprMemLe m a) : condMemLe m (Arith.outArm s n a) := by
  unfold Arith.outArm
  split
  · exact condMemLe_cmp _ _ (exprMemLe_simpConst (ext_le _ _ ha)) ha
  · exact condMemLe_cmp _ _ (exprMemLe_bin _ _ ha (exprMemLe_const _)) zero_le'

theorem outX64_le (s : Bool) (n : Nat) (ha : exprMemLe m a) : condMemLe m (Arith.outX64 s n a) :=
  condMemLe_cmp _ _ (exprMemLe_simpConst (ext_le _ _ ha)) ha

theorem mulOv_le (s : Bool) (n : Nat) (ha : exprMemLe m a) (hb : exprMemLe m b) : condMemLe m (.mulOv s n a b) := by
  obtain ⟨a0, ha0, hea⟩ := ha; obtain ⟨b0, hb0, heb⟩ := hb
  exact ⟨.mulOv s n a0 b0, ⟨ha0, hb0⟩, fun ρ => by simp only [A64Leaf.evalSymCond, hea ρ, heb ρ]⟩

macro "memle" : tactic => `(tactic| repeat first
  | assumption
  | exact condMemLe_tt
  | exact exprMemLe_const _
  | exact zero_le'
  | exact lit_le _
  | apply over_le
  | apply free_le
  | apply bin_le
  | apply low_le
  | apply ext_le
  | apply norm_le
  | apply outArm_le
  | apply outX64_le
  | apply mulOv_le
  | apply condMemLe_and
  | apply condMemLe_cmp
  | apply condMemLe_addOv
  | apply condMemLe_subOv
  | apply condMemLe_addCarry
  | apply exprMemLe_simpConst
  | apply exprMemLe_bin
  | apply exprMemLe_un)

variable {o : Out}

theorem addSubArm_le {sub s : Bool} {n : Nat} (ha : exprMemLe m a) (hb : exprMemLe m b)
    (h : Arith.addSubArm sub s n a b = some o) : OutLe m o := by
  unfold Arith.addSubArm at h
  dsimp only at h
  split at h
  · cases h; memle
  · split at h
    · have hy : exprMemLe m (Arith.immOrLow b) := by
        unfold Arith.immOrLow
        split
        · split <;> memle
        · memle
      cases h
      apply over_le
      · memle
      · cases sub <;> cases s <;> memle
    · cases h
      apply over_le
      · memle
      · cases sub <;> cases s <;> memle

theorem addSubX64_le {sub s : Bool} {n : Nat} (ha : exprMemLe m a) (hb : exprMemLe m b)
    (h : Arith.addSubX64 sub s n a b = some o) : OutLe m o := by
  unfold Arith.addSubX64 at h
  dsimp only at h
  split at h
  · split at h
    · cases h; memle
    · split at h
      · cases h; memle
      · cases h
        apply over_le
        · split <;> memle
        · memle
  · cases h

theorem mulArm_le {s : Bool} {n : Nat} (ha : exprMemLe m a) (hb : exprMemLe m b)
    (h : Arith.mulArm s n a b = some o) : OutLe m o := by
  unfold Arith.mulArm at h
  dsimp only at h
  split at h
  · split at h <;> (cases h; memle)
  · split at h <;> (cases h; memle)

theorem mulConst64_le {k : BitVec 64} (ha : exprMemLe m a) (h : Arith.mulConst64 a k = some o) : OutLe m o := by
  unfold Arith.mulConst64 at h
  dsimp only at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; memle)

theorem mulConst32_le {n : Nat} {k : BitVec 64} (ha : exprMemLe m a) (h : Arith.mulConst32 n a k = some o) : OutLe m o := by
  unfold Arith.mulConst32 at h
  dsimp only at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; memle)

theorem mulX64_le {s : Bool} {n : Nat} (ha : exprMemLe m a) (hb : exprMemLe m b)
    (h : Arith.mulX64 s n a b = some o) : OutLe m o := by
  unfold Arith.mulX64 at h
  dsimp only at h
  split at h
  · split at h
    · cases h; memle
    · split at h <;> (cases h; memle)
  · split at h
    · rename_i hp
      cases h
      split at hp
      · split at hp
        · exact mulConst64_le ha hp
        · exact mulConst32_le ha hp
      · cases hp
    · split at h
      · cases h; memle
      · split at h <;> (cases h; memle)

theorem divTraps_le (x86 s : Bool) (n : Nat) (ha : exprMemLe m a) (hb : exprMemLe m b) :
    ∀ p ∈ Arith.divTraps x86 s n a b, condMemLe m p.1 := by
  intro p hp
  unfold Arith.divTraps at hp
  dsimp only at hp
  split at hp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · memle
    · cases x86
      · simp only [Bool.false_eq_true, ite_false]; unfold Arith.ovArm; memle
      · simp only [ite_true]; unfold Arith.ovX64; memle
  · simp only [List.mem_singleton] at hp
    subst hp; memle

theorem divVar_le {x86 rem s : Bool} {n : Nat} (ha : exprMemLe m a) (hb : exprMemLe m b)
    (h : Arith.divVar x86 rem s n a b = some o) : OutLe m o := by
  unfold Arith.divVar at h
  cases h
  refine ⟨divTraps_le x86 s n ha hb, ?_⟩
  dsimp only
  repeat' split
  all_goals memle

theorem divConst_le {rem : Bool} {k : BitVec 64} (ha : exprMemLe m a) (h : Arith.divConst rem a k = some o) : OutLe m o := by
  unfold Arith.divConst at h
  dsimp only at h
  split at h
  · cases h; apply free_le; split <;> memle
  · split at h
    · cases h; apply free_le; split <;> memle
    · cases h

theorem divPow_le {x86 rem : Bool} {k : BitVec 64} (ha : exprMemLe m a) (h : Arith.divPow x86 rem a k = some o) : OutLe m o := by
  unfold Arith.divPow at h
  dsimp only at h
  split at h
  · cases h; apply free_le; split <;> memle
  · split at h
    · cases h
      apply free_le
      repeat' split
      all_goals memle
    · cases h

theorem shiftE_le (shr s : Bool) (n : Nat) (ha : exprMemLe m a) (hb : exprMemLe m b) :
    exprMemLe m (Arith.shiftE shr s false n a b) := by
  unfold Arith.shiftE
  dsimp only
  repeat' split
  all_goals memle

theorem shiftVal_le (x86 shr s cst : Bool) (n : Nat) (ha : exprMemLe m a) (hb : exprMemLe m b) :
    exprMemLe m (Arith.shiftVal x86 shr s cst n a b) := by
  unfold Arith.shiftVal Arith.shiftE
  dsimp only
  repeat' split
  all_goals memle

theorem shiftStep_le {x86 shr s : Bool} {n : Nat} (ha : exprMemLe m a) (hb : exprMemLe m b)
    (h : Arith.shiftStep x86 shr s n a b = some o) : OutLe m o := by
  unfold Arith.shiftStep at h
  dsimp only at h
  split at h
  · split at h
    · cases h
      apply free_le
      split
      · exact ha
      · exact shiftVal_le _ _ _ _ _ ha (exprMemLe_const _)
    · cases h; exact over_le ha condMemLe_tt
  · split at h
    · cases h; exact free_le (shiftVal_le _ _ _ _ _ ha hb)
    · cases h; exact over_le (shiftVal_le _ _ _ _ _ ha hb) (condMemLe_cmp _ _ (exprMemLe_const _) hb)

theorem negStep_le {x86 s : Bool} {n : Nat} (ha : exprMemLe m a) (h : Arith.negStep x86 s n a = some o) : OutLe m o := by
  unfold Arith.negStep at h
  dsimp only at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; memle)

end ArithMem

end Leaf
