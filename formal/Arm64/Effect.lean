import Arm64.Decode

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace Arm64

inductive Dst where
  | none
  | vec (r : BitVec 5)
  | gpr (r : BitVec 5) (is64 : Bool)
  | flags
  | both (r : BitVec 5) (is64 : Bool)
  deriving DecidableEq, Repr

def Dst.gprOf : Dst → Option (BitVec 5 × Bool)
  | .gpr r b => some (r, b)
  | .both r b => some (r, b)
  | _ => Option.none

def Dst.vecOf : Dst → Option (BitVec 5)
  | .vec r => some r
  | _ => Option.none

def Dst.setsFlags : Dst → Bool
  | .flags => true
  | .both _ _ => true
  | _ => false

structure Only (d : Dst) (s t : ArchState) : Prop where
  gprs : ∀ i : Fin 31, (∀ b, d.gprOf ≠ some (BitVec.ofNat 5 i.val, b)) → t.gprs i = s.gprs i
  low : ∀ i : Fin 31, d.gprOf = some (BitVec.ofNat 5 i.val, false) → ((t.gprs i).setWidth 32).setWidth 64 = t.gprs i
  vregs : ∀ i : Fin 32, d.vecOf ≠ some (BitVec.ofNat 5 i.val) → t.vregs i = s.vregs i
  flags : d.setsFlags = false → getNzcv t = getNzcv s
  spEL0 : t.spEL0 = s.spEL0
  spEL1 : t.spEL1 = s.spEL1
  mem : t.mem = s.mem
  el : t.pstate.el = s.pstate.el
  spSel : t.pstate.spSel = s.pstate.spSel
  sys : t.sysregs = s.sysregs

theorem Only.with {d : Dst} {s t : ArchState} (h : Only d s t) (q : BitVec 32) (p : BitVec 64) :
    Only d s { t with fpsr := q, pc := p } :=
  ⟨h.gprs, h.low, h.vregs, h.flags, h.spEL0, h.spEL1, h.mem, h.el, h.spSel, h.sys⟩

theorem only_vec (s : ArchState) (r : BitVec 5) (v : BitVec 128) : Only (.vec r) s (writeVreg s r v) where
  gprs _ _ := rfl
  low _ h := by cases h
  vregs i h := by
    show (if i == _ then _ else _) = _
    refine ite_eq_right fun c => h ?_
    rw [beq_iff_eq.1 c]
    show some r = some (BitVec.ofNat 5 r.toNat)
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  flags _ := rfl
  spEL0 := rfl
  spEL1 := rfl
  mem := rfl
  el := rfl
  spSel := rfl
  sys := rfl

theorem only_flags (s : ArchState) (f : Nzcv) : Only .flags s (setNzcv s f) where
  gprs _ _ := rfl
  low _ h := by cases h
  vregs _ _ := rfl
  flags h := by cases h
  spEL0 := rfl
  spEL1 := rfl
  mem := rfl
  el := rfl
  spSel := rfl
  sys := rfl

theorem only_gpr (s : ArchState) (r : BitVec 5) (v : BitVec 64) (b : Bool) (hb : b = false → (v.setWidth 32).setWidth 64 = v) :
    Only (.gpr r b) s (writeGpr64 s r v) := by
  unfold writeGpr64
  split
  · refine ⟨fun i h => ?_, fun i h => ?_, fun _ _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · refine ite_eq_right fun c => h b ?_
      rw [beq_iff_eq.1 c]
      show some (r, b) = some (BitVec.ofNat 5 r.toNat, b)
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj h)
      have : (i == (⟨r.toNat, by assumption⟩ : Fin 31)) = true := beq_iff_eq.2 (Fin.ext (by
        have := congrArg BitVec.toNat h1
        rw [BitVec.toNat_ofNat] at this
        show i.val = r.toNat
        omega))
      show ((if _ then v else _ : BitVec 64).setWidth 32).setWidth 64 = (if _ then v else _)
      rw [ite_eq_left this]
      exact hb h2
  · rename_i hr
    refine ⟨fun _ _ => rfl, fun i h => absurd ?_ hr, fun _ _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨h1, _⟩ := Prod.mk.inj (Option.some.inj h)
    rw [h1, BitVec.toNat_ofNat]
    omega

theorem only_gpr32 (s : ArchState) (r : BitVec 5) (v : BitVec 32) : Only (.gpr r false) s (writeGpr32 s r v) :=
  only_gpr s r _ false fun _ => by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth]
    by_cases h : i < 32
    · simp [h, hi]
    · rw [BitVec.getLsbD_of_ge v i (by omega)]
      simp

theorem only_both {s t : ArchState} {r : BitVec 5} {b : Bool} (h : Only (.gpr r b) s t) (f : Nzcv) : Only (.both r b) s (setNzcv t f) :=
  ⟨h.gprs, h.low, h.vregs, fun c => (by cases c), h.spEL0, h.spEL1, h.mem, h.el, h.spSel, h.sys⟩

theorem only_x (s : ArchState) (r : BitVec 5) (v : BitVec 64) {b : Bool} (h : b = true) : Only (.gpr r b) s (writeGpr64 s r v) :=
  only_gpr s r v b fun c => by
    rw [h] at c
    cases c

theorem only_w (s : ArchState) (r : BitVec 5) (v : BitVec 32) {b : Bool} (h : ¬b = true) : Only (.gpr r b) s (writeGpr32 s r v) := by
  rw [Bool.eq_false_iff.2 h]
  exact only_gpr32 s r v

theorem pc_gpr (s : ArchState) (r : BitVec 5) (v : BitVec 64) : (writeGpr64 s r v).pc = s.pc := by
  unfold writeGpr64
  split <;> rfl

def simdDst : SimdFpInst → Dst
  | .fcmp .. | .fccmp .. => .flags
  | .fcsel _ rd _ _ _ | .fabs _ rd _ | .fneg _ rd _ | .fmovReg _ rd _ | .fmovImm _ rd _ | .fadd _ rd _ _ | .fsub _ rd _ _
  | .fmul _ rd _ _ | .fdiv _ rd _ _ | .fnmul _ rd _ _ | .fmadd _ rd _ _ _ | .scvtf _ _ rd _ | .ucvtf _ _ rd _
  | .dupGpr _ rd _ | .dupElem _ rd _ _ | .insGpr _ rd _ _ | .insElem _ rd _ _ _ | .ext _ rd _ _ _ | .tbl _ rd _ _ | .tbx _ rd _ _
  | .uzp1 _ rd _ _ | .uzp2 _ rd _ _ | .zip1 _ rd _ _ | .zip2 _ rd _ _ | .trn1 _ rd _ _ | .trn2 _ rd _ _
  | .rev16 _ rd _ | .rev32 _ rd _ | .rev64 _ rd _ | .addV _ rd _ _ | .subV _ rd _ _ | .mulV _ rd _ _
  | .sqadd _ rd _ _ | .uqadd _ rd _ _ | .sqsub _ rd _ _ | .uqsub _ rd _ _ | .andV _ rd _ _ | .bicV _ rd _ _ | .orrV _ rd _ _
  | .ornV _ rd _ _ | .eorV _ rd _ _ | .bsl _ rd _ _ | .bit _ rd _ _ | .bif _ rd _ _ | .cmeq _ rd _ _ | .cmhi _ rd _ _
  | .cmhs _ rd _ _ | .cmgt _ rd _ _ | .cmge _ rd _ _ | .cmtst _ rd _ _ | .shlV _ rd _ _ | .ushrV _ rd _ _ | .sshrV _ rd _ _
  | .addv _ rd _ | .umaxv _ rd _ | .uminv _ rd _ | .smaxv _ rd _ | .sminv _ rd _ | .cntV _ rd _ | .rbitV _ rd _
  | .aese rd _ | .aesd rd _ | .aesmc rd _ | .aesimc rd _ | .pmull _ rd _ _ => .vec rd
  | .fcvtzs b _ rd _ | .fcvtzu b _ rd _ | .smov _ b rd _ _ => .gpr rd b
  | .umov eb rd _ _ => .gpr rd (eb == 64)
  | .fmovGpr k rd _ => match k with
    | .wFromS | .wFromH => .gpr rd false
    | .xFromD | .xFromH | .xFromD1 => .gpr rd true
    | _ => .vec rd
  | .ptrue .. | .whilelt .. | .addSve .. | .movSve .. => .none

theorem simd_only {i : SimdFpInst} {s : ArchState} (hv : isSveInst i = false) (ht : fpSimdTrap? s = none) :
    ∃ t, execSimdFp i s = .ok t ∧ t.pc = s.pc + 4#64 ∧ Only (simdDst i) s t := by
  unfold execSimdFp
  rw [hv, ite_eq_right Bool.false_ne_true, ht]
  refine ⟨_, rfl, rfl, ?_⟩
  cases i <;> first | (cases hv) | skip
  case fcsel | fabs | fneg | fmovReg | fmovImm => exact (only_vec _ _ _).with _ _
  case fmovGpr k rd rn =>
    cases k <;> first
      | exact (only_vec s _ _).with _ _
      | exact (only_gpr s _ _ true nofun).with _ _
      | exact (only_gpr32 s _ _).with _ _
  all_goals
    dsimp only [simdDst]
    repeat' split
    all_goals first
      | exact (only_vec s _ _).with _ _
      | exact (only_flags s _).with _ _
      | exact (only_gpr s _ _ true nofun).with _ _
      | exact (only_gpr32 s _ _).with _ _
      | exact (only_x s _ _ (by assumption)).with _ _
      | exact (only_w s _ _ (by assumption)).with _ _

def regDst : DataProcRegInst → Option Dst
  | .adc b rd _ _ | .sbc b rd _ _ | .cls b rd _ | .cnt b rd _ | .ctz b rd _ | .abs b rd _
  | .smax b rd _ _ | .smin b rd _ _ | .umax b rd _ _ | .umin b rd _ _ => some (.gpr rd b)
  | .adcs b rd _ _ | .sbcs b rd _ _ => some (.both rd b)
  | .rmif .. | .setf8 _ | .setf16 _ => some .flags
  | .crc32b rd _ _ | .crc32h rd _ _ | .crc32w rd _ _ | .crc32x rd _ _
  | .crc32cb rd _ _ | .crc32ch rd _ _ | .crc32cw rd _ _ | .crc32cx rd _ _ => some (.gpr rd false)
  | _ => none

theorem reg_only {i : DataProcRegInst} {d : Dst} (h : regDst i = some d) (s : ArchState) :
    ∃ t, execDataProcReg i s = .ok t ∧ t.pc = s.pc ∧ Only d s t := by
  cases i <;> cases h
  case rmif | setf8 | setf16 => exact ⟨_, rfl, rfl, only_flags s _⟩
  case crc32b | crc32h | crc32w | crc32x | crc32cb | crc32ch | crc32cw | crc32cx =>
    refine ⟨_, rfl, ?_, only_gpr32 s _ _⟩
    exact pc_gpr s _ _
  case adc b _ _ _ | sbc b _ _ _ | cls b _ _ | cnt b _ _ | ctz b _ _ | abs b _ _ | smax b _ _ _ | smin b _ _ _ | umax b _ _ _ | umin b _ _ _ =>
    cases b
    · refine ⟨_, rfl, ?_, only_gpr32 s _ _⟩
      exact pc_gpr s _ _
    · refine ⟨_, rfl, ?_, only_gpr s _ _ true nofun⟩
      exact pc_gpr s _ _
  case adcs b _ _ _ | sbcs b _ _ _ =>
    cases b
    · refine ⟨_, rfl, ?_, only_both (only_gpr32 s _ _) _⟩
      exact pc_gpr s _ _
    · refine ⟨_, rfl, ?_, only_both (only_gpr s _ _ true nofun) _⟩
      exact pc_gpr s _ _

end Arm64
