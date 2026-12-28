import X64Leaf.Rel
import A64Leaf.A64Sound

set_option autoImplicit false

namespace X64Leaf

open A64Leaf (SymExpr SymCond SymEnv SymWrite SymRead evalSymExpr evalSymCond simpConst simpNot
  simpAnd normCond)

def entryVar : Nat := 10000

def retVar : Nat := 10001

def origVar (r : X64.Reg) : Nat := 10100 + r.val

def regVar (r : X64.Reg) : Nat := 20000 + r.val

def xmmVar (r : X64.XReg) (high : Bool) : Nat := 30000 + 2 * r.val + (if high then 1 else 0)

def junkMax : Nat := 9000

def junkVar (n : Nat) : Nat := 10200 + n

def mwOf : X64.Width → A64.MemWidth
  | .b => .b
  | .w => .h
  | .d => .w
  | .q => .x

structure SymFlags where
  cf : Option SymCond
  pf : Option SymCond
  af : Option SymCond
  zf : Option SymCond
  sf : Option SymCond
  of : Option SymCond
  deriving DecidableEq, Repr

def SymFlags.unknown : SymFlags := ⟨none, none, none, none, none, none⟩

structure SymState where
  regs : X64.Reg → SymExpr
  xmm : X64.XReg → SymExpr × SymExpr
  pc : BitVec 64
  flags : SymFlags
  memId : Nat
  writes : List SymWrite
  reads : List SymRead
  path : SymCond
  steps : Nat
  ci : List (Nat × Bool × Nat)
  draws : Nat := 0

def zextE (wd : X64.Width) (e : SymExpr) : SymExpr :=
  match wd with
  | .q => e
  | .d => .un (.zext 32) .x e
  | .w => .un (.zext 16) .x e
  | .b => .un (.zext 8) .x e

def sextE (wd : X64.Width) (e : SymExpr) : SymExpr :=
  match wd with
  | .q => e
  | .d => .un (.sext 32) .x e
  | .w => .un (.sext 16) .x e
  | .b => .un (.sext 8) .x e

def extE (signed : Bool) (wd : X64.Width) (e : SymExpr) : SymExpr :=
  if signed then sextE wd e else zextE wd e

def mergeE (wd : X64.Width) (old e : SymExpr) : SymExpr :=
  match wd with
  | .q => e
  | .d => zextE .d e
  | .w => .bin .or .x (.bin .and .x old (.const 0xffff_ffff_ffff_0000#64)) (zextE .w e)
  | .b => .bin .or .x (.bin .and .x old (.const 0xffff_ffff_ffff_ff00#64)) (zextE .b e)

namespace SymState

def setReg (ss : SymState) (r : X64.Reg) (e : SymExpr) : SymState :=
  { ss with regs := fun i => if i = r then e else ss.regs i }

def readReg (ss : SymState) (r : X64.Reg) (wd : X64.Width) : SymExpr := zextE wd (ss.regs r)

def writeReg (ss : SymState) (r : X64.Reg) (wd : X64.Width) (e : SymExpr) : SymState :=
  ss.setReg r (simpConst (mergeE wd (ss.regs r) e))

def go (ss : SymState) (next : BitVec 64) : SymState := { ss with pc := next, steps := ss.steps + 1 }

end SymState

def symHolds (c : X64.Cond) (f : SymFlags) : Option SymCond :=
  match c with
  | .o => f.of
  | .no => f.of.map simpNot
  | .b => f.cf
  | .ae => f.cf.map simpNot
  | .e => f.zf
  | .ne => f.zf.map simpNot
  | .be => do let c ← f.cf; let z ← f.zf; pure (.or c z)
  | .a => do let c ← f.cf; let z ← f.zf; pure (.and (simpNot c) (.not z))
  | .s => f.sf
  | .ns => f.sf.map simpNot
  | .p => f.pf
  | .np => f.pf.map simpNot
  | .l => do let s ← f.sf; let o ← f.of; pure (.or (.and s (.not o)) (.and (.not s) o))
  | .ge => do let s ← f.sf; let o ← f.of; pure (.or (.and s o) (.and (.not s) (.not o)))
  | .le => do
      let z ← f.zf; let s ← f.sf; let o ← f.of
      pure (.or z (.or (.and s (.not o)) (.and (.not s) o)))
  | .g => do
      let z ← f.zf; let s ← f.sf; let o ← f.of
      pure (.and (.not z) (.or (.and s o) (.and (.not s) (.not o))))

def FlagRel (ρ : SymEnv) (e : Option SymCond) (m : Option Bool) : Prop :=
  ∀ c, e = some c → m = some (evalSymCond ρ c)

structure FlagsRel (ρ : SymEnv) (f : SymFlags) (m : X64.Flags) : Prop where
  cf : FlagRel ρ f.cf m.cf
  pf : FlagRel ρ f.pf m.pf
  af : FlagRel ρ f.af m.af
  zf : FlagRel ρ f.zf m.zf
  sf : FlagRel ρ f.sf m.sf
  of : FlagRel ρ f.of m.of

def symEa (ss : SymState) (next : BitVec 64) (a : X64.Addr) : SymExpr :=
  let b := match a.base with
    | .none => .const 0#64
    | .reg r => ss.regs r
    | .rip => .const next
  let i := match a.index with
    | some (r, k) => .bin .mul .x (ss.regs r) (.const (BitVec.ofNat 64 (2 ^ k.val)))
    | none => .const 0#64
  simpConst (.bin .add .x (.bin .add .x b i) (.const a.disp))

theorem eval_zextE (ρ : SymEnv) (wd : X64.Width) (e : SymExpr) :
    evalSymExpr ρ (zextE wd e) = X64.trunc wd (evalSymExpr ρ e) := by
  cases wd <;> rfl

theorem eval_sextE (ρ : SymEnv) (wd : X64.Width) (e : SymExpr) :
    evalSymExpr ρ (sextE wd e) = X64.sext wd (evalSymExpr ρ e) := by
  cases wd <;> rfl

theorem eval_mergeE (ρ : SymEnv) (wd : X64.Width) (old e : SymExpr) :
    evalSymExpr ρ (mergeE wd old e) = X64.merge wd (evalSymExpr ρ old) (evalSymExpr ρ e) := by
  cases wd <;> rfl

theorem eval_symHolds {ρ : SymEnv} {c : X64.Cond} {f : SymFlags} {m : X64.Flags} {e : SymCond}
    (hf : FlagsRel ρ f m) (h : symHolds c f = some e) : X64.holds c m = some (evalSymCond ρ e) := by
  obtain ⟨fc, fp, fa, fz, fs, fo⟩ := f
  obtain ⟨h1, h2, _, h4, h5, h6⟩ := hf
  simp only [FlagRel] at h1 h2 h4 h5 h6
  cases c <;> simp only [symHolds, X64.holds] at h ⊢
  case o => exact h6 _ h
  case b => exact h1 _ h
  case e => exact h4 _ h
  case s => exact h5 _ h
  case p => exact h2 _ h
  case no => cases fo with | none => cases h | some x => cases h; simp [h6 _ rfl, A64Leaf.eval_simpNot]
  case ae => cases fc with | none => cases h | some x => cases h; simp [h1 _ rfl, A64Leaf.eval_simpNot]
  case ne => cases fz with | none => cases h | some x => cases h; simp [h4 _ rfl, A64Leaf.eval_simpNot]
  case ns => cases fs with | none => cases h | some x => cases h; simp [h5 _ rfl, A64Leaf.eval_simpNot]
  case np => cases fp with | none => cases h | some x => cases h; simp [h2 _ rfl, A64Leaf.eval_simpNot]
  case be =>
    cases fc with | none => cases h | some x => cases fz with
      | none => cases h
      | some y => cases h; simp [h1 _ rfl, h4 _ rfl, evalSymCond]
  case a =>
    cases fc with | none => cases h | some x => cases fz with
      | none => cases h
      | some y => cases h; simp [h1 _ rfl, h4 _ rfl, evalSymCond, A64Leaf.eval_simpNot]
  case l =>
    cases fs with | none => cases h | some x => cases fo with
      | none => cases h
      | some y =>
        cases h; simp only [h5 _ rfl, h6 _ rfl, evalSymCond]
        cases evalSymCond ρ x <;> cases evalSymCond ρ y <;> rfl
  case ge =>
    cases fs with | none => cases h | some x => cases fo with
      | none => cases h
      | some y =>
        cases h; simp only [h5 _ rfl, h6 _ rfl, evalSymCond]
        cases evalSymCond ρ x <;> cases evalSymCond ρ y <;> rfl
  case le =>
    cases fz with | none => cases h | some z => cases fs with
      | none => cases h
      | some x => cases fo with
        | none => cases h
        | some y =>
          cases h; simp only [h4 _ rfl, h5 _ rfl, h6 _ rfl, evalSymCond]
          cases evalSymCond ρ z <;> cases evalSymCond ρ x <;> cases evalSymCond ρ y <;> rfl
  case g =>
    cases fz with | none => cases h | some z => cases fs with
      | none => cases h
      | some x => cases fo with
        | none => cases h
        | some y =>
          cases h; simp only [h4 _ rfl, h5 _ rfl, h6 _ rfl, evalSymCond]
          cases evalSymCond ρ z <;> cases evalSymCond ρ x <;> cases evalSymCond ρ y <;> rfl

theorem shift_eq_mul (x : BitVec 64) (k : Nat) (hk : k < 4) :
    x <<< k = x * BitVec.ofNat 64 (2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  have h : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h, Nat.shiftLeft_eq]

theorem eval_symEa {ρ : SymEnv} {ss : SymState} {a : X64.State} (next : BitVec 64) (x : X64.Addr)
    (h : ∀ r, a.gprs r = evalSymExpr ρ (ss.regs r)) :
    evalSymExpr ρ (symEa ss next x) = a.ea next x := by
  obtain ⟨b, i, d⟩ := x
  unfold symEa X64.State.ea
  rw [A64Leaf.eval_simpConst]
  cases i with
  | none => cases b <;> simp [evalSymExpr, A64Leaf.evalSymBin, A64.State.maskWidth, h]
  | some p =>
    obtain ⟨r, k⟩ := p
    have := shift_eq_mul (a.gprs r) k.val k.isLt
    cases b <;> simp [evalSymExpr, A64Leaf.evalSymBin, A64.State.maskWidth, h, this] <;>
      simp_all

end X64Leaf
