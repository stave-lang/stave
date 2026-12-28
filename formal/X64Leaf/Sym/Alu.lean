import X64Leaf.Sym.Mem
import X64Leaf.Sym.Cond
import Leaf.ArithNarrow

set_option autoImplicit false

namespace X64Leaf

open A64Leaf (SymExpr SymCond SymBin simpConst condEq)

def awOf : X64.Width → A64.Width
  | .q => .x
  | _ => .w

def zeroFlags (wd : X64.Width) (r : SymExpr) : SymFlags :=
  match wd with
  | .d | .q => ⟨some .ff, none, none, some (.cmp .eq (awOf wd) r (.const 0#64)),
      some (.cmp .slt (awOf wd) r (.const 0#64)), some .ff⟩
  | .b | .w => ⟨some .ff, none, none, some (.cmp .eq .w (zextE wd r) (.const 0#64)), none, some .ff⟩

def addFlags (wd : X64.Width) (a b : SymExpr) : SymFlags :=
  let r := SymExpr.bin .add (awOf wd) a b
  match wd with
  | .d | .q => ⟨some (.addCarry (awOf wd) a b), none, none, some (.cmp .eq (awOf wd) r (.const 0#64)),
      some (.bit (awOf wd) r ((awOf wd).bits - 1)), some (.addOv (awOf wd) a b)⟩
  | .b | .w => ⟨some (.cmp .ult .w (.const (BitVec.ofNat 64 (2 ^ wd.bits - 1))) r), none, none,
      some (.cmp .eq .w (zextE wd r) (.const 0#64)), none, some (Leaf.ovNarrow .add wd.bits a b)⟩

def subFlags (wd : X64.Width) (a b : SymExpr) : SymFlags :=
  if b = .const 0#64 then zeroFlags wd a else
  let r := SymExpr.bin .sub (awOf wd) a b
  match wd with
  | .d | .q => ⟨some (.not (.subNoBorrow (awOf wd) a b)), none, none,
      some (.cmp .eq (awOf wd) r (.const 0#64)),
      some (.bit (awOf wd) r ((awOf wd).bits - 1)), some (.subOv (awOf wd) a b)⟩
  | .b | .w => ⟨some (.not (.subNoBorrow .w a b)), none, none, some (.cmp .eq .w r (.const 0#64)), none,
      some (Leaf.ovNarrow .sub wd.bits a b)⟩

def negFlags (wd : X64.Width) (a : SymExpr) : SymFlags :=
  match wd with
  | .d => ⟨some (.cmp .ne .w a (.const 0#64)), none, none, some (.cmp .eq .w a (.const 0#64)),
      some (.bit .w (.un .neg .w a) 31), some (.cmp .eq .w a (.const 0x8000_0000#64))⟩
  | .q => ⟨some (.cmp .ne .x a (.const 0#64)), none, none, some (.cmp .eq .x a (.const 0#64)),
      some (.bit .x (.un .neg .x a) 63), some (.cmp .eq .x a (.const 0x8000_0000_0000_0000#64))⟩
  | .b | .w => ⟨some (.cmp .ne .w a (.const 0#64)), none, none, some (.cmp .eq .w a (.const 0#64)), none,
      some (.cmp .eq .w a (.const (BitVec.ofNat 64 (2 ^ (wd.bits - 1)))))⟩

def logicE (op : SymBin) (wd : X64.Width) (a b : SymExpr) : SymExpr :=
  if a = b then a else .bin op (awOf wd) a b

def symBin (op : X64.AluOp) (wd : X64.Width) (a b : SymExpr) : Option (SymExpr × SymFlags) :=
  match op with
  | .add => some (.bin .add (awOf wd) a b, addFlags wd a b)
  | .sub | .cmp => some (.bin .sub (awOf wd) a b, subFlags wd a b)
  | .and | .test => some (logicE .and wd a b, zeroFlags wd (logicE .and wd a b))
  | .or => some (logicE .or wd a b, zeroFlags wd (logicE .or wd a b))
  | .xor => some (.bin .xor (awOf wd) a b, zeroFlags wd (.bin .xor (awOf wd) a b))
  | .adc | .sbb => none

def symUn (op : X64.UnOp) (wd : X64.Width) (a : SymExpr) (f : SymFlags) : SymExpr × SymFlags :=
  match op with
  | .not => (.un .not (awOf wd) a, f)
  | .neg => (.un .neg (awOf wd) a, negFlags wd a)
  | .inc => (.bin .add (awOf wd) a (.const 1#64), { addFlags wd a (.const 1#64) with cf := f.cf })
  | .dec => (.bin .sub (awOf wd) a (.const 1#64), { subFlags wd a (.const 1#64) with cf := f.cf })

def symCond (ss : SymState) (c : X64.Cond) : Except Refusal SymCond :=
  match symHolds c ss.flags with
  | some e => .ok (tidy ss.ci e)
  | none => .error (.code ss.pc "flags" "a flag that is not known")

def symWriteIf (go : Bool) (fr : Frame) (ss : SymState) (next : BitVec 64) (wd : X64.Width) (o : X64.Opd)
    (e : SymExpr) : Except Refusal SymState :=
  if go then symWriteOpd fr ss next wd o e else .ok ss

def elseOf (k : SymCond) : SymExpr → SymExpr
  | .ite c t f => if condEq c k then f else .ite c t f
  | e => e

theorem eval_elseOf {ρ : A64Leaf.SymEnv} {k : SymCond} (h : A64Leaf.evalSymCond ρ k = false) (e : SymExpr) :
    A64Leaf.evalSymExpr ρ (elseOf k e) = A64Leaf.evalSymExpr ρ e := by
  unfold elseOf
  split
  · split
    · rename_i hc
      have := A64Leaf.condEq_sound _ _ hc ρ
      simp only [A64Leaf.evalSymExpr, this, h, Bool.false_eq_true, ite_false]
    · rfl
  · rfl

def symAlu (fr : Frame) (ss : SymState) (next : BitVec 64) (i : X64.AluInstr) : Except Refusal SymState :=
  match i with
  | .mov wd dst src => do
    let (e, s1) ← symReadOpd fr ss next wd false src
    let s2 ← symWriteOpd fr s1 next wd dst e
    .ok (s2.go next)
  | .movzx dw sw dst src => do
    let (e, s1) ← symReadOpd fr ss next sw false src
    .ok ((s1.writeReg dst dw e).go next)
  | .movsx dw sw dst src => do
    let (e, s1) ← symReadOpd fr ss next sw true src
    .ok ((s1.writeReg dst dw e).go next)
  | .lea wd dst a => .ok ((ss.writeReg dst wd (symEa ss next a)).go next)
  | .bin op wd dst src => do
    let (a, s1) ← symReadOpd fr ss next wd false dst
    let (b, s2) ← symReadOpd fr s1 next wd false src
    match symBin op wd a b with
    | none => .error (.code ss.pc "instr" "adc or sbb")
    | some (e, f) =>
      let s3 ← symWriteIf op.writes fr s2 next wd dst e
      .ok ({ s3 with flags := f }.go next)
  | .un op wd dst => do
    let (a, s1) ← symReadOpd fr ss next wd false dst
    let s2 ← symWriteOpd fr s1 next wd dst (symUn op wd a ss.flags).1
    .ok ({ s2 with flags := (symUn op wd a ss.flags).2 }.go next)
  | .setcc c dst => do
    let e ← symCond ss c
    let s1 ← symWriteOpd fr ss next .b dst (.ite e (.const 1#64) (.const 0#64))
    .ok (s1.go next)
  | .cmovcc c wd dst src => do
    let (e, s1) ← symReadOpd fr ss next wd false src
    let k ← symCond ss c
    .ok ((s1.writeReg dst wd (.ite k e (elseOf k (simpConst (ss.readReg dst wd))))).go next)
  | .xchg wd dst src =>
    match dst, src with
    | .reg d, .reg s =>
      .ok (((ss.writeReg d wd (ss.regs s)).writeReg s wd (ss.regs d)).go next)
    | _, _ => .error (.code ss.pc "instr" "xchg with memory")

theorem symCond_holds {ρ : A64Leaf.SymEnv} {ss : SymState} {m : X64.Flags} {c : X64.Cond} {e : SymCond}
    (h : symCond ss c = .ok e) (hf : FlagsRel ρ ss.flags m) (hci : A64Leaf.CanonIntsOk ρ ss.ci) :
    X64.holds c m = some (A64Leaf.evalSymCond ρ e) := by
  unfold symCond at h
  split at h
  · rename_i e' he
    cases h
    rw [eval_tidy hci]
    exact eval_symHolds hf he
  · cases h

end X64Leaf
