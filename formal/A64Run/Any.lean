import A64Run.Spec

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64
open Arm64 (Dst)

def vDst : V → Option Dst
  | .imm rd _ | .fold _ rd _ | .fix rd _ _ | .dup4 rd _ | .pair _ rd _ _ | .mask _ rd _ _ => some (.vec rd)
  | .st .. | .ldq .. | .mem _ => none

def is64 : Width → Bool
  | .w => false
  | .x => true

def spDst (fl : Bool) (wd : Width) (rd : Reg) : Option Dst :=
  if fl then some (.both rd (is64 wd)) else if rd.toNat < 31 then some (.gpr rd (is64 wd)) else none

def instrDst : Instr → Option Dst
  | .movWide _ wd rd _ _ | .extr wd rd _ _ _ _ | .shiftReg .ror wd rd _ _ | .madd wd rd _ _ _ | .msub wd rd _ _ _
  | .condSel _ wd rd _ _ _ => some (.gpr rd (is64 wd))
  | .addSubImm op wd rd _ _ _ => spDst op.setsFlags wd rd
  | .addSubExt op wd rd _ _ _ _ => spDst op.setsFlags wd rd
  | .addSubReg op wd rd _ _ _ _ => some (if op.setsFlags then .both rd (is64 wd) else .gpr rd (is64 wd))
  | .logicReg op wd rd _ _ _ _ => some (if op.setsFlags then .both rd (is64 wd) else .gpr rd (is64 wd))
  | .logicImm op wd rd _ n immr imms => if (decodeBitMasks n imms immr true wd).isSome then spDst op.setsFlags wd rd else none
  | .bitfield _ wd rd _ n immr imms =>
    if wd == .w && (immr.getLsbD 5 || imms.getLsbD 5) then none
    else if (decodeBitMasks n imms immr false wd).isSome then some (.gpr rd (is64 wd)) else none
  | .smaddl rd _ _ _ | .smsubl rd _ _ _ | .umaddl rd _ _ _ | .umsubl rd _ _ _ | .smulh rd _ _ | .umulh rd _ _ => some (.gpr rd true)
  | .bitOp op wd rd _ => if op = .rev64 ∧ wd = .w then none else some (.gpr rd (is64 wd))
  | .condCmpReg .. | .condCmpImm .. => some .flags
  | .hint _ | .barrier _ | .clrex _ | .prfm _ _ | .pac (.bti _) | .pac .paciasp | .pac .autiasp => some .none
  | .mrs rt .nzcv | .mrs rt .tpidr_el0 => some (.gpr rt true)
  | _ => none

def effOf (w : BitVec 32) : Option Dst :=
  match decode w with
  | some i => instrDst i
  | none =>
    match decodeDM w with
    | some _ => none
    | none =>
      match decodeV w with
      | some v => vDst v
      | none =>
        match decodeFp w with
        | some i => some (Arm64.simdDst i)
        | none => (decodeAny w).map Any.dst

structure Only (d : Dst) (s t : State) : Prop where
  pc : t.pc = s.pc + 4#64
  sp : t.sp = s.sp
  mem : t.mem = s.mem
  sys : t.sysregs = s.sysregs
  say : t.unsaid = s.unsaid
  gprs : ∀ i : Fin 31, (∀ b, d.gprOf ≠ some (BitVec.ofNat 5 i.val, b)) → t.gprs i = s.gprs i
  low : ∀ i : Fin 31, d.gprOf = some (BitVec.ofNat 5 i.val, false) → ((t.gprs i).setWidth 32).setWidth 64 = t.gprs i
  vregs : ∀ i : Fin 32, d.vecOf ≠ some (BitVec.ofNat 5 i.val) → t.vregs i = s.vregs i
  nzcv : d.setsFlags = false → t.nzcv = s.nzcv

end A64Run
