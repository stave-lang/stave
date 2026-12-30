import A64Run.AnyM
import A64Run.FanM

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

def of64 : (w : Width) → BitVec 64 → BitVec w.bits
  | .w, v => v.setWidth 32
  | .x, v => v

def zx : (w : Width) → BitVec w.bits → BitVec 64
  | .w, v => v.setWidth 64
  | .x, v => v

inductive Rmw where
  | add | clr | eor | set | swp
  deriving DecidableEq, Repr

inductive Atom where
  | ld (mw : MemWidth) (rt rn : Reg)
  | st (mw : MemWidth) (rt rn : Reg)
  | stx (mw : MemWidth) (rs rt rn : Reg)
  | rmw (op : Rmw) (mw : MemWidth) (rs rt rn : Reg)
  | cas (mw : MemWidth) (rs rt rn : Reg)
  deriving DecidableEq, Repr

def Atom.at_ : Atom → Reg
  | .ld _ _ rn | .st _ _ rn | .stx _ _ _ rn | .rmw _ _ _ _ rn | .cas _ _ _ rn => rn

def rmwOf : LseOp → Rmw
  | .ldadd => .add
  | .ldclr => .clr
  | .ldeor => .eor
  | .ldset => .set
  | .swp => .swp

def atomOf : Instr → Option Atom
  | .ldar mw rt rn | .ldaxr mw rt rn => some (.ld mw rt rn)
  | .stlr mw rt rn => some (.st mw rt rn)
  | .stlxr mw rs rt rn => if rs == rt || (rs == rn && rn != Reg.sp) then none else some (.stx mw rs rt rn)
  | .lse op mw _ rs rt rn => some (.rmw (rmwOf op) mw rs rt rn)
  | .cas mw _ rs rt rn => some (.cas mw rs rt rn)
  | _ => none

def relaxed (w : BitVec 32) : Option Atom :=
  if w &&& 0x3fa08000#32 = 0x08000000#32 then (decode (w ||| 0x8000#32)).bind atomOf else none

@[irreducible] def spare (s : State) : Bool := s.unsaid.fails s.pc s.sp s.gprs s.vregs s.nzcv s.mem s.sysregs

def rmwF {n : Nat} (op : Rmw) (old v : BitVec n) : BitVec n :=
  match op with
  | .add => old + v
  | .clr => old &&& ~~~v
  | .eor => old ^^^ v
  | .set => old ||| v
  | .swp => v

def narrow {n : Nat} (mw : MemWidth) (x : BitVec n) : BitVec n :=
  match mw with
  | .b => x &&& BitVec.ofNat n 0xff
  | .h => x &&& BitVec.ofNat n 0xffff
  | _ => x

def execAtom (s : State) : Atom → Option State
  | .ld mw rt rn => match execInstr s 0 (.ldr mw rt (.unsignedOff rn 0)) with
    | .next t => some t
    | _ => none
  | .st mw rt rn => match execInstr s 0 (.str mw rt (.unsignedOff rn 0)) with
    | .next t => some t
    | _ => none
  | .stx mw rs rt rn => (baseOf s rn).bind fun a =>
    if checkMapped s a mw.bytes then
      if spare s then some (advance (s.writeGpr rs .x 1#64))
      else some (advance (writeMem (s.writeGpr rs .x 0#64) mw a (s.readGpr rt mw.toWidth)))
    else none
  | .rmw op mw rs rt rn => (baseOf s rn).bind fun a => (readMem s mw a).map fun old =>
    let w := mw.toWidth
    advance (writeMem (s.writeGpr rt w old) mw a (zx w (rmwF op (of64 w old) (of64 w (s.readGpr rs w)))))
  | .cas mw rs rt rn => (baseOf s rn).bind fun a => (readMem s mw a).map fun old =>
    let w := mw.toWidth
    let new := if of64 w old = narrow mw (of64 w (s.readGpr rs w)) then of64 w (s.readGpr rt w) else of64 w old
    advance (writeMem (s.writeGpr rs w old) mw a (zx w new))

def stepAtom (s : State) : Option State :=
  (s.readU32 s.pc).bind fun w => (decode w).bind fun i => (atomOf i).bind (execAtom s)

def execY (w : BitVec 32) (s : State) : Option State :=
  match execX w s with
  | some t => some t
  | none => if (decodeDM w).isNone && (decodeV w).isNone && (decodeFp w).isNone && (decodeAny w).isNone then
      match relaxed w with
      | some a => execAtom s a
      | none => (fanOf w).bind (execFan s)
    else none

theorem execY_of {w : BitVec 32} {s t : State} (h : execX w s = some t) : execY w s = some t := by
  unfold execY
  rw [h]

end A64Run
