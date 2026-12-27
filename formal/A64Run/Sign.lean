import A64Run.Expr

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

def fieldMask (n r s : Nat) : Nat :=
  if r ≤ s then 2 ^ (s - r + 1) - 1 else (2 ^ (s + 1) - 1) * 2 ^ (n - r)

def topLen (n r s : Nat) : Nat :=
  if r ≤ s then s - r + 1 else n - r + s + 1

def signShift (n r s : Nat) : Nat :=
  if r ≤ s then n - 1 - s + r else r - s - 1

def someShift (o : ShiftKind) (e : E) (k : Nat) : E :=
  if k = 0 then e else .shi o e k

def sbfmE (w : Width) (e : E) (r s : Nat) : E :=
  someShift .asr (someShift .lsl e (w.bits - 1 - s)) (signShift w.bits r s)

def sxwE (e : E) (r : Nat) : E :=
  if r < 32 then someShift .asr (.sx e) r else someShift .lsl (.sx e) (64 - r)

def masksOk (w : Width) (r s : Nat) (m t : BitVec 64) : Bool :=
  decide (r < w.bits) && decide (s < w.bits) &&
  decide (State.maskWidth w (m &&& t) = BitVec.ofNat 64 (fieldMask w.bits r s)) &&
  decide (State.maskWidth w t = BitVec.ofNat 64 (2 ^ topLen w.bits r s - 1))

def extrE (w : Width) (same : Bool) (a b : E) (k : Nat) : E :=
  if k = 0 then b
  else if same then .shi .ror b k
  else .bin .or (.shi .lsr b k) (.shi .lsl a (w.bits - k))

def highE (d rn rm : Reg) (o : Bin) (k : Nat) (rd : Reg → Width → Option E) (lo : Reg → Width → Bool → Option E) :
    Option (Reg × Width × E) :=
  if 32 ≤ k then
    (rd rn .x).bind fun a => (lo rm .x true).map fun b => (d, .x, .bin o a (.shi .lsl b k))
  else none

def signI (rd : Reg → Width → Option E) (lo : Reg → Width → Bool → Option E) (field : Width → E → Nat → Nat → E) :
    Instr → Option (Reg × Width × E)
  | .smaddl d rn rm ra =>
    (rd rn .w).bind fun a => (rd rm .w).bind fun b => (rd ra .x).map fun c =>
      (d, .x, .bin .add c (.bin .mul (.sx a) (.sx b)))
  | .smsubl d rn rm ra =>
    (rd rn .w).bind fun a => (rd rm .w).bind fun b => (rd ra .x).map fun c =>
      (d, .x, .bin .sub c (.bin .mul (.sx a) (.sx b)))
  | .logicReg .orr .x d rn rm .lsl k => highE d rn rm .or k.toNat rd lo
  | .logicReg .eor .x d rn rm .lsl k => highE d rn rm .xor k.toNat rd lo
  | .addSubReg .add .x d rn rm .lsl k => highE d rn rm .add k.toNat rd lo
  | .addSubReg .sub .x d rn rm .lsl k => highE d rn rm .sub k.toNat rd lo
  | .extr w d rn rm _ imms =>
    (rd rn w).bind fun a => (rd rm w).map fun b => (d, w, extrE w (rn == rm) a b (imms.toNat % w.bits))
  | .bitfield op w d rn n immr imms =>
    if w == .w && (immr.getLsbD 5 || imms.getLsbD 5) then none
    else
      match decodeBitMasks n imms immr false w with
      | none => none
      | some (m, t) =>
        if masksOk w immr.toNat imms.toNat m t = true then
          match op with
          | .sbfm =>
            if w = .x ∧ imms.toNat = 31 then (rd rn .w).map fun a => (d, .x, sxwE a immr.toNat)
            else (lo rn w (decide (imms.toNat < 32))).map fun a => (d, w, sbfmE w a immr.toNat imms.toNat)
          | .bfm =>
            let keep := (State.maskWidth w (~~~(m &&& t))).toNat
            (lo rn w (decide (imms.toNat < 32))).bind fun a => (lo d w (decide (keep < 2 ^ 32))).map fun b =>
              (d, w, .bin .or (.bin .and b (.lit keep)) (field w a immr.toNat imms.toNat))
          | .ubfm => none
        else none
  | _ => none

end A64Run
