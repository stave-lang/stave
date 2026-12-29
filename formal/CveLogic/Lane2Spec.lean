import CveLogic.Base

set_option autoImplicit false

namespace CveLogic.Lane2

def cve_2021_3156_vuln_model (x : UInt64 × UInt64 × Bool) : Bool :=
  let (idx, argLen, isBackslash) := x
  if isBackslash then decide (idx ≤ argLen) else decide (idx < argLen)

def cve_2021_3156_fixed_model (x : UInt64 × UInt64 × Bool) : Bool :=
  let (idx, argLen, isBackslash) := x
  if idx < argLen then
    if isBackslash then true else true
  else
    false

def cve_2021_3156_pre (_ : UInt64 × UInt64 × Bool) : Prop := True

def cve_2021_3156_spec (x : UInt64 × UInt64 × Bool) (allowed : Bool) : Prop :=
  let (idx, argLen, _) := x
  allowed = true → idx.toNat < argLen.toNat

def cve_2025_14847_vuln_model (x : UInt64 × UInt64 × UInt64 × UInt64) : Bool :=
  let (declaredLen, actualLen, offset, count) := x
  let endWrapped := offset + count
  decide (endWrapped ≤ actualLen ∧ count ≤ declaredLen)

def cve_2025_14847_fixed_model (x : UInt64 × UInt64 × UInt64 × UInt64) : Bool :=
  let (declaredLen, actualLen, offset, count) := x
  CveLogic.FramedRangeOk declaredLen actualLen offset count

def cve_2025_14847_pre (_ : UInt64 × UInt64 × UInt64 × UInt64) : Prop := True

def cve_2025_14847_spec (x : UInt64 × UInt64 × UInt64 × UInt64) (allowed : Bool) : Prop :=
  let (declaredLen, actualLen, offset, count) := x
  allowed = true →
    declaredLen.toNat ≤ actualLen.toNat ∧
    offset.toNat ≤ declaredLen.toNat ∧
    offset.toNat + count.toNat ≤ actualLen.toNat

def cve_2025_48384_vuln_model (x : UInt64 × Bool × Bool) : UInt64 :=
  let (len, endsWithCr, isQuoted) := x
  if endsWithCr && !isQuoted && decide (len > 0) then len - 1 else len

def cve_2025_48384_fixed_model (x : UInt64 × Bool × Bool) : UInt64 :=
  let (len, endsWithCr, isQuoted) := x
  if endsWithCr && !isQuoted then len else len

def cve_2025_48384_pre (x : UInt64 × Bool × Bool) : Prop :=
  let (len, _, _) := x
  0 < len.toNat

def cve_2025_48384_spec (x : UInt64 × Bool × Bool) (parsedLen : UInt64) : Prop :=
  let (len, _, _) := x
  parsedLen = len

def cve_2026_48710_vuln_model (x : Bool × UInt32 × UInt32 × UInt32) : Bool :=
  let (hostValid, rawPathTag, rebuiltPathTag, policyPathTag) := x
  if hostValid && rawPathTag == rebuiltPathTag then
    rebuiltPathTag != policyPathTag
  else
    rebuiltPathTag != policyPathTag

def cve_2026_48710_fixed_model (x : Bool × UInt32 × UInt32 × UInt32) : Bool :=
  let (hostValid, rawPathTag, rebuiltPathTag, policyPathTag) := x
  if !hostValid then false
  else if rawPathTag != rebuiltPathTag then false
  else if rawPathTag == policyPathTag then false
  else true

def cve_2026_48710_pre (_ : Bool × UInt32 × UInt32 × UInt32) : Prop := True

def cve_2026_48710_spec (x : Bool × UInt32 × UInt32 × UInt32) (allowed : Bool) : Prop :=
  let (hostValid, rawPathTag, rebuiltPathTag, policyPathTag) := x
  allowed = true → hostValid = true ∧ rawPathTag = rebuiltPathTag ∧ rawPathTag ≠ policyPathTag

end CveLogic.Lane2
