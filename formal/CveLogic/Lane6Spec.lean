import CveLogic.Base

set_option autoImplicit false

namespace CveLogic.Lane6

def cve_2025_38352_vuln_model : (UInt64 × UInt64 × Bool × Bool) → Bool
  | (_, _, checkAllowed, _) => checkAllowed

def cve_2025_38352_fixed_model : (UInt64 × UInt64 × Bool × Bool) → Bool
  | (checkedEpoch, currentEpoch, checkAllowed, taskReaped) =>
      CveLogic.EpochConsistent checkedEpoch currentEpoch (checkAllowed && !taskReaped)

def cve_2025_38352_pre : (UInt64 × UInt64 × Bool × Bool) → Prop :=
  fun _ => True

def cve_2025_38352_spec : (UInt64 × UInt64 × Bool × Bool) → Bool → Prop
  | (checkedEpoch, currentEpoch, checkAllowed, taskReaped), out =>
      out = true → checkAllowed = true ∧ taskReaped = false ∧ checkedEpoch = currentEpoch

def cve_2025_59718_flags (sigPresent sigValid keyTrusted : Bool) : UInt32 :=
  (if sigPresent then 1 else 0) |||
  (if sigValid then 2 else 0) |||
  (if keyTrusted then 4 else 0)

def cve_2025_59718_vuln_model : (Bool × Bool × Bool × Bool) → Bool
  | (sigPresent, sigValid, keyTrusted, assertUnsignedOk) =>
      assertUnsignedOk || CveLogic.AnyBitSet (cve_2025_59718_flags sigPresent sigValid keyTrusted) 7

def cve_2025_59718_fixed_model : (Bool × Bool × Bool × Bool) → Bool
  | (sigPresent, sigValid, keyTrusted, _) =>
      CveLogic.AllBitsSet (cve_2025_59718_flags sigPresent sigValid keyTrusted) 7

def cve_2025_59718_pre : (Bool × Bool × Bool × Bool) → Prop :=
  fun _ => True

def cve_2025_59718_spec : (Bool × Bool × Bool × Bool) → Bool → Prop
  | (sigPresent, sigValid, keyTrusted, _), out =>
      out = true → sigPresent = true ∧ sigValid = true ∧ keyTrusted = true

def cve_2026_5430_vuln_model : (UInt32 × UInt32 × Bool) → Bool
  | (algId, _, sigVerified) =>
      if algId == 0 then true
      else if algId ≥ 32 then false
      else sigVerified

def cve_2026_5430_fixed_model : (UInt32 × UInt32 × Bool) → Bool
  | (algId, allowedAlgMask, sigVerified) =>
      decide (1 ≤ algId.toNat ∧ algId.toNat < 32) &&
      sigVerified &&
      (((allowedAlgMask >>> algId) &&& 1) == 1)

def cve_2026_5430_pre : (UInt32 × UInt32 × Bool) → Prop :=
  fun _ => True

def cve_2026_5430_spec : (UInt32 × UInt32 × Bool) → Bool → Prop
  | (algId, allowedAlgMask, sigVerified), out =>
      out = true →
        1 ≤ algId.toNat ∧
        algId.toNat < 32 ∧
        ((allowedAlgMask >>> algId) &&& 1) = 1 ∧
        sigVerified = true

def cve_2026_68554_vuln_model : (UInt64 × UInt64 × UInt64 × Bool) → Bool
  | (integrityEnd, msgLen, _, hmacOk) =>
      hmacOk && decide (integrityEnd ≤ msgLen)

def cve_2026_68554_fixed_model : (UInt64 × UInt64 × UInt64 × Bool) → Bool
  | (integrityEnd, msgLen, fingerprintLen, hmacOk) =>
      hmacOk &&
      decide (integrityEnd ≤ msgLen ∧
        (msgLen = integrityEnd ∨ msgLen - integrityEnd = fingerprintLen))

def cve_2026_68554_pre : (UInt64 × UInt64 × UInt64 × Bool) → Prop :=
  fun _ => True

def cve_2026_68554_spec : (UInt64 × UInt64 × UInt64 × Bool) → Bool → Prop
  | (integrityEnd, msgLen, fingerprintLen, hmacOk), out =>
      out = true →
        hmacOk = true ∧
        integrityEnd.toNat ≤ msgLen.toNat ∧
        (msgLen.toNat = integrityEnd.toNat ∨
          msgLen.toNat = integrityEnd.toNat + fingerprintLen.toNat)

def stun_replay_accept
    (integrityEnd msgLen fingerprintLen : UInt64) (hmacOk : Bool)
    (highSeq seq windowBits bitmap : UInt64) : Bool :=
  cve_2026_68554_fixed_model (integrityEnd, msgLen, fingerprintLen, hmacOk) &&
  CveLogic.ReplayWindowAccept highSeq seq windowBits bitmap

end CveLogic.Lane6
