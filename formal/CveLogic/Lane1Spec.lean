import CveLogic.Base

set_option autoImplicit false

namespace CveLogic.Lane1

def cve_2026_67277_vuln_model (x : Bool × Bool × UInt32 × UInt32) : Bool :=
  let (primaryAuthed, relatedReq, minPkt, maxPkt) := x
  relatedReq || (primaryAuthed && decide (minPkt ≤ maxPkt))

def cve_2026_67277_fixed_model (x : Bool × Bool × UInt32 × UInt32) : Bool :=
  let (primaryAuthed, relatedReq, minPkt, maxPkt) := x
  CveLogic.AuthTransitionOk primaryAuthed (if relatedReq then 1 else 0) 1 &&
    decide (minPkt ≤ maxPkt)

def cve_2026_67277_pre (_ : Bool × Bool × UInt32 × UInt32) : Prop := True

def cve_2026_67277_spec (x : Bool × Bool × UInt32 × UInt32) (res : Bool) : Prop :=
  let (primaryAuthed, relatedReq, minPkt, maxPkt) := x
  res = true ↔ (primaryAuthed = true ∧ relatedReq = true ∧ minPkt ≤ maxPkt)

def cve_2022_0492_vuln_model (x : UInt32 × UInt32 × Bool) : Bool :=
  let (flags, requiredMask, _) := x
  CveLogic.AnyBitSet flags requiredMask

def cve_2022_0492_fixed_model (x : UInt32 × UInt32 × Bool) : Bool :=
  let (flags, requiredMask, inInitNs) := x
  CveLogic.AllBitsSet flags requiredMask && inInitNs

def cve_2022_0492_pre (_ : UInt32 × UInt32 × Bool) : Prop := True

def cve_2022_0492_spec (x : UInt32 × UInt32 × Bool) (res : Bool) : Prop :=
  let (flags, requiredMask, inInitNs) := x
  res = true ↔ (CveLogic.AllBitsSet flags requiredMask = true ∧ inInitNs = true)

def cve_2023_38035_vuln_model (x : Bool × UInt32 × UInt32 × Bool) : Bool :=
  let (_, roleBits, requiredRoleMask, routeIsAdmin) := x
  !routeIsAdmin || CveLogic.AnyBitSet roleBits requiredRoleMask

def cve_2023_38035_fixed_model (x : Bool × UInt32 × UInt32 × Bool) : Bool :=
  let (authed, roleBits, requiredRoleMask, routeIsAdmin) := x
  if routeIsAdmin then
    CveLogic.AuthTransitionOk authed (if CveLogic.AllBitsSet roleBits requiredRoleMask then 1 else 0) 1
  else
    authed

def cve_2023_38035_pre (_ : Bool × UInt32 × UInt32 × Bool) : Prop := True

def cve_2023_38035_spec (x : Bool × UInt32 × UInt32 × Bool) (res : Bool) : Prop :=
  let (authed, roleBits, requiredRoleMask, routeIsAdmin) := x
  res = true ↔ (authed = true ∧ (routeIsAdmin = true → CveLogic.AllBitsSet roleBits requiredRoleMask = true))

def cve_2023_50224_vuln_model (x : Bool × Bool × UInt32) : Bool :=
  let (hasVerifiedToken, spoofedLocalHdr, endpointPriv) := x
  decide (endpointPriv = 0) || hasVerifiedToken || spoofedLocalHdr

def cve_2023_50224_fixed_model (x : Bool × Bool × UInt32) : Bool :=
  let (hasVerifiedToken, _, endpointPriv) := x
  if endpointPriv = 0 then true
  else CveLogic.AuthTransitionOk hasVerifiedToken 1 1

def cve_2023_50224_pre (_ : Bool × Bool × UInt32) : Prop := True

def cve_2023_50224_spec (x : Bool × Bool × UInt32) (res : Bool) : Prop :=
  let (hasVerifiedToken, _, endpointPriv) := x
  res = true ↔ (endpointPriv = 0 ∨ hasVerifiedToken = true)

end CveLogic.Lane1
