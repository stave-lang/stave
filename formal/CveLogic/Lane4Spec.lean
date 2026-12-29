import CveLogic.Base

set_option autoImplicit false

namespace CveLogic.Lane4

def cve_2018_0172_vuln_model (x : UInt64 × UInt64 × UInt64 × UInt64) : Bool :=
  let (opt_len, sub_off, sub_len, _) := x
  decide (sub_off < opt_len) && decide (sub_len ≤ opt_len)

def cve_2018_0172_fixed_model (x : UInt64 × UInt64 × UInt64 × UInt64) : Bool :=
  let (opt_len, sub_off, sub_len, min_sub_hdr) := x
  if sub_off > opt_len then false
  else if sub_len == 0 || sub_len < min_sub_hdr then false
  else decide (sub_len ≤ opt_len - sub_off)

def cve_2018_0172_pre (_ : UInt64 × UInt64 × UInt64 × UInt64) : Prop := True

def cve_2018_0172_spec (x : UInt64 × UInt64 × UInt64 × UInt64) (accepted : Bool) : Prop :=
  let (opt_len, sub_off, sub_len, min_sub_hdr) := x
  accepted = true →
    0 < sub_len.toNat ∧
    min_sub_hdr.toNat ≤ sub_len.toNat ∧
    sub_off.toNat + sub_len.toNat ≤ opt_len.toNat

def cve_2021_44228_vuln_model (x : Bool × Bool × Bool) : Bool :=
  let (lookups_enabled, _, _) := x
  lookups_enabled

def cve_2021_44228_fixed_model (x : Bool × Bool × Bool) : Bool :=
  let (lookups_enabled, is_trusted_source, proto_allowlisted) := x
  lookups_enabled && is_trusted_source && proto_allowlisted

def cve_2021_44228_pre (_ : Bool × Bool × Bool) : Prop := True

def cve_2021_44228_spec (x : Bool × Bool × Bool) (accepted : Bool) : Prop :=
  let (lookups_enabled, is_trusted_source, proto_allowlisted) := x
  accepted = true →
    lookups_enabled = true ∧ is_trusted_source = true ∧ proto_allowlisted = true

def cve_2022_41328_vuln_model (x : UInt32 × UInt32 × UInt32 × Bool) : Bool :=
  let (root_depth, raw_depth, _, _) := x
  decide (raw_depth ≥ root_depth)

def cve_2022_41328_fixed_model (x : UInt32 × UInt32 × UInt32 × Bool) : Bool :=
  let (root_depth, _, canon_depth, has_encoded_dotdot) := x
  !has_encoded_dotdot && decide (canon_depth ≥ root_depth)

def cve_2022_41328_pre (_ : UInt32 × UInt32 × UInt32 × Bool) : Prop := True

def cve_2022_41328_spec (x : UInt32 × UInt32 × UInt32 × Bool) (accepted : Bool) : Prop :=
  let (root_depth, _, canon_depth, has_encoded_dotdot) := x
  accepted = true →
    has_encoded_dotdot = false ∧ root_depth.toNat ≤ canon_depth.toNat

def cve_2024_32113_vuln_model (x : Bool × Bool × Bool × Bool) : Bool :=
  let (raw_norm_ok, _, _, _) := x
  raw_norm_ok

def cve_2024_32113_fixed_model (x : Bool × Bool × Bool × Bool) : Bool :=
  let (_, canon_ok, prefix_match, has_null_or_backslash) := x
  !has_null_or_backslash && canon_ok && prefix_match

def cve_2024_32113_pre (_ : Bool × Bool × Bool × Bool) : Prop := True

def cve_2024_32113_spec (x : Bool × Bool × Bool × Bool) (accepted : Bool) : Prop :=
  let (_, canon_ok, prefix_match, has_null_or_backslash) := x
  accepted = true →
    has_null_or_backslash = false ∧ canon_ok = true ∧ prefix_match = true

end CveLogic.Lane4
